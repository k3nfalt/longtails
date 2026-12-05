import LongTails.Proofs.SeparableLogisticPeriodicEmbedding
import LongTails.Proofs.SeparableLogisticPeriodicReplay

namespace LongTails.Proofs.SeparableLogisticPeriodicExtended

open scoped RealInnerProductSpace
open SeparableLogisticPeriodicEmbedding SeparableLogisticPeriodicSpill SeparableLogisticPeriodicReplay

variable {ι:Type*} [Fintype ι] {T:ℕ}

abbrev Key (ι:Type*) := Option (Option ι)

def active (i:ι) : Key ι := some (some i)
def helper : Key ι := some none

noncomputable def counts (m:ι→ℝ) (k:ℝ) : Key ι→ℝ
  | none=>1
  | some none=>k
  | some (some i)=>m i

noncomputable def K (m:ι→ℝ) (B k g:ℝ) (G:ι→ι→ℝ) (b:ι→ℝ) :=
  full g (block G (SeparableLogisticPeriodicLaunch.helper m B k g G b))

noncomputable def start (gain:Key ι→ℝ) (H:Key ι→Key ι→ℝ) (i:Key ι) := ∑j,gain j/2*H j i

lemma from_zero (m:ι→ℝ) (B k g:ℝ) (bp:0<B) (kp:0<k) (G:ι→ι→ℝ) (b:ι→ℝ) (i:ι) :
    start (fun j=>B*counts m k j) (K m B k g G b) (active i)=b i := by
  simp only [start,Fintype.sum_option,counts,K,full,block,active,mul_one]
  have e:(∑j,B*m j/2*G j i)=B/2*∑j,m j*G j i := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring
  rw [e]
  linarith only [SeparableLogisticPeriodicLaunch.launch m (g:=g) bp kp G b i,
    show B/2*((∑j,m j*G j i)+k*SeparableLogisticPeriodicLaunch.helper m B k g G b i+g^2)=
      B/2*g^2+B*k/2*SeparableLogisticPeriodicLaunch.helper m B k g G b i+B/2*(∑j,m j*G j i) by ring]

lemma anchor_base (m:ι→ℝ) (B k g:ℝ) (G:ι→ι→ℝ) (b:ι→ℝ)
    (row:Fin T→ι) (a:Fin T→ℝ) (an:∀s,0≤a s) (t:Fin T) :
    B*((∑i,m i)+k+1)*g^2/2 ≤ base (start (fun j=>B*counts m k j) (K m B k g G b))
      a (fun s=>active (row s)) (K m B k g G b) t none := by
  have e:(∑j,B*m j/2*g^2)=(B/2*g^2)*(∑j,m j) := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring
  have nn:0≤(∑s:Fin T,if s<t then a s*g^2 else 0):=Finset.sum_nonneg (fun s _=>by
    split
    next _=>exact mul_nonneg (an s) (sq_nonneg g)
    next _=>rfl)
  simp only [base,start,Fintype.sum_option,counts,K,full,active,mul_one,e]
  linarith only [nn,show B*((∑i,m i)+k+1)*g^2/2=B/2*g^2+(B*k/2*g^2+(B/2*g^2)*(∑i,m i)) by ring]

lemma helper_base (m:ι→ℝ) {B k g F M:ℝ} (bp:0<B) (mn:∀i,0≤m i) (mt:∑i,m i≤M)
    (G:ι→ι→ℝ) (b:ι→ℝ) (aux:∀i,-1≤SeparableLogisticPeriodicLaunch.helper m B k g G b i)
    (row:Fin T→ι) (a:Fin T→ℝ) (an:∀s,0≤a s) (mass:∑s,a s≤F) (t:Fin T) :
    B*(k-M)/2-F≤base (start (fun j=>B*counts m k j) (K m B k g G b))
      a (fun s=>active (row s)) (K m B k g G b) t helper := by
  let v:=SeparableLogisticPeriodicLaunch.helper m B k g G b
  have e:(∑j,B*m j/2*v j)=B/2*(∑j,m j*v j) := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring
  have loss:-(∑s,a s)≤(∑s:Fin T,if s<t then a s*v (row s) else 0) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_le_sum;intro s _
    split
    next _=>linarith only [mul_le_mul_of_nonneg_left (aux (row s)) (an s),neg_mul (1:ℝ) (a s),show a s*(-1)= -a s by ring]
    next _=>linarith only [an s]
  have raw:=SeparableLogisticPeriodicLaunch.safe_helper m (k:=k) (g:=g) (I:=0) bp mn mt v aux
  simp only [base,start,Fintype.sum_option,counts,helper,K,full,active,block,mul_one]
  change _≤B/2*g^2+(B*k/2+∑j,B*m j/2*v j)+(∑s:Fin T,if s<t then a s*v (row s) else 0)
  rw [e];nlinarith only [raw,loss,mass]

lemma bounded [DecidableEq ι] {g:ℝ} (H:Option ι→Option ι→ℝ)
    (ps:Matrix.PosSemidef (fun i j=>H i j-g^2)) (diag:∀i,H i i≤1) (gg:g^2≤1) :
    ∀i j,|full g H i j|≤1 := by
  obtain ⟨x,u,_,_,gram⟩:=SeparableLogisticPeriodicGram.physical _ g ps
  have norm i:‖x i‖≤1:=by
    have e:‖x i‖^2=H i i:=(real_inner_self_eq_norm_sq _).symm.trans ((gram i i).trans (sub_add_cancel _ _))
    nlinarith only [e,diag i]
  rintro (_|i) (_|j) <;> first | exact (abs_of_nonneg (sq_nonneg g)).le.trans gg | skip
  change |H i j|≤1
  rw [←show ⟪x i,x j⟫=H i j from (gram i j).trans (sub_add_cancel _ _)]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm i) (norm j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

end LongTails.Proofs.SeparableLogisticPeriodicExtended

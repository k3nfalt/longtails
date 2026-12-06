import LongTails.Proofs.SeparableLogisticMarked.Calendar

namespace LongTails.Proofs.SeparableLogisticMarked

open scoped RealInnerProductSpace Classical
open LongTails.Proofs.SeparableLogisticTrajectory

namespace WeightedReturn

noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def negGram (x:I→E) (j i:I):ℝ:=max 0 (-⟪x j,x i⟫)
def price (x:I→E) (F:Finset I) (b:I→ℝ) (H:I→ℕ) (j:I):ℝ:=∑i∈F,b i*(H i:ℝ)*negGram x j i
lemma one_read (x:I→E) (B:ℝ) {s v e:ℕ} (sv:s≤v) (ve:v≤e) (i:I) {τ:ℝ} (hot:⟪point x B v,x i⟫≤τ):
    ⟪point x B s,x i⟫≤τ+∑j,negGram x j i*(coeff x B e j-coeff x B s j):=by
  let w:=fun j=>coeff x B v j-coeff x B s j
  have wn j:0≤w j:=sub_nonneg.mpr (coeff_mono x B j sv)
  have eq:⟪point x B v,x i⟫=⟪point x B s,x i⟫+∑j,w j*⟪x j,x i⟫:=by
    rw [←point_interval x B s v,inner_add_left,sum_inner];simp only [real_inner_smul_left,w]
  have pay(j): -(w j*⟪x j,x i⟫)≤negGram x j i*(coeff x B e j-coeff x B s j):=by
    calc
      _≤negGram x j i*w j:=by have h:=mul_le_mul_of_nonneg_right (le_max_right 0 (-⟪x j,x i⟫)) (wn j);dsimp only [negGram];linarith only [h]
      _≤_:=mul_le_mul_of_nonneg_left (sub_le_sub_right (coeff_mono x B j ve) _) (le_max_left ..)
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>pay j)
  rw [Finset.sum_neg_distrib] at all;linarith only [hot,eq,all]

def gain (x:I→E) (F:Finset I) (b:I→ℝ) (j:I):ℝ:=∑i∈F,b i*⟪x j,x i⟫
def account (x:I→E) (B:ℝ) (F:Finset I) (b:I→ℝ) (t:ℕ):ℝ:=∑j,coeff x B t j*max 0 (gain x F b j)
omit [Fintype I] in
lemma grad_bound (x:I→E) (F:Finset I) (b:I→ℝ) (pos:∀i∈F,0≤b i) (sum:(∑i∈F,b i)=1)
    (rad:∀i,‖x i‖≤1) (j:I):|gain x F b j|≤1:=by
  have cap(i):|⟪x j,x i⟫|≤1:=(abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (rad i)).trans (rad j))
  exact (Finset.abs_sum_le_sum_abs ..).trans (sum ▸ Finset.sum_le_sum (s:=F) (fun i hi=>by
    rw [abs_mul,abs_of_nonneg (pos i hi)];exact mul_le_of_le_one_right (pos i hi) (cap i)))
lemma account_mono (x:I→E) (B:ℝ) (F:Finset I) (b:I→ℝ):Monotone (account x B F b):=by
  intro s t st;exact Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (coeff_mono x B j st) (le_max_left ..)
lemma account_le (x:I→E) (B:ℝ) (F:Finset I) (b:I→ℝ) (pos:∀i∈F,0≤b i) (sum:(∑i∈F,b i)=1)
    (rad:∀i,‖x i‖≤1) (t:ℕ):account x B F b t≤total x B t:=by
  apply Finset.sum_le_sum;intro j _;apply mul_le_of_le_one_right (coeff_nonneg ..)
  exact max_le zero_le_one (abs_le.mp (grad_bound x F b pos sum rad j)).2
lemma delta (x:I→E) (B:ℝ) (F:Finset I) (b:I→ℝ) (a t:ℕ):
    account x B F b t-account x B F b a=∑j,(coeff x B t j-coeff x B a j)*max 0 (gain x F b j):=by simp [account,sub_mul,Finset.sum_sub_distrib]
lemma loss (x:I→E) (B:ℝ) (F:Finset I) (b:I→ℝ) (pos:∀i∈F,0≤b i) (sum:(∑i∈F,b i)=1) (rad:∀i,‖x i‖≤1)
    {a t T:ℕ} (at':a≤t) (tt:t≤T) {θ σ:ℝ} (tp:0≤θ) (sp:0≤σ) (su:σ≤1) (active:∀j∈F,σ≤gain x F b j)
    (cold:∀v,a≤v→v<t→∀j∉F,weight x B v j≤θ)
    (feas:∀i∈F,0≤⟪point x B a,x i⟫):
    let P:=account x B F b t-account x B F b a
    let dust:=(Fintype.card I:ℝ)*T*θ
    σ*(total x B t-total x B a)-dust≤P ∧ P-dust≤∑i∈F,b i*⟪point x B t,x i⟫:=by
  intro P dust
  let w:=fun j=>coeff x B t j-coeff x B a j
  have wp(j):0≤w j:=sub_nonneg.mpr (coeff_mono x B j at')
  have spill(j)(out:j∉F):w j≤T*θ:=by
    apply (coeff_interval_le x B θ a t at' j (fun v av vt=>cold v av vt j out)).trans;gcongr;omega
  have rst(i):⟪point x B t,x i⟫=⟪point x B a,x i⟫+∑j,w j*⟪x j,x i⟫:=by
    rw [←point_interval x B a t,inner_add_left,sum_inner];simp only [w,real_inner_smul_left]
  have acc:P=∑j,w j*max 0 (gain x F b j):=delta x B F b a t
  have total':total x B t-total x B a=∑j,w j:=(Finset.sum_sub_distrib ..).symm
  have funds:∑j,w j*gain x F b j≤∑i∈F,b i*⟪point x B t,x i⟫:=by
    simp only [gain,Finset.mul_sum];rw [Finset.sum_comm];apply Finset.sum_le_sum;intro i hi
    rw [rst,mul_add,Finset.mul_sum]
    have ids:(∑j,w j*(b i*⟪x j,x i⟫))=∑j,b i*(w j*⟪x j,x i⟫):=by apply Finset.sum_congr rfl;intro j _;ring
    rw [ids];linarith only [mul_nonneg (pos i hi) (feas i hi)]
  have sumerr:(∑j:I,T*θ)=dust:=by simp [dust,mul_assoc]
  have nn:0≤(T:ℝ)*θ:=mul_nonneg (Nat.cast_nonneg _) tp
  constructor
  · have one(j):σ*w j≤w j*max 0 (gain x F b j)+T*θ:=by
      by_cases jF:j∈F
      · have pay:=mul_le_mul_of_nonneg_right ((active j jF).trans (le_max_right 0 (gain x F b j))) (wp j);linarith only [pay,nn]
      · linarith only [mul_le_of_le_one_left (wp j) su,spill j jF,mul_nonneg (wp j) (le_max_left 0 (gain x F b j))]
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>one j)
    rw [Finset.sum_add_distrib,sumerr,←Finset.mul_sum,←acc] at h
    rw [total'];linarith only [h]
  · have one(j):w j*max 0 (gain x F b j)≤w j*gain x F b j+T*θ:=by
      rcases le_total 0 (gain x F b j) with non|neg
      · rw [max_eq_right non];linarith only [nn]
      · by_cases jF:j∈F
        · rw [max_eq_right (sp.trans (active j jF))];linarith only [nn]
        · rw [max_eq_left neg];have lb: -1≤gain x F b j:=(abs_le.mp (grad_bound x F b pos sum rad j)).1
          nlinarith only [mul_le_mul_of_nonneg_left lb (wp j),spill j jF]
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>one j)
    rw [Finset.sum_add_distrib,sumerr,←acc] at h;linarith only [h,funds]

variable [DecidableEq I]

lemma pay (x:I→E) (B:ℝ) (F:Finset I) (b:I→ℝ) (H:I→ℕ) (pos:∀i∈F,0≤b i) (sum:(∑i∈F,b i)=1)
    (rad:∀i,‖x i‖≤1) {Hmax a t T:ℕ} (at':a≤t) (tt:t≤T) (hmax:∀i∈F,H i≤Hmax)
    {K θ:ℝ} (kp:0≤K) (tp:0≤θ) (rates:∀j∈F,price x F b H j≤K*gain x F b j)
    (cold:∀v,a≤v→v<t→∀j∉F,weight x B v j≤θ):
    (∑j,price x F b H j*(coeff x B t j-coeff x B a j))≤
      K*(account x B F b t-account x B F b a)+Hmax*((Fintype.card I:ℝ)*T*θ):=by
  let w:=fun j=>coeff x B t j-coeff x B a j
  have wp(j):0≤w j:=sub_nonneg.mpr (coeff_mono x B j at')
  have bound(j):price x F b H j≤Hmax:=by
    have row(i)(hi:i∈F):b i*(H i:ℝ)*negGram x j i≤b i*Hmax:=by
      have z:negGram x j i≤1:=max_le zero_le_one (by have r:|⟪x j,x i⟫|≤1:=(abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (rad i)).trans (rad j));linarith only [(abs_le.mp r).1])
      apply (mul_le_of_le_one_right (mul_nonneg (pos i hi) (Nat.cast_nonneg _)) z).trans
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax i hi) (pos i hi)
    have all:=Finset.sum_le_sum (s:=F) row;rw [←Finset.sum_mul,sum,one_mul] at all;exact all
  have one(j):price x F b H j*w j≤K*(w j*max 0 (gain x F b j))+Hmax*(T*θ):=by
    by_cases inside:j∈F
    · have top:price x F b H j≤K*max 0 (gain x F b j):=(rates j inside).trans (mul_le_mul_of_nonneg_left (le_max_right ..) kp)
      nlinarith only [mul_le_mul_of_nonneg_right top (wp j),mul_nonneg (Nat.cast_nonneg Hmax) (mul_nonneg (Nat.cast_nonneg T) tp)]
    · have spill:w j≤T*θ:=by
        apply (coeff_interval_le x B θ a t at' j (fun v av vt=>cold v av vt j inside)).trans;gcongr;omega
      nlinarith only [mul_le_mul (bound j) spill (wp j) (Nat.cast_nonneg Hmax),mul_nonneg kp (mul_nonneg (wp j) (le_max_left 0 (gain x F b j)))]
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>one j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at all
  rw [delta];change _≤K*(∑j,w j*max 0 (gain x F b j))+_;nlinarith only [all]

end

end WeightedReturn

end LongTails.Proofs.SeparableLogisticMarked

import LongTails.Proofs.SeparableLogisticScalarEnergy

namespace LongTails.Proofs.SeparableLogisticScalarReceipt

open LogisticRenewal.Isotonic SeparableLogisticScalarOptimum SeparableLogisticScalarDiscount

def fee (a:ℕ→ℝ) (t:ℕ) (v:ℕ→ℝ) := ∑i∈Finset.range t,contact (v i*a i)
def adjusted (a F:ℕ→ℝ) (t:ℕ) (v:ℕ→ℝ) :=
  ∑i∈Finset.range t,(contact (v i*a i)-(F i-1)*(a i*v i)^2)

def natTest {t:ℕ} (v:Fin t→ℝ) (i:ℕ) : ℝ := if h:i<t then v ⟨i,h⟩ else 1

lemma fin_fee (a v:ℕ→ℝ) (t:ℕ) : charge (fun i:Fin t=>a i) (fun i:Fin t=>v i)=fee a t v :=
  Fin.sum_univ_eq_sum_range (fun i=>contact (v i*a i)) t

structure Optimizer (a:ℕ→ℝ) (t:ℕ) where
  v : ℕ→ℝ
  low : ∀i,0≤v i
  mono : Monotone v
  total : fee a t v=∑i∈Finset.range t,(a i*v i)^2
  best : ∀u:Fin t→ℝ,(∀i,0≤u i)→Monotone u→charge (fun i:Fin t=>a i) u≤fee a t v

noncomputable def optimizer (a:ℕ→ℝ) (t:ℕ) (one:∀i<t,1≤a i) : Optimizer a t := by
  classical
  let a':=fun i:Fin t=>a i
  obtain ⟨v,bounds,vm,opt⟩:=Classical.choice (show Nonempty {v:Fin t→ℝ //
    (∀i,0≤v i ∧ v i≤1) ∧ Monotone v ∧ ∀u:Fin t→ℝ,(∀i,0≤u i)→Monotone u→charge a' u≤charge a' v} from by
    obtain ⟨w,hw⟩:=compact_best a' (fun i=>one i i.isLt)
    exact ⟨⟨w,hw⟩⟩)
  let V:=natTest v
  have hit (i:Fin t):V i=v i:=by simp [V,natTest,i.isLt]
  have eq:fee a t V=charge a' v:=by rw [←fin_fee];simp only [hit,a']
  refine ⟨V,fun i=>?_,?_,?_,fun u un um=>(opt u un um).trans_eq eq.symm⟩
  · dsimp [V,natTest];split
    next h=>exact (bounds ⟨i,h⟩).1
    next _=>norm_num
  · intro i j ij
    by_cases jh:j<t
    · have ih:=lt_of_le_of_lt ij jh
      simpa only [V,natTest,dite_eq_left jh,dite_eq_left ih] using vm (show (⟨i,ih⟩:Fin t)≤⟨j,jh⟩ from ij)
    · simp only [V,natTest,dite_eq_right jh];split
      next h=>exact (bounds ⟨i,h⟩).2
      next _=>rfl
  · rw [eq,energy a' v (fun i=>(bounds i).1) vm opt,←Fin.sum_univ_eq_sum_range (fun i=>(a i*V i)^2)]
    simp only [hit,a']

lemma discounted {a:ℕ→ℝ} {t:ℕ} (Q:Optimizer a t) (F:ℕ→ℝ) (fp:∀i,0<F i) (u:ℕ→ℝ) (un:∀i,0≤u i) (um:Monotone u) :
    adjusted a F t u+(∑i∈Finset.range t,(1-1/F i)*(a i*Q.v i)^2)≤fee a t Q.v := by
  let a':=fun i:Fin t=>a i
  have best (z:Fin t→ℝ) (zn:∀i,0≤z i) (zm:Monotone z):charge a' z≤charge a' (fun i:Fin t=>Q.v i):=
    (Q.best z zn zm).trans_eq (fin_fee a Q.v t).symm
  have id:=collapse a' (fun i:Fin t=>Q.v i) (fun i:Fin t=>u i) (fun i:Fin t=>F i)
    (fun i=>Q.low i) (fun i j h=>Q.mono h) (fun i=>un i) (fun i j h=>um h) (fun i=>fp i) best
  change charge (fun i:Fin t=>a i) (fun i:Fin t=>u i)-(∑i:Fin t,_) + (∑i:Fin t,_ )≤charge (fun i:Fin t=>a i) (fun i=>Q.v i) at id
  rw [fin_fee,fin_fee,Fin.sum_univ_eq_sum_range (fun i=>(F i-1)*(a i*u i)^2),Fin.sum_univ_eq_sum_range (fun i=>(1-1/F i)*(a i*Q.v i)^2)] at id
  simpa only [adjusted,Finset.sum_sub_distrib,fee] using id

lemma stretched {a:ℕ→ℝ} {t:ℕ} (Q:Optimizer a t) (an:∀i<t,0≤a i) (u:ℕ→ℝ) (un:∀i,0≤u i) (um:Monotone u) {p:ℝ} (pp:1≤p) (pu:p≤2) :
    fee (fun i=>a i^p) t u+((p-1)/16)*(∑i∈(Finset.range t).filter (fun i=>4≤a i*Q.v i),(a i*Q.v i)^2)≤fee a t Q.v := by
  let a':=fun i:Fin t=>a i
  have h:=stretch_gain a' (fun i:Fin t=>Q.v i) (fun i:Fin t=>u i) (fun i=>an i i.isLt) (fun i=>Q.low i)
    (fun i j h=>Q.mono h) (fun u un um=>(Q.best u un um).trans_eq (fin_fee a Q.v t).symm)
    (fun i=>un i) (fun i j h=>um h) pp pu
  dsimp only [a'] at h
  rw [Fin.sum_univ_eq_sum_range (fun i=>if 4≤a i*Q.v i then (a i*Q.v i)^2 else 0)] at h
  rw [Finset.sum_filter]
  exact (show fee (fun i=>a i^p) t u+_=charge (fun i:Fin t=>a i^p) (fun i=>u i)+_ by rw [fin_fee (fun i=>a i^p) u t]).le.trans (h.trans_eq (fin_fee a Q.v t))

end LongTails.Proofs.SeparableLogisticScalarReceipt

import LongTails.Proofs.SeparableLogisticIsotonic.CoarsePrice
import Mathlib.Algebra.BigOperators.Module
namespace LogisticRenewal.Motif
noncomputable section

lemma abel_pos (n:ℕ) (f w:ℕ→ℝ) (wn:0≤w (n-1)) (anti:Antitone w)
    (good:∀l≤n,0≤∑i∈Finset.range l,f i) :
    0≤∑i∈Finset.range n,w i*f i:=by
  have id:=Finset.sum_range_by_parts w f n
  simp only [smul_eq_mul] at id
  rw [id];apply sub_nonneg.mpr
  apply (Finset.sum_nonpos (fun i hi=>?_)).trans (mul_nonneg wn (good n le_rfl))
  apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (anti (Nat.le_succ _))) (good _ _)
  have h:=Finset.mem_range.mp hi;omega

lemma pooled_floor (p e u:ℕ→ℝ) (n:ℕ) (en:∀i<n,0≤e i) (um:Monotone u)
    (v:ℝ) (good:∀l≤n,0≤∑i∈Finset.range l,(p i-v*e i)) :
    ∑i∈Finset.range n,value (p i) (e i) (u i) ≤ ∑i∈Finset.range n,value (p i) (e i) (max v (u i)):=by
  let w i:=max 0 (v-u i)
  have anti:Antitone w:=fun i j ij=>max_le_max_left _ (sub_le_sub_left (um ij) _)
  have non:=abel_pos n (fun i=>p i-v*e i) w (le_max_left ..) anti good
  have per i (il:i<n) : 2*(w i*(p i-v*e i))≤value (p i) (e i) (max v (u i))-value (p i) (e i) (u i):=by
    rcases le_total (u i) v with cmp|cmp
    · rw [max_eq_left cmp];dsimp only [w,value];rw [max_eq_right (sub_nonneg.mpr cmp)]
      nlinarith only [mul_nonneg (en _ il) (sq_nonneg (v-u i))]
    · rw [max_eq_right cmp];dsimp only [w];rw [max_eq_left (sub_nonpos.mpr cmp)];ring_nf;exact le_rfl
  have s:=Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>per i (Finset.mem_range.mp hi))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at s;linarith only [s,non]

lemma pool_best (p e u:ℕ→ℝ) (n:ℕ) (en:∀i<n,0≤e i) (um:Monotone u)
    (v:ℝ) (good:∀l≤n,0≤∑i∈Finset.range l,(p i-v*e i)) (zero:(∑i∈Finset.range n,(p i-v*e i))=0):
    ∑i∈Finset.range n,value (p i) (e i) (u i) ≤ ∑i∈Finset.range n,value (p i) (e i) v:=by
  let f i:=p i-v*e i
  let w i:=max 0 (u (n-1)-u i)
  have wn:0≤w (n-1):=le_max_left ..
  have wm:Antitone w:=fun i j ij=>max_le_max_left _ (sub_le_sub_left (um ij) _)
  have paid:=abel_pos n f w wn wm good
  have id i (il:i<n) : w i*f i=u (n-1)*f i-u i*f i:=by
    dsimp only [w];rw [max_eq_right (sub_nonneg.mpr (um (by omega)))];ring
  simp_rw [Finset.sum_congr rfl (fun i hi=>id i (Finset.mem_range.mp hi))] at paid
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,show ∑i∈Finset.range n,f i=0 from zero,mul_zero,zero_sub] at paid
  have per i (il:i<n) : value (p i) (e i) (u i)-value (p i) (e i) v≤2*(u i*f i-v*f i):=by
    dsimp [value,f];nlinarith only [mul_nonneg (en _ il) (sq_nonneg (u i-v))]
  have s:=Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>per i (Finset.mem_range.mp hi))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum,show ∑i∈Finset.range n,f i=0 from zero,mul_zero,sub_zero] at s
  linarith only [s,paid]

lemma residual_capacity (p e :ℕ→ℝ) (s N:ℕ) {U C : ℝ} (up:0<U) (en:∀i,0≤e i)
    (after:∀j≤N,0≤∑i∈Finset.range j,(p (s+i)-U*e (s+i)))
    (cert:∀l≤s+N,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→∑i∈Finset.range l,value (p i) (e i) (v i)≤C) :
    ∀l≤N,∀v:ℕ→ℝ,Monotone v→ (∑i∈Finset.range s,value (p i) (e i) U)+
      (∑i∈Finset.range l,value (p (s+i)) (e (s+i)) (v i))≤C:=by
  intro l lN v vm
  let w i:=if i<s then U else max U (v (i-s))
  have wm:Monotone w:=by
    intro i j ij;dsimp only [w];split_ifs with hi hj hj
    · exact le_rfl
    · exact le_max_left ..
    · omega
    · exact max_le_max_left _ (vm (by omega))
  have wp i : 0<w i:=by dsimp only [w];split <;> first | exact up | exact up.trans_le (le_max_left ..)
  have paid:=cert (s+l) (Nat.add_le_add_left lN _) w wp wm
  rw [Finset.sum_range_add] at paid
  have x : ∑i∈Finset.range s,value (p i) (e i) (w i) = ∑i∈Finset.range s,value (p i) (e i) U:=by
    apply Finset.sum_congr rfl;intro i hi;rw [show w i=U from ite_eq_left (Finset.mem_range.mp hi)]
  rw [x] at paid
  simpa [w] using (add_le_add_right (pooled_floor (fun i=>p (s+i)) (fun i=>e (s+i)) v l
    (fun i _=>en _) vm U (fun i h=>after _ (h.trans lN))) (∑i∈Finset.range s,value (p i) (e i) U)).trans (by simpa [w] using paid)
end
end LogisticRenewal.Motif

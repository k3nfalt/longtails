import LongTails.Proofs.SeparableLogisticIsotonic.PoolOrbit
import LongTails.Proofs.SeparableLogisticIsotonic.ThermalPartition
namespace LogisticRenewal.Motif.Ladder
noncomputable section
def rung (Q:ℝ) (a:ℝ) (k j:ℕ):ℝ:=a*Q^j/(∑i∈Finset.range (k+1),Q^i)
def cut (Q:ℝ):ℝ:=1-1/Q
lemma geom (Q:ℝ) (k:ℕ): (Q-1)*(∑i∈Finset.range (k+1),Q^i)=Q^(k+1)-1:=by
  induction k with
  | zero=>simp
  | succ k ih=>rw [Finset.sum_range_succ,mul_add,ih,pow_succ Q (k+1)];ring
lemma dominant {Q:ℝ} (q:2≤Q) (k:ℕ):
    cut Q*(∑i∈Finset.range (k+1),Q^i)≤Q^k:=by
  have qp:0<Q:=by linarith
  have id:cut Q*Q=Q-1:=by unfold cut;field_simp
  apply (mul_le_mul_iff_left₀ qp).mp
  calc
    _ = (Q-1)*∑i∈Finset.range (k+1),Q^i := by rw [←id];ring
    _ ≤ _ := by rw [geom,pow_succ];linarith
lemma geom_pos {Q:ℝ} (qp:0<Q) (k:ℕ):0<∑i∈Finset.range (k+1),Q^i:=
  Finset.sum_pos (fun _ _=>by positivity) ⟨0,Finset.mem_range.mpr (by omega)⟩
lemma sum_rung {a Q:ℝ} (qp:0<Q) (k:ℕ):
    ∑j∈Finset.range (k+1),rung Q a k j=a:=by
  simp only [rung,←Finset.sum_div,←Finset.mul_sum, mul_div_cancel_right₀ a (geom_pos qp k).ne']
lemma prefix_head {a Q:ℝ} (ap:0≤a) (q:2≤Q) (k j:ℕ):
    cut Q*(∑l∈Finset.range (j+1),rung Q a k l)≤rung Q a k j:=by
  have qp:0<Q:=by linarith
  simp only [rung,←Finset.sum_div,←Finset.mul_sum]
  rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ (geom_pos qp k).le
  linear_combination (norm := ring_nf) mul_le_mul_of_nonneg_left (dominant q j) ap;norm_num
lemma size_range {a Q:ℝ} (q:2≤Q) (_ap:1≤a) (k:ℕ) (rng:Q^k≤a ∧ a<Q^(k+1)) :
    1/2≤rung Q a k 0 ∧ rung Q a k 0≤Q ∧ ∀j,rung Q a k (j+1)=Q*rung Q a k j:=by
  have qp:0<Q:=by linarith
  have pos:=geom_pos qp k
  have qk:Q^k≤∑i∈Finset.range (k+1),Q^i:=(Finset.single_le_sum (fun i _=>pow_nonneg qp.le i) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  have half:1/2≤cut Q:=by unfold cut;linarith only [one_div_le_one_div_of_le (by norm_num:0<(2:ℝ)) q]
  simp only [rung,pow_zero,mul_one]
  refine ⟨(le_div_iff₀ pos).mpr ?_,(div_le_iff₀ pos).mpr ?_,fun j=>?_⟩
  · linarith only [mul_le_mul_of_nonneg_right half pos.le,dominant q k,rng.1]
  · rw [pow_succ] at rng;linear_combination (norm := ring_nf) rng.2.le + mul_le_mul_of_nonneg_right qk qp.le;norm_num
  · rw [pow_succ];ring
lemma choose {A Q a:ℝ} {J:ℕ} (q:2≤Q) (ap:1≤a) (hi:a≤A) (cap:A<Q^(J+1)):
    ∃k≤J,Q^k≤a ∧ a<Q^(k+1):=by
  obtain ⟨k,lo,high⟩:=exists_nat_pow_near ap (show 1<Q by linarith)
  refine ⟨k,?_,lo,high⟩;by_contra! no;have bigger:=pow_le_pow_right₀ (show 1≤Q by linarith) (show J+1≤k by omega)
  linarith only [bigger,lo,hi,cap]

lemma fee {z a:ℝ} (zp:0≤z) {k:ℕ} (x v:ℕ→ℝ) (xp:∀i,0≤x i) (_vp:∀i,0≤v i) (vm:Monotone v)
    (sum:(∑i∈Finset.range (k+1),x i)=a) (large:z*a≤x k):
    z^2*(∑i∈Finset.range (k+1),value (x i) ((x i)^2) (v i))≤value a (a^2) (z^2*v k):=by
  have p0:0≤a:=sum ▸ Finset.sum_nonneg fun i _=>xp i
  have linear: (∑i∈Finset.range (k+1),2*x i*v i)≤2*a*v k:=by
    rw [←sum,Finset.mul_sum,Finset.sum_mul];apply Finset.sum_le_sum;intro i hi;apply mul_le_mul_of_nonneg_left (vm (by have q:=Finset.mem_range.mp hi;omega));positivity [xp i]
  have last : (x k)^2*(v k)^2≤∑i∈Finset.range (k+1),(x i)^2*(v i)^2:=
    Finset.single_le_sum (fun i _=>mul_nonneg (sq_nonneg (x i)) (sq_nonneg (v i))) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have sq':(z*a)^2≤(x k)^2:=pow_le_pow_left₀ (mul_nonneg zp p0) large 2
  simp only [value,Finset.sum_sub_distrib]
  have inter:=mul_le_mul_of_nonneg_right sq' (sq_nonneg (v k))
  have lin:=mul_le_mul_of_nonneg_left linear (sq_nonneg z)
  have quad:=mul_le_mul_of_nonneg_left (inter.trans last) (sq_nonneg z)
  nlinarith only [lin,quad]

lemma partial_fee {z:ℝ} (zp:0≤z) {k:ℕ} (x v:ℕ→ℝ) (xp:∀i,0≤x i) (vp:∀i,0≤v i) (vm:Monotone v)
    (large:z*(∑i∈Finset.range (k+1),x i)≤x k):
    z^2*(∑i∈Finset.range (k+1),value (x i) ((x i)^2) (v i))≤1:=by
  apply (fee zp x v xp vp vm rfl large).trans;unfold value
  nlinarith only [sq_nonneg ((∑i∈Finset.range (k+1),x i)*(z^2*v k)-1)]
end
end LogisticRenewal.Motif.Ladder

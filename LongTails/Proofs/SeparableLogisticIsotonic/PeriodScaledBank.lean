import LongTails.Proofs.SeparableLogisticIsotonic.PeriodSelectedSource
namespace LogisticRenewal.Motif.FiniteBank
noncomputable section
open scoped RealInnerProductSpace
variable {p d:ℕ→ℝ} {n:ℕ} {C:ℝ}
def scaled (B:FiniteBank p d 0 n C) (z:ℝ) (zp:0≤z):FiniteBank (fun i=>z*p i) d 0 n C:= by
  let :=B.ng;let :=B.ip
  refine ⟨B.E,B.r,fun i=>z • B.pos i,B.u,by rw [B.origin,smul_zero],B.cost,B.separates,B.exact_radius,?_,?_,?_⟩
  · intro i hi;rw [real_inner_smul_left,B.contact i hi,mul_zero]
  · intro i hi t ht;rw [real_inner_smul_left];exact mul_nonneg zp (B.supports i hi t ht)
  · intro i hi;rw [B.evolves i hi,smul_add,smul_smul]
lemma path_norm (B:FiniteBank p d 0 n C) (pos:∀i<n,0≤p i) (rad:∀i<n,|d i|≤1) (t:ℕ) (ht:t≤n):
    ‖B.pos t‖≤∑i∈Finset.range t,p i:=by
  let :=B.ng;let :=B.ip
  induction t with
  | zero=>simp [B.origin]
  | succ t ih=>
    have lt:t<n:=by omega
    have radius:=B.exact_radius t lt
    simp only [real_inner_self_eq_norm_sq,Nat.zero_add] at radius
    have norm:‖B.r t‖≤1:=by
      have bnd:=sq_le_sq₀ (abs_nonneg (d t)) (show (0:ℝ)≤1 by norm_num) |>.mpr (rad t lt)
      rw [sq_abs] at bnd;nlinarith only [bnd,radius,norm_nonneg (B.r t)]
    rw [B.evolves t lt,Finset.sum_range_succ,Nat.zero_add]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pos _ lt)]
    exact add_le_add (ih lt.le) (by simpa using mul_le_mul_of_nonneg_left norm (pos t lt))
end
end LogisticRenewal.Motif.FiniteBank

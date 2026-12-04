import LongTails.Proofs.SeparableLogisticTriple

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPairTransfer

open SeparableLogisticTrajectory SeparableLogisticTriple

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma visited (x : ι → E) {i j k : ι} (C : Triple i j k) (v : ℕ) {B m θ δ : ℝ}
    (hB : 0<B) (hθ : 0<θ) (hm : 0<m) (hδ : δ≤m/100) (ho : θ≤m/100) (he : 1/(B*θ)≤δ)
    (hs : 0≤score x B v j) (hh : 19/20≤‖x j‖^2) (hy : -1≤⟪x i,x j⟫) (hz : -1≤⟪x k,x j⟫)
    (h₀ : m≤∑ l,weight x B v l) (h₁ : m≤∑ l,weight x B (v+1) l)
    (z₀ : weight x B v k≤θ) (z₁ : weight x B (v+1) k≤θ) :
    θ≤weight x B v i ∨ θ≤weight x B (v+1) i := by
  by_contra! hn
  rw [C.sum] at h₀ h₁
  have h (l) : 0≤weight x B v l := Real.sigmoid_nonneg _
  have next := (margin_touched x hB hθ (v+1) j (by linarith only [h₁,hn.2,z₁,ho,hm])).trans he
  change score x B (v+1) j≤δ at next
  rw [C.update,real_inner_self_eq_norm_sq] at next
  nlinarith only [hs,next,mul_le_mul_of_nonneg_left hh (h j),mul_le_mul_of_nonneg_left hy (h i),
    mul_le_mul_of_nonneg_left hz (h k),h₀,hn.1,z₀,ho,hδ,hm]

noncomputable def mass (x : ι → E) (B : ℝ) (s v : ℕ) (i : ι) := coeff x B v i-coeff x B s i

lemma component (x : ι → E) {i j k : ι} (C : Triple i j k) {s v : ℕ} (hs : s≤v) {B θ δ ρ : ℝ}
    (hB : 0<B) (hθ : 0<θ) (he : 1/(B*θ)≤δ) (hp : 0≤ρ) (hs₀ : 0≤score x B s i)
    (hX : 19/20≤‖x i‖^2) (hxy : -ρ≤⟪x j,x i⟫) (hz : -1≤⟪x k,x i⟫)
    (z₀ : mass x B s (v+1) k≤δ) (hv : θ≤weight x B v i ∨ θ≤weight x B (v+1) i) :
    19/20*mass x B s v i≤ρ*mass x B s (v+1) j+2*δ := by
  obtain ⟨t,vt,tv,hwt⟩ : ∃ t,v≤t ∧ t≤v+1 ∧ θ≤weight x B t i := by
    rcases hv with h|h
    · exact ⟨v,le_rfl,Nat.le_succ v,h⟩
    · exact ⟨v+1,Nat.le_succ v,le_rfl,h⟩
  have hscore := (margin_touched x hB hθ t i hwt).trans he
  have eq := congrArg (fun w => ⟪w,x i⟫) (point_interval x B s t)
  change ⟪point x B s+∑ l,(coeff x B t l-coeff x B s l) • x l,x i⟫=⟪point x B t,x i⟫ at eq
  rw [inner_add_left,sum_inner] at eq
  simp only [real_inner_smul_left] at eq
  rw [C.sum,real_inner_self_eq_norm_sq] at eq
  change score x B s i+(mass x B s t i*‖x i‖^2+mass x B s t j*⟪x j,x i⟫+mass x B s t k*⟪x k,x i⟫)=_ at eq
  have hnon (l) : 0≤mass x B s t l := sub_nonneg.mpr (coeff_mono x B l (hs.trans vt))
  have le (l) {u w} (h : u≤w) : mass x B s u l≤mass x B s w l := sub_le_sub_right (coeff_mono x B l h) _
  nlinarith only [eq,hscore,hs₀,le i vt,mul_le_mul_of_nonneg_left hX (hnon i),
    mul_le_mul_of_nonneg_left hxy (hnon j),mul_le_mul_of_nonneg_left hz (hnon k),le k tv,z₀,
    mul_le_mul_of_nonneg_left (le j tv) hp]

lemma growth (x : ι → E) {i j k : ι} (C : Triple i j k) {s v : ℕ} (hs : s≤v)
    {B θ δ m ρ : ℝ} (hB : 0<B) (hθ : 0<θ) (hm : 0<m) (he : 1/(B*θ)≤δ)
    (hδ : δ≤m/100) (ho : θ≤m/100) (hp : 0≤ρ) (hr : ρ≤1)
    (hX : 19/20≤‖x i‖^2) (hY : 19/20≤‖x j‖^2) (hxy : -ρ≤⟪x i,x j⟫)
    (hzx : -1≤⟪x k,x i⟫) (hzy : -1≤⟪x k,x j⟫)
    (fi : 0≤score x B s i) (fj : 0≤score x B s j) (vi : 0≤score x B v i) (vj : 0≤score x B v j)
    (h₀ : m≤∑ l,weight x B v l) (h₁ : m≤∑ l,weight x B (v+1) l)
    (z₀ : weight x B v k≤θ) (z₁ : weight x B (v+1) k≤θ) (z₂ : mass x B s (v+1) k≤δ)
    (hstart : m/2≤mass x B s v i+mass x B s v j) :
    (mass x B s v i+mass x B s v j)/2≤ρ*(mass x B s (v+1) i+mass x B s (v+1) j) := by
  have cc : ⟪x j,x i⟫=⟪x i,x j⟫ := real_inner_comm _ _
  have hx' : -1≤⟪x i,x j⟫ := by linarith only [hxy,hr]
  have ii := visited x C v hB hθ hm hδ ho he vj hY hx' hzy h₀ h₁ z₀ z₁
  have jj := visited x C.swap v hB hθ hm hδ ho he vi hX (cc ▸ hx') hzx h₀ h₁ z₀ z₁
  have e := component x C hs hB hθ he hp fi hX (cc ▸ hxy) hzx z₂ ii
  have f := component x C.swap hs hB hθ he hp fj hY hxy hzy z₂ jj
  nlinarith only [e,f,hstart,hδ,hm]

end LongTails.Proofs.SeparableLogisticPairTransfer

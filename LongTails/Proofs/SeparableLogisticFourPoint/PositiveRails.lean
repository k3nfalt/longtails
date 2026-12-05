import LongTails.Proofs.SeparableLogisticFourPoint.FiniteBlockShooting

namespace LongTails.Proofs.SeparableLogisticBlockShooting

open Set

def mix (l h t : ℝ) := (1-t)*l+t*h

lemma mix_range {l h t : ℝ} (order : l≤h) (a : t∈Icc (0:ℝ) 1) :
    mix l h t ∈ Icc l h := by
  constructor <;> dsimp [mix] <;>
    nlinarith only [mul_nonneg a.1 (sub_nonneg.mpr order),
      mul_nonneg (sub_nonneg.mpr a.2) (sub_nonneg.mpr order)]

noncomputable def loRail (δ : ℝ) (j : ℕ) := δ/50*(1+9*δ/4)^j
noncomputable def hiRail (δ : ℝ) (j : ℕ) := 3*δ/25*(1+7*δ/4)^j
noncomputable def rail (δ : ℝ) (j : ℕ) (a : ℝ) := mix (loRail δ j) (hiRail δ j) a

private lemma inverse_power {v : ℝ} (vp : 0≤v) (i : ℕ) (small : (i:ℝ)*v<1) :
    (1-(i:ℝ)*v)*(1+v)^i≤1 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    push_cast at small ⊢
    have ht : (i:ℝ)*v<1 := by nlinarith only [vp,small]
    have non : 0≤(1+v)^i := pow_nonneg (by linarith only [vp]) _
    have h : (1-((i:ℝ)+1)*v)*(1+v)≤1-(i:ℝ)*v := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (sq_nonneg v),sq_nonneg v]
    rw [pow_succ]
    nlinarith only [ih ht,mul_le_mul_of_nonneg_right h non]

lemma rail_bounds {δ : ℝ} {j K : ℕ} (dp : 0<δ) (limit : (K:ℝ)*δ∈Icc (6/25:ℝ) (13/50))
    (jle : j≤K) : δ/50≤loRail δ j ∧ loRail δ j≤δ/20 ∧ 3*δ/25≤hiRail δ j ∧
    hiRail δ j≤3*δ/10 ∧ (j=K → 17*δ/100≤hiRail δ j) := by
  have jr : (j:ℝ)*δ≤(K:ℝ)*δ := mul_le_mul_of_nonneg_right (by exact_mod_cast jle) dp.le
  have power (v : ℝ) (vp : 0≤v) (cap : v≤9*δ/4) : 1≤(1+v)^j ∧ (1+v)^j≤5/2 := by
    have jv : (j:ℝ)*v≤3/5 := by
      nlinarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) j),jr,limit.2]
    have q := inverse_power vp j (by linarith only [jv])
    have one : 1≤(1+v)^j := one_le_pow₀ (by linarith only [vp])
    refine ⟨one,?_⟩
    nlinarith only [q,mul_le_mul_of_nonneg_right jv (zero_le_one.trans one)]
  have a := power (9*δ/4) (by positivity) le_rfl
  have b := power (7*δ/4) (by positivity) (by linarith only [dp])
  dsimp only [loRail,hiRail]
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left a.1 dp.le]
  · nlinarith only [mul_le_mul_of_nonneg_left a.2 dp.le]
  · nlinarith only [mul_le_mul_of_nonneg_left b.1 dp.le]
  · nlinarith only [mul_le_mul_of_nonneg_left b.2 dp.le]
  · rintro rfl
    have h := one_add_mul_le_pow (show -(2:ℝ)≤7*δ/4 by linarith only [dp]) j
    nlinarith only [mul_le_mul_of_nonneg_left h dp.le,mul_le_mul_of_nonneg_left limit.1 dp.le,dp]

lemma old_faces {I : Type*} (i : I) (δ z w n : Box I → ℝ) (j K : ℕ)
    (cont : Continuous n) (cw : Continuous w) (jle : j≤K)
    (dp : ∀x,0<δ x) (lim : ∀x,(K:ℝ)*δ x∈Icc (6/25:ℝ) (13/50))
    (state : ∀x,z x=rail (δ x) j (x.val i))
    (ordinary : j<K → ∀x,(1+7*δ x/4)*z x ≤ w x ∧ w x ≤ (1+9*δ x/4)*z x)
    (reset : j=K → ∀x,z x-δ x/20 ≤ w x ∧ w x ≤ z x-3*δ x/100)
    (next : ∀x,n x∈Icc (loRail (δ x) (if j=K then 0 else j+1))
      (hiRail (δ x) (if j=K then 0 else j+1))) :
    faces i (fun x=>n x-w x) := by
  refine ⟨cont.sub cw,?_,?_⟩
  · intro x face
    have eq : z x=loRail (δ x) j := by simp [state x,rail,mix,face]
    have a := (next x).1
    by_cases h : j=K
    · simp only [h,↓reduceIte,loRail,pow_zero,mul_one] at a
      have b := (rail_bounds (dp x) (lim x) jle).2.1
      linarith only [eq,b,(reset h x).2,a]
    · simp only [h,↓reduceIte,loRail,pow_succ] at a
      have q := (ordinary (by omega) x).2
      rw [eq] at q
      dsimp only [loRail] at q
      nlinarith only [q,a]
  · intro x face
    have eq : z x=hiRail (δ x) j := by simp [state x,rail,mix,face]
    have a := (next x).2
    by_cases h : j=K
    · simp only [h,↓reduceIte,hiRail,pow_zero,mul_one] at a
      have b := (rail_bounds (dp x) (lim x) jle).2.2.2.2 h
      linarith only [eq,b,(reset h x).1,a]
    · simp only [h,↓reduceIte,hiRail,pow_succ] at a
      have q := (ordinary (by omega) x).1
      rw [eq] at q
      dsimp only [hiRail] at q
      nlinarith only [q,a]

lemma forward_faces {I : Type*} (i : I) (a b v p : Box I → ℝ)
    (cv : Continuous v) (cp : Continuous p) (eq : ∀x,v x=mix (a x) (b x) (x.val i))
    (bound : ∀x,p x ∈ Icc (a x) (b x)) : faces i (fun x=>p x-v x) := by
  refine ⟨cp.sub cv,?_,?_⟩
  · intro x z
    simpa [eq x,mix,z] using sub_nonneg.mpr (bound x).1
  · intro x o
    simpa [eq x,mix,o] using sub_nonpos.mpr (bound x).2

lemma margin_faces {I : Type*} (i : I) (p r b : Box I → ℝ)
    (cp : Continuous p) (cr : Continuous r) (width : ∀x,|r x|≤b x)
    (left : ∀x,x.val i=0 → b x≤p x) (right : ∀x,x.val i=1 → p x≤ -(b x)) :
    faces i (fun x=>p x-r x) := by
  exact ⟨cp.sub cr,fun x eq=>sub_nonneg.mpr ((abs_le.mp (width x)).2.trans (left x eq)),
    fun x eq=>sub_nonpos.mpr ((right x eq).trans (abs_le.mp (width x)).1)⟩

end LongTails.Proofs.SeparableLogisticBlockShooting

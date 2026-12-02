import LongTails.Proofs.BitBudgetLeaves

open scoped BigOperators

namespace LongTails.Proofs.BitBudgetInstance

open LongTails.Proofs.BitBudgetJets LongTails.Proofs.BitBudgetJets.J2
open LongTails.Proofs.BitBudgetProfiles LongTails.Proofs.BitBudgetLeaves
open LongTails.Proofs.AbcChainProfiles (pos pos_nonneg pos_of_nonneg pos_of_nonpos rr)
open LongTails.Proofs.EllSmoothProfiles

variable {ι : Type*} [Fintype ι]

def blockSet (blk : ι → ℕ) (j : ℕ) : Finset ι := Finset.univ.filter (fun i => blk i = j)

def workSet (blk : ι → ℕ) (T : ℕ) : Finset ι := Finset.univ.filter (fun i => T ≤ blk i)

structure Inst (ι : Type*) where
  u : ℕ → ι → ℝ
  v : ℕ → ι → ℝ

noncomputable def phiJ (q : J2) : J2 := (q.smul 2).comp psi dpsi ddpsi

noncomputable def dzJ (q : J2) : J2 := ((q.sub (const (1 / 8))).comp rc rr pos).smul (2 ^ 18)

def mJ (h χ q : J2) : J2 := (h.smul 8).sub ((χ.mul q).smul 3)

lemma abs_mul_le_of {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma phiJ_ok {q : J2} {a : ℝ} (hd : |q.d| ≤ 2 * a) (hs : |q.s| ≤ 6 * a ^ 2) :
    0 ≤ (phiJ q).v ∧ (phiJ q).v ≤ 1 ∧ (phiJ q).d ^ 2 ≤ 2400 * (1 - (phiJ q).v) * a ^ 2 ∧
      |(phiJ q).s| ≤ 636 * a ^ 2 := by
  have hv : (phiJ q).v = psi (2 * q.v) := rfl
  have hdd : (phiJ q).d = dpsi (2 * q.v) * (2 * q.d) := rfl
  have hss : (phiJ q).s = ddpsi (2 * q.v) * (2 * q.d) ^ 2 + dpsi (2 * q.v) * (2 * q.s) := rfl
  have h0 := psi_nonneg (2 * q.v)
  have h1 := psi_le_one (2 * q.v)
  have hqd2 : q.d ^ 2 ≤ 4 * a ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at this
    linarith [this, (by ring : (2 * a) ^ 2 = 4 * a ^ 2)]
  refine ⟨hv ▸ h0, hv ▸ h1, ?_, ?_⟩
  · rw [hdd, hv, mul_pow]
    have e1 := dpsi_sq_le (2 * q.v)
    have e2 : (2 * q.d) ^ 2 ≤ 16 * a ^ 2 := by nlinarith
    have e3 : dpsi (2 * q.v) ^ 2 * (2 * q.d) ^ 2 ≤ 150 * (1 - psi (2 * q.v)) * (16 * a ^ 2) :=
      mul_le_mul e1 e2 (sq_nonneg _) (by nlinarith)
    linarith
  · rw [hss]
    have e2 : (2 * q.d) ^ 2 ≤ 16 * a ^ 2 := by nlinarith
    have t1 : |ddpsi (2 * q.v) * (2 * q.d) ^ 2| ≤ 36 * (16 * a ^ 2) :=
      abs_mul_le_of (ddpsi_abs _) (by rw [abs_of_nonneg (sq_nonneg _)]; exact e2)
    have t2 : |dpsi (2 * q.v) * (2 * q.s)| ≤ 5 * (12 * a ^ 2) := by
      apply abs_mul_le_of
      · rw [abs_of_nonneg (dpsi_nonneg _)]; exact dpsi_le _
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have := abs_add_le (ddpsi (2 * q.v) * (2 * q.d) ^ 2) (dpsi (2 * q.v) * (2 * q.s))
    linarith

lemma dzJ_s_le {q : J2} {a : ℝ} (hv : |q.v| ≤ 1) (hd : |q.d| ≤ 2 * a) (hs : |q.s| ≤ 6 * a ^ 2) :
    |(dzJ q).s| ≤ 7 * 2 ^ 18 * a ^ 2 := by
  have hss : (dzJ q).s = 2 ^ 18 * (pos (q.v - 1 / 8) * (q.d - 0) ^ 2 + rr (q.v - 1 / 8) *
      (q.s - 0)) := rfl
  have hq1 : q.v - 1 / 8 ≤ 1 := by linarith [(abs_le.mp hv).2]
  have hqd2 : q.d ^ 2 ≤ 4 * a ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at this
    linarith [this, (by ring : (2 * a) ^ 2 = 4 * a ^ 2)]
  have t1 : |pos (q.v - 1 / 8) * (q.d - 0) ^ 2| ≤ 1 * (4 * a ^ 2) := by
    apply abs_mul_le_of
    · rw [abs_of_nonneg (pos_nonneg _)]; exact pos_le_of_le_one hq1
    · rw [sub_zero, abs_of_nonneg (sq_nonneg _)]; exact hqd2
  have t2 : |rr (q.v - 1 / 8) * (q.s - 0)| ≤ 1 / 2 * (6 * a ^ 2) := by
    apply abs_mul_le_of
    · rw [abs_of_nonneg (rr_nonneg _)]; exact rr_le_of_le_one hq1
    · rw [sub_zero]; exact hs
  have t3 := abs_add_le (pos (q.v - 1 / 8) * (q.d - 0) ^ 2) (rr (q.v - 1 / 8) * (q.s - 0))
  rw [hss, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 18)]
  nlinarith

lemma mJ_ok {h χ q : J2} {a ax h0 : ℝ} (hqv : |q.v| ≤ 1)
    (hqd : |q.d| ≤ 2 * a) (hqs : |q.s| ≤ 6 * a ^ 2) (hhv : |h.v - h0| ≤ 8)
    (hhd : |h.d| ≤ 4 * ax) (hhs : |h.s| ≤ 4 * ax ^ 2) (hχ0 : 0 ≤ χ.v) (hχ1 : χ.v ≤ 1)
    (hχd : |χ.d| ≤ 8 * ax) (hχs : |χ.s| ≤ 77 * ax ^ 2) :
    |(mJ h χ q).v - 8 * h0| ≤ 67 ∧ |(mJ h χ q).d| ≤ 56 * ax + 6 * a ∧
      |(mJ h χ q).s| ≤ 311 * (ax ^ 2 + a ^ 2) := by
  have hχv : |χ.v| ≤ 1 := by rw [abs_of_nonneg hχ0]; exact hχ1
  have ev : (mJ h χ q).v = 8 * h.v - 3 * (χ.v * q.v) := rfl
  have ed : (mJ h χ q).d = 8 * h.d - 3 * (χ.d * q.v + χ.v * q.d) := rfl
  have es : (mJ h χ q).s = 8 * h.s - 3 * (χ.s * q.v + 2 * (χ.d * q.d) + χ.v * q.s) := rfl
  have p1 := abs_le.mp (abs_mul_le_of hχv hqv)
  have p2 := abs_le.mp (abs_mul_le_of hχd hqv)
  have p3 := abs_le.mp (abs_mul_le_of hχv hqd)
  have p4 := abs_le.mp (abs_mul_le_of hχs hqv)
  have p5 := abs_le.mp (abs_mul_le_of hχd hqd)
  have p6 := abs_le.mp (abs_mul_le_of hχv hqs)
  have q1 := abs_le.mp hhv
  have q2 := abs_le.mp hhd
  have q3 := abs_le.mp hhs
  have cross : 2 * (ax * a) ≤ ax ^ 2 + a ^ 2 := by nlinarith [sq_nonneg (ax - a)]
  refine ⟨?_, ?_, ?_⟩
  · rw [ev, abs_le]; constructor <;> linarith
  · rw [ed, abs_le]; constructor <;> linarith
  · rw [es, abs_le]; constructor <;> nlinarith

noncomputable def qj (blk : ι → ℕ) (I : Inst ι) (j : ℕ) (p δ : ι → ℝ) : J2 :=
  qJ (blockSet blk j) (I.u j) p δ

noncomputable def stage (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (p δ : ι → ℝ) (j : ℕ) : Stage :=
  ⟨phiJ (qj blk I j p δ),
    mJ (hJ (workSet blk T) ((2 : ℝ) • I.v j) p δ) (chiJ (workSet blk T) ((2 : ℝ) • I.v j) p δ)
      (qj blk I j p δ),
    Real.sqrt (nsq (blockSet blk j) δ)⟩

noncomputable def finJ (blk : ι → ℕ) (T : ℕ) (p δ : ι → ℝ) : J2 :=
  (hJ (workSet blk T) 0 p δ).smul 8

noncomputable def blockJ (blk : ι → ℕ) (I : Inst ι) (p δ : ι → ℝ) (j : ℕ) : J2 :=
  ((nJ (blockSet blk j) p δ).smul (1 / 2)).sub (dzJ (qj blk I j p δ))

noncomputable def FJ (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (p δ : ι → ℝ) : J2 :=
  (fsum (Finset.range T) (blockJ blk I p δ)).add
    (mixFrom (stage blk T I p δ) (finJ blk T p δ) T 0)

noncomputable def Fv (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (p : ι → ℝ) : ℝ := (FJ blk T I p 0).v

lemma qj_valid (blk : ι → ℕ) (I : Inst ι) (j : ℕ) (p δ : ι → ℝ) :
    Valid (fun t : ℝ => qj blk I j (p + t • δ) δ) := qJ_valid _ _ p δ

lemma phiJ_valid {q : ℝ → J2} (hq : Valid q) : Valid (fun t => phiJ (q t)) :=
  Valid.comp (Valid.smul 2 hq) (fun _ => psi_hasDerivAt _) (fun _ => dpsi_hasDerivAt _)

lemma dzJ_valid {q : ℝ → J2} (hq : Valid q) : Valid (fun t => dzJ (q t)) :=
  Valid.smul _ (Valid.comp (hq.sub (valid_const _)) (fun _ => rc_hasDerivAt _)
    (fun _ => rr_hasDerivAt _))

lemma mJ_valid {h χ q : ℝ → J2} (hh : Valid h) (hχ : Valid χ) (hq : Valid q) :
    Valid (fun t => mJ (h t) (χ t) (q t)) :=
  (Valid.smul 8 hh).sub (Valid.smul 3 (hχ.mul hq))

theorem FJ_valid (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (p δ : ι → ℝ) :
    Valid (fun t : ℝ => FJ blk T I (p + t • δ) δ) :=
  (valid_fsum _ (fun j _ => (Valid.smul (1 / 2) (nJ_valid _ p δ)).sub
    (dzJ_valid (qj_valid blk I j p δ)))).add
    (mixFrom_valid (fun j => phiJ_valid (qj_valid blk I j p δ))
      (fun j => mJ_valid (hJ_valid _ _ p δ) (chiJ_valid _ _ p δ) (qj_valid blk I j p δ))
      (Valid.smul 8 (hJ_valid _ _ p δ)) T 0)

structure Inst.Ok (blk : ι → ℕ) (T : ℕ) (I : Inst ι) : Prop where
  hu : ∀ j, nsq (blockSet blk j) (I.u j) ≤ 1
  hv : ∀ j, nsq (workSet blk T) (I.v j) ≤ 1

def consts (r ax : ℝ) (hax : 0 ≤ ax) : MixConsts where
  r := r
  ax := ax
  δ₁ := 67
  α := 56
  γ := 6
  c := 2400
  c₂ := 636
  Cm := 311
  β := 9284
  Q := 2 ^ 38
  hax := hax
  hδ := by norm_num
  hα := by norm_num
  hγ := by norm_num
  hc := by norm_num
  hc₂ := by norm_num
  hCm := by norm_num
  hβ := by norm_num
  hβ2 := by norm_num
  hQ := by norm_num

lemma qj_bounds {blk : ι → ℕ} {T : ℕ} {I : Inst ι} (hI : I.Ok blk T) (j : ℕ) (p δ : ι → ℝ) :
    |(qj blk I j p δ).v| ≤ 1 ∧
      |(qj blk I j p δ).d| ≤ 2 * Real.sqrt (nsq (blockSet blk j) δ) ∧
      |(qj blk I j p δ).s| ≤ 6 * Real.sqrt (nsq (blockSet blk j) δ) ^ 2 := by
  have h1 := qJ_bounds (blockSet blk j) (I.u j) p δ (hI.hu j)
  refine ⟨?_, h1.1, ?_⟩
  · unfold qj; rw [qJ_v]; exact abs_qv_le _ _ _ (hI.hu j)
  · rw [Real.sq_sqrt (nsq_nonneg _ _)]; exact h1.2

lemma stage_ok {blk : ι → ℕ} {T : ℕ} {I : Inst ι} (hI : I.Ok blk T) (p δ : ι → ℝ) (j : ℕ) :
    StageOk (consts (8 * hv (workSet blk T) 0 p) (Real.sqrt (nsq (workSet blk T) δ))
      (Real.sqrt_nonneg _)) (stage blk T I p δ j) := by
  obtain ⟨hqv, hqd, hqs⟩ := qj_bounds hI j p δ
  have ha : 0 ≤ Real.sqrt (nsq (blockSet blk j) δ) := Real.sqrt_nonneg _
  have hax : 0 ≤ Real.sqrt (nsq (workSet blk T) δ) := Real.sqrt_nonneg _
  obtain ⟨f0, f1, fd, fs⟩ := phiJ_ok hqd hqs
  have hc : nsq (workSet blk T) ((2 : ℝ) • I.v j) ≤ 2 ^ 2 := by
    rw [nsq_two_smul]; have := hI.hv j; linarith
  have hhv : |(hJ (workSet blk T) ((2 : ℝ) • I.v j) p δ).v - hv (workSet blk T) 0 p| ≤ 8 := by
    rw [hJ_v]
    have := hv_sub_le (workSet blk T) ((2 : ℝ) • I.v j) p (by norm_num : (0 : ℝ) ≤ 2) hc
    linarith
  obtain ⟨hhd, hhs⟩ := hJ_bounds (workSet blk T) ((2 : ℝ) • I.v j) p δ
  obtain ⟨hχd, hχs⟩ := chiJ_bounds (workSet blk T) ((2 : ℝ) • I.v j) p δ
  have hsq : Real.sqrt (nsq (workSet blk T) δ) ^ 2 = nsq (workSet blk T) δ :=
    Real.sq_sqrt (nsq_nonneg _ _)
  obtain ⟨mv, md, ms⟩ := mJ_ok hqv hqd hqs hhv hhd (hsq.symm ▸ hhs)
    (by rw [chiJ_v]; exact chiv_nonneg _ _ _) (by rw [chiJ_v]; exact chiv_le_one _ _ _) hχd
    (hsq.symm ▸ hχs)
  exact ⟨ha, f0, f1, fd, fs, mv, md, ms⟩

lemma fin_ok (blk : ι → ℕ) (T : ℕ) (p δ : ι → ℝ) :
    FinOk (consts (8 * hv (workSet blk T) 0 p) (Real.sqrt (nsq (workSet blk T) δ))
      (Real.sqrt_nonneg _)) (finJ blk T p δ) := by
  obtain ⟨hhd, hhs⟩ := hJ_bounds (workSet blk T) 0 p δ
  have hax : 0 ≤ Real.sqrt (nsq (workSet blk T) δ) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (nsq (workSet blk T) δ) ^ 2 = nsq (workSet blk T) δ :=
    Real.sq_sqrt (nsq_nonneg _ _)
  have ev : (finJ blk T p δ).v = 8 * (hJ (workSet blk T) 0 p δ).v := rfl
  have ed : (finJ blk T p δ).d = 8 * (hJ (workSet blk T) 0 p δ).d := rfl
  have es : (finJ blk T p δ).s = 8 * (hJ (workSet blk T) 0 p δ).s := rfl
  have q2 := abs_le.mp hhd
  have q3 := abs_le.mp hhs
  have hA := nsq_nonneg (workSet blk T) δ
  refine ⟨?_, ?_, ?_⟩
  · change |(finJ blk T p δ).v - 8 * hv (workSet blk T) 0 p| ≤ 67
    rw [ev, hJ_v, sub_self, abs_zero]; norm_num
  · change |(finJ blk T p δ).d| ≤ 56 * Real.sqrt (nsq (workSet blk T) δ)
    rw [ed, abs_le]; constructor <;> linarith
  · change |(finJ blk T p δ).s| ≤ 311 * Real.sqrt (nsq (workSet blk T) δ) ^ 2
    rw [es, hsq, abs_le]; constructor <;> linarith

lemma bessel (blk : ι → ℕ) (T : ℕ) (δ : ι → ℝ) :
    (∑ j ∈ Finset.range T, nsq (blockSet blk j) δ) + nsq (workSet blk T) δ =
      nsq Finset.univ δ := by
  simp only [nsq, blockSet, workSet, Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  by_cases h : blk i < T
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.not_lt.mp h]

lemma mix_stage_bound {blk : ι → ℕ} {T : ℕ} {I : Inst ι} (hI : I.Ok blk T) (p δ : ι → ℝ)
    (n k : ℕ) :
    |(mixFrom (stage blk T I p δ) (finJ blk T p δ) n k).v - 8 * hv (workSet blk T) 0 p| ≤ 67 ∧
      |(mixFrom (stage blk T I p δ) (finJ blk T p δ) n k).s| ≤
        2 ^ 38 * (nsq (workSet blk T) δ + ∑ i ∈ Finset.range n, nsq (blockSet blk (k + i)) δ) := by
  have h := mixFrom_bound (consts (8 * hv (workSet blk T) 0 p)
    (Real.sqrt (nsq (workSet blk T) δ)) (Real.sqrt_nonneg _)) (stage blk T I p δ)
    (finJ blk T p δ) n k (fun i _ _ => stage_ok hI p δ i) (fin_ok blk T p δ)
  refine ⟨h.1, ?_⟩
  have h2 := h.2.2
  have e : ∀ i, (stage blk T I p δ i).a ^ 2 = nsq (blockSet blk i) δ :=
    fun i => Real.sq_sqrt (nsq_nonneg _ _)
  simp only [e] at h2
  have hsq : Real.sqrt (nsq (workSet blk T) δ) ^ 2 = nsq (workSet blk T) δ :=
    Real.sq_sqrt (nsq_nonneg _ _)
  change _ ≤ 2 ^ 38 * (Real.sqrt (nsq (workSet blk T) δ) ^ 2 + _) at h2
  rw [hsq] at h2
  exact h2

theorem FJ_s_bound {blk : ι → ℕ} {T : ℕ} {I : Inst ι} (hI : I.Ok blk T) (p δ : ι → ℝ) :
    |(FJ blk T I p δ).s| ≤ 2 ^ 39 * nsq Finset.univ δ := by
  have es : (FJ blk T I p δ).s = (∑ j ∈ Finset.range T, (blockJ blk I p δ j).s) +
      (mixFrom (stage blk T I p δ) (finJ blk T p δ) T 0).s := rfl
  have hb : ∀ j ∈ Finset.range T, |(blockJ blk I p δ j).s| ≤
      (1 + 7 * 2 ^ 18) * nsq (blockSet blk j) δ := by
    intro j _
    obtain ⟨hqv, hqd, hqs⟩ := qj_bounds hI j p δ
    have h1 := dzJ_s_le hqv hqd hqs
    rw [Real.sq_sqrt (nsq_nonneg _ _)] at h1
    have e : (blockJ blk I p δ j).s = 1 / 2 * (2 * nsq (blockSet blk j) δ) -
        (dzJ (qj blk I j p δ)).s := rfl
    have hn := nsq_nonneg (blockSet blk j) δ
    have h2 := abs_le.mp h1
    rw [e, abs_le]
    constructor <;> linarith
  have h1 : |∑ j ∈ Finset.range T, (blockJ blk I p δ j).s| ≤
      (1 + 7 * 2 ^ 18) * ∑ j ∈ Finset.range T, nsq (blockSet blk j) δ := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)
  have h2 := (mix_stage_bound hI p δ T 0).2
  simp only [zero_add] at h2
  have hB := bessel blk T δ
  have hS : 0 ≤ ∑ j ∈ Finset.range T, nsq (blockSet blk j) δ :=
    Finset.sum_nonneg fun j _ => nsq_nonneg _ _
  have hX := nsq_nonneg (workSet blk T) δ
  rw [es]
  have := abs_add_le (∑ j ∈ Finset.range T, (blockJ blk I p δ j).s)
    (mixFrom (stage blk T I p δ) (finJ blk T p δ) T 0).s
  nlinarith

lemma blockJ_v (blk : ι → ℕ) (I : Inst ι) (p δ : ι → ℝ) (j : ℕ) :
    (blockJ blk I p δ j).v = 1 / 2 * nsq (blockSet blk j) p -
      2 ^ 18 * rc (qv (blockSet blk j) (I.u j) p - 1 / 8) := by
  have e : (blockJ blk I p δ j).v = 1 / 2 * nsq (blockSet blk j) p -
      2 ^ 18 * rc ((qj blk I j p δ).v - 1 / 8) := rfl
  rw [e]; unfold qj; rw [qJ_v]

lemma stage_v (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (p δ : ι → ℝ) (j : ℕ) :
    (stage blk T I p δ j).φ.v = psi (2 * qv (blockSet blk j) (I.u j) p) ∧
      (stage blk T I p δ j).m.v = 8 * hv (workSet blk T) ((2 : ℝ) • I.v j) p -
        3 * (chiv (workSet blk T) ((2 : ℝ) • I.v j) p * qv (blockSet blk j) (I.u j) p) := by
  constructor
  · change psi (2 * (qj blk I j p δ).v) = _
    unfold qj; rw [qJ_v]
  · change 8 * (hJ _ _ p δ).v - 3 * ((chiJ _ _ p δ).v * (qj blk I j p δ).v) = _
    unfold qj; rw [qJ_v, hJ_v, chiJ_v]

lemma finJ_v (blk : ι → ℕ) (T : ℕ) (p δ : ι → ℝ) :
    (finJ blk T p δ).v = 8 * hv (workSet blk T) 0 p := by
  change 8 * (hJ _ _ p δ).v = _
  rw [hJ_v]

lemma mix_v_indep (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (p δ δ' : ι → ℝ) (n k : ℕ) :
    (mixFrom (stage blk T I p δ) (finJ blk T p δ) n k).v =
      (mixFrom (stage blk T I p δ') (finJ blk T p δ') n k).v := by
  apply mixFrom_v_congr
  · intro i
    rw [(stage_v blk T I p δ i).1, (stage_v blk T I p δ i).2, (stage_v blk T I p δ' i).1,
      (stage_v blk T I p δ' i).2]
    exact ⟨rfl, rfl⟩
  · rw [finJ_v, finJ_v]

theorem FJ_v_indep (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (p δ δ' : ι → ℝ) :
    (FJ blk T I p δ).v = (FJ blk T I p δ').v := by
  have e : ∀ δ, (FJ blk T I p δ).v = (∑ j ∈ Finset.range T, (blockJ blk I p δ j).v) +
      (mixFrom (stage blk T I p δ) (finJ blk T p δ) T 0).v := fun _ => rfl
  have h1 : ∑ j ∈ Finset.range T, (blockJ blk I p δ j).v =
      ∑ j ∈ Finset.range T, (blockJ blk I p δ' j).v :=
    Finset.sum_congr rfl fun j _ => by rw [blockJ_v, blockJ_v]
  rw [e δ, e δ', h1, mix_v_indep]

lemma FJ_v (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (p δ : ι → ℝ) : (FJ blk T I p δ).v = Fv blk T I p :=
  FJ_v_indep blk T I p δ 0

theorem Fv_zero_le {blk : ι → ℕ} {T : ℕ} {I : Inst ι} (hI : I.Ok blk T) :
    Fv blk T I 0 ≤ 67 := by
  have e : Fv blk T I 0 = (∑ j ∈ Finset.range T, (blockJ blk I 0 0 j).v) +
      (mixFrom (stage blk T I 0 0) (finJ blk T 0 0) T 0).v := rfl
  have hb : ∀ j ∈ Finset.range T, (blockJ blk I 0 0 j).v = 0 := by
    intro j _
    rw [blockJ_v]
    have h1 : nsq (blockSet blk j) (0 : ι → ℝ) = 0 := by simp [nsq]
    have h2 : qv (blockSet blk j) (I.u j) (0 : ι → ℝ) = 0 := by simp [qv, dot]
    rw [h1, h2, rc_of_nonpos (by norm_num)]
    norm_num
  have h1 := (mix_stage_bound hI 0 0 T 0).1
  rw [hv_zero_zero] at h1
  rw [e, Finset.sum_eq_zero hb]
  have := abs_le.mp h1
  linarith

theorem Fv_ge {blk : ι → ℕ} {T : ℕ} {I : Inst ι} (hI : I.Ok blk T) (p : ι → ℝ) :
    -(T * 2 ^ 16) - 67 ≤ Fv blk T I p := by
  have e : Fv blk T I p = (∑ j ∈ Finset.range T, (blockJ blk I p 0 j).v) +
      (mixFrom (stage blk T I p 0) (finJ blk T p 0) T 0).v := rfl
  have hb : ∀ j ∈ Finset.range T, -(2 ^ 16 : ℝ) ≤ (blockJ blk I p 0 j).v := by
    intro j _
    rw [blockJ_v]
    have h1 := nsq_nonneg (blockSet blk j) p
    have h2 := (abs_le.mp (abs_qv_le (blockSet blk j) (I.u j) p (hI.hu j))).2
    have h3 := rc_le_of_le_one (by linarith : qv (blockSet blk j) (I.u j) p - 1 / 8 ≤ 1)
    nlinarith
  have h1 := (mix_stage_bound hI p 0 T 0).1
  have h2 := hv_nonneg (workSet blk T) 0 p
  have h3 : ∑ _j ∈ Finset.range T, -(2 ^ 16 : ℝ) ≤ ∑ j ∈ Finset.range T, (blockJ blk I p 0 j).v :=
    Finset.sum_le_sum hb
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  rw [e]
  have := abs_le.mp h1
  linarith

end LongTails.Proofs.BitBudgetInstance

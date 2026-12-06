import LongTails.Proofs.GaussNewton.UpperBacktracking
import LongTails.Proofs.GaussNewton.UpperRates
import LongTails.Proofs.GaussNewton.UpperPhases

open Set
open LongTails.Proofs GaussNewtonWeakConvexity GaussNewtonThreeSquaresPL

namespace GaussNewton.Upper

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

structure AcceptedRun (three : Bool) (F : E → Y) (J : E → E →L[ℝ] Y)
    (x : ℕ → E) (m : ℕ → ℝ) : Prop where
  positive : ∀ k, 0 < m k
  minimum : ∀ k, IsMinOn (model three F J (m k) (x k)) univ (x (k+1)-x k)
  accept : ∀ k, ‖F (x (k+1))‖ ≤ model three F J (m k) (x k) (x (k+1)-x k)

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in

theorem fixed_run (three : Bool) (F : E → Y) (J : E → E →L[ℝ] Y) (x : ℕ → E) {L : ℝ}
    (hL : 0 < L) (hd : ∀ y, HasFDerivAt F (J y) y) (hj : ∀ y z, ‖J y-J z‖ ≤ L*‖y-z‖)
    (hm : ∀ k, IsMinOn (model three F J L (x k)) univ (x (k+1)-x k)) :
    AcceptedRun three F J x (fun _ ↦ L) := by
  refine ⟨fun _ ↦ hL, hm, fun k ↦ ?_⟩
  simpa only [add_sub_cancel] using model_majorization three F J (x k) (x (k+1)-x k)
    hL.le le_rfl hd hj

variable {three : Bool} {F : E → Y} {J : E → E →L[ℝ] Y} {x : ℕ → E} {m : ℕ → ℝ}

private theorem run_decrease (h : AcceptedRun three F J x m) (k : ℕ) :
    m k/2 * ‖x (k+1)-x k‖^2 ≤ ‖F (x k)‖-‖F (x (k+1))‖ := by
  linarith [model_gap three F J _ _ (h.positive k) (h.minimum k), h.accept k]

theorem run_antitone (h : AcceptedRun three F J x m) : Antitone (fun k ↦ ‖F (x k)‖) := by
  apply antitone_nat_of_succ_le
  intro k
  have hpos := h.positive k
  linarith [run_decrease h k, mul_nonneg (show 0 ≤ m k/2 by positivity) (sq_nonneg ‖x (k+1)-x k‖)]

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in
theorem run_comparison (h : AcceptedRun three F J x m) {b : ℝ} (k : ℕ) (hb : m k ≤ b) (w : E) :
    ‖F (x (k+1))‖ ≤ model three F J b (x k) w :=
  (h.accept k).trans ((show model three F J (m k) (x k) (x (k+1)-x k) ≤
    model three F J (m k) (x k) w from h.minimum k (mem_univ w)).trans
    (model_parameter_mono three F J (x k) w hb))

theorem stationarity_run (h : AcceptedRun three F J x m) {b c : ℝ}
    (hmb : ∀ k, m k ≤ b) (hc : ∀ k, c ≤ ‖F (x k)‖) (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range N, m k/2*‖x (k+1)-x k‖^2) ≤ ‖F (x 0)‖-‖F (x N)‖ ∧
    ‖F (x 0)‖-‖F (x N)‖ ≤ ‖F (x 0)‖-c ∧
    (∃ k<N, m k*‖x (k+1)-x k‖ ≤ Real.sqrt (2*b*(‖F (x 0)‖-c)/N)) ∧
    (∀ v : ℕ → E, (∀ k, IsMinOn (model three F J b (x k)) univ (v k)) →
      ∃ k<N, b*‖v k‖ ≤ Real.sqrt (2*b*(‖F (x 0)‖-c)/N)) ∧
    (∀ M, 0 < c → (∀ k, ‖J (x k)‖ ≤ M) → ∃ k<N,
      ‖(J (x k)).adjoint (F (x k))‖/‖F (x k)‖ ≤
        (1+M^2/(b*c))*Real.sqrt (2*b*(‖F (x 0)‖-c)/N)) := by
  have hb := (h.positive 0).trans_le (hmb 0)
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, m k/2*‖x (k+1)-x k‖^2) ≤ ‖F (x 0)‖-‖F (x n)‖ := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith [run_decrease h n]
  have hfix (v : ℕ → E) (hv : ∀ k, IsMinOn (model three F J b (x k)) univ (v k)) :
      ∃ k<N, b*‖v k‖ ≤ Real.sqrt (2*b*(‖F (x 0)‖-c)/N) := by
    apply (energy_and_short_step _ _ hb (fun k ↦ norm_nonneg (v k)) hc _ N hN).2.2
    intro k
    have hacc : ‖F (x k+(x (k+1)-x k))‖ ≤ model three F J (m k) (x k) (x (k+1)-x k) := by simpa only [add_sub_cancel] using h.accept k
    have hh := (accepted_model_bounds three F J _ _ _ (h.positive k) (hmb k)
      (h.minimum k) (hv k) hacc).2
    simpa only [add_sub_cancel] using hh
  refine ⟨hsum N,by linarith [hc N],?_,hfix,?_⟩
  · let d (k : ℕ) := m k*‖x (k+1)-x k‖/b
    have hs (k : ℕ) : b/2*(d k)^2 ≤ ‖F (x k)‖-‖F (x (k+1))‖ := by
      apply le_trans _ (run_decrease h k)
      dsimp [d]
      have hpos := h.positive k
      have hh := mul_nonneg (mul_nonneg hpos.le (sq_nonneg ‖x (k+1)-x k‖)) (sub_nonneg.mpr (hmb k))
      field_simp; nlinarith
    obtain ⟨k,hk,hd⟩ := (energy_and_short_step _ _ hb (fun k ↦ by dsimp [d]; have := h.positive k; positivity) hc hs N hN).2.2
    have hcancel : b*d k = m k*‖x (k+1)-x k‖ := by dsimp [d]; field_simp
    exact ⟨k,hk,hcancel ▸ hd⟩
  · intro M hcp hJ
    choose v hv using fun k ↦ model_min_exists three F J (x k) hb
    obtain ⟨k,hk,hs⟩ := hfix v hv
    have hf := hcp.trans_le (hc k)
    have hg := gradient_of_model_step three F J _ _ hb hf (hJ k) (hv k)
    have hconst := div_le_div_of_nonneg_left (sq_nonneg M) (mul_pos hb hcp)
      (mul_le_mul_of_nonneg_left (hc k) hb.le)
    refine ⟨k,hk,hg.trans ?_⟩
    exact mul_le_mul (by linarith) hs (by positivity) (by positivity)

theorem stationarity_budget (h : AcceptedRun three F J x (fun _ ↦ L)) {c ε : ℝ} (he : 0<ε)
    (hc : ∀ k, c ≤ ‖F (x k)‖) :
    let N := max 1 ⌈2*L*(‖F (x 0)‖-c)/ε^2⌉₊
    ∃ k<N, L*‖x (k+1)-x k‖ ≤ ε := by
  let a := 2*L*(‖F (x 0)‖-c)/ε^2
  let N := max 1 ⌈a⌉₊
  have hN : 0<N := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
  have hcap : a ≤ N := (Nat.le_ceil a).trans (by exact_mod_cast (le_max_right 1 ⌈a⌉₊))
  apply GaussNewtonStationarity.exists_small_step (f := fun k ↦ ‖F (x k)‖) (h.positive 0) he
    (fun _ ↦ norm_nonneg _) hc (by linarith : ‖F (x 0)‖≤c+(‖F (x 0)‖-c)) (run_decrease h) N hN hcap

theorem nondegenerate_root (F : E → Y) (J : E → E →L[ℝ] Y) (x : E) {μ : ℝ}
    (hμ : 0 < μ) (hF : ∀ y, HasFDerivAt F (J y) y)
    (hND : ∀ y, ‖F y‖ ≤ ‖F x‖ → ∀ u : Y, Real.sqrt μ*‖u‖ ≤ ‖(J y).adjoint u‖) :
    Function.Surjective (J x) ∧ ∃ z, F z = 0 ∧ ‖z-x‖ ≤ ‖F x‖/Real.sqrt μ := by
  refine ⟨fun r ↦ ?_,?_⟩
  · obtain ⟨z,hz,_⟩ := GaussNewtonDualInverse.dual_preimage (J x) (Real.sqrt_pos.mpr hμ)
      (hND x le_rfl) r
    exact ⟨z,hz⟩
  · by_cases hx : F x = 0
    · exact ⟨x,hx,by simp [hx]⟩
    obtain ⟨z,hz,hd⟩ := descent_curve F J x hF hμ (c := 0) le_rfl le_rfl (norm_pos_iff.mpr hx)
      (fun y hy ↦ by
        have hsq := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mpr
          (hND y hy (F y))
        simpa [mul_pow, Real.sq_sqrt hμ.le] using hsq)
    exact ⟨z,norm_eq_zero.mp hz,by simpa [Real.sqrt_sq (norm_nonneg _)] using hd⟩

theorem floor_run_adaptive (h : AcceptedRun three F J x m) (hM : ∀ k, m k ≤ L) {μ c e : ℝ}
    (hμ : 0 < μ) (hc : 0 < c) (he : 0 < e) (hfloor : ∀ y, c ≤ ‖F y‖)
    (hF : ∀ y, HasFDerivAt F (J y) y) (hJ : ∀ y z, ‖J y-J z‖ ≤ L*‖y-z‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → μ*(‖F y‖^2-c^2) ≤ ‖(J y).adjoint (F y)‖^2) (N : ℕ) :
    let d := ‖F (x 0)‖-c
    ((0 < d ∧ (2+16*L*‖F (x 0)‖/μ)*Real.log (d/e) ≤ N) → ‖F (x N)‖-c ≤ e) ∧
    (36*L*d/μ+(18+32*L*c/μ)*max (Real.log (max c (μ/L)/e)) 0 ≤ N → ‖F (x N)‖-c ≤ e) := by
  have hL : 0 < L := (h.positive 0).trans_le (hM 0)
  let g (k : ℕ) := ‖F (x k)‖-c
  have hg (k : ℕ) : 0 ≤ g k := sub_nonneg.mpr (hfloor _)
  have hstep (k : ℕ) : g (k+1) ≤ (1-μ/(16*L*(g k+c)+2*μ))*g k := by
    have hmono := run_antitone h
    have hx : c ≤ ‖F (x k)‖ := hfloor _
    rcases eq_or_lt_of_le hx with haz|hpos
    · have hgz : g k=0 := sub_eq_zero.mpr haz.symm
      rw [hgz,mul_zero]; dsimp [g]; linarith [hmono (Nat.le_succ k)]
    have hfp := hc.trans hpos
    have hpl0 (y : E) (hy : ‖F y‖ ≤ ‖F (x k)‖) := hPL y (hy.trans (hmono (Nat.zero_le k)))
    have hgc : g k+c = ‖F (x k)‖ := sub_add_cancel _ _
    rw [hgc]
    change ‖F (x (k+1))‖-c ≤ (1-μ/(16*L*‖F (x k)‖+2*μ))*(‖F (x k)‖-c)
    obtain ⟨un,hun⟩ := normModel_minimum_exists F J hL (x k)
    obtain ⟨ut,hut⟩ := squaredModel_minimum_exists F J (mul_pos hL hfp) (x k)
    cases three
    · have hv : ‖F (x (k+1))‖ ≤ normModel F J L (x k) un := by
        simpa [model] using run_comparison h k (hM k) un
      have hb := (floor_model_steps F J hL hF hJ (x k) _ _ hμ hc.le hpos hpl0 hun hut hv le_rfl).1
      refine hb.trans (mul_le_mul_of_nonneg_right (max_le ?_ ?_) (hg k))
      · have hh : μ/(16*L*‖F (x k)‖+2*μ) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by
          linarith [mul_nonneg hL.le hfp.le])
        linarith
      · have hh := div_le_div_of_nonneg_left hμ.le (by positivity : 0 < 16*L*‖F (x k)‖)
          (le_add_of_nonneg_right (by positivity : 0 ≤ 2*μ))
        linarith
    · have hnz := norm_pos_iff.mp hfp
      have hv : ‖F (x (k+1))‖ ≤ upperModel F J (L*‖F (x k)‖) (x k) ut := by
        simpa [model,hnz] using run_comparison h k (hM k) ut
      exact (floor_model_steps F J hL hF hJ (x k) _ _ hμ hc.le hpos hpl0 hun hut le_rfl hv).2
  have hh := positive_floor_budget g hL hμ hc he hg hstep N
  simpa only [g,sub_add_cancel] using hh

theorem floor_run (h : AcceptedRun three F J x (fun _ ↦ L)) {μ c e : ℝ}
    (hμ : 0 < μ) (hc : 0 < c) (he : 0 < e) (hfloor : ∀ y, c ≤ ‖F y‖)
    (hF : ∀ y, HasFDerivAt F (J y) y) (hJ : ∀ y z, ‖J y-J z‖ ≤ L*‖y-z‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → μ*(‖F y‖^2-c^2) ≤ ‖(J y).adjoint (F y)‖^2) (N : ℕ) :
    let d := ‖F (x 0)‖-c
    ((0 < d ∧ (2+16*L*‖F (x 0)‖/μ)*Real.log (d/e) ≤ N) → ‖F (x N)‖-c ≤ e) ∧
    (36*L*d/μ+(18+32*L*c/μ)*max (Real.log (max c (μ/L)/e)) 0 ≤ N → ‖F (x N)‖-c ≤ e) :=
  floor_run_adaptive h (fun _ ↦ le_rfl) hμ hc he hfloor hF hJ hPL N

omit [CompleteSpace Y] in

theorem backtracking_run_exists (three : Bool) (F : E → Y) (J : E → E →L[ℝ] Y)
    (x₀ : E) {s₀ L : ℝ} (hs : 0<s₀) (hL : 0 ≤ L) (hd : ∀ y, HasFDerivAt F (J y) y)
    (hj : ∀ y z, ‖J y-J z‖ ≤ L*‖y-z‖) :
    ∃ (x : ℕ → E) (s : ℕ → ℝ) (i : ℕ → ℕ), x 0=x₀ ∧ s 0=s₀ ∧
      AcceptedRun three F J x (fun k ↦ (2:ℝ)^(i k)*s k) ∧
      (∀ k, s (k+1)=(2:ℝ)^(i k)*s k/2) ∧
      (∀ (k j : ℕ), j < i k → ∃ v, IsMinOn (model three F J ((2:ℝ)^j*s k) (x k)) univ v ∧
        model three F J ((2:ℝ)^j*s k) (x k) v < ‖F (x k+v)‖) ∧
      ∀ N : ℕ, 0<N → (∀ k, (2:ℝ)^(i k)*s k ≤ max s₀ (2*L)) ∧
        (∑ k ∈ Finset.range N, ((i k:ℝ)+1)) ≤ 2*N+Real.logb 2 (max s₀ (2*L)/(2*s₀)) := by
  classical
  let S := E × {s : ℝ // 0<s}
  let trial (z : S) (i : ℕ) := (2:ℝ)^i*z.2.val
  have positive (z : S) (i : ℕ) : 0<trial z i := mul_pos (by positivity) z.2.property
  choose v hv using fun (z : S) (i : ℕ) ↦ model_min_exists three F J z.1 (positive z i)
  let good (z : S) (i : ℕ) := ‖F (z.1+v z i)‖ ≤ model three F J (trial z i) z.1 (v z i)
  have hall (z : S) (i : ℕ) (hi : L ≤ trial z i) : good z i :=
    model_majorization three F J z.1 _ hL hi hd hj
  have hex (z : S) : ∃ i, good z i := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (L/z.2.val) (by norm_num : (1:ℝ)<2)
    exact ⟨i,hall z i ((div_lt_iff₀ z.2.property).mp hi).le⟩
  let index z := Nat.find (hex z)
  let next (z : S) : S := (z.1+v z (index z),⟨trial z (index z)/2,half_pos (positive ..)⟩)
  let seq (k : ℕ) : S := next^[k] (x₀,⟨s₀,hs⟩)
  have step k : seq (k+1)=next (seq k) := Function.iterate_succ_apply' ..
  let i k := index (seq k)
  let x k := (seq k).1
  let s k := (seq k).2.val
  have xnext k : x (k+1)=x k+v (seq k) (i k) := by change (seq (k+1)).1=_; rw [step]
  have snext k : s (k+1)=(2:ℝ)^(i k)*s k/2 := by change (seq (k+1)).2.val=_; rw [step]
  have hfail (k j : ℕ) (hj : j < i k) : ¬good (seq k) j := Nat.find_min (hex _) hj
  have accepted : AcceptedRun three F J x (fun k ↦ (2:ℝ)^(i k)*s k) := by
    refine ⟨fun k ↦ positive (seq k) (i k),fun k ↦ ?_,fun k ↦ ?_⟩
    · rw [xnext,add_sub_cancel_left]; exact hv _ _
    · rw [xnext,add_sub_cancel_left]; exact Nat.find_spec (hex (seq k))
  refine ⟨x,s,i,rfl,rfl,accepted,snext,fun k j hj ↦ ?_,?_⟩
  · exact ⟨v (seq k) j,hv _ _,lt_of_not_ge (hfail k j hj)⟩
  · intro N hN
    exact backtracking_count s i hs snext (fun k j hj ↦ lt_of_not_ge fun h ↦ hfail k j hj (hall _ _ h)) N hN

end GaussNewton.Upper

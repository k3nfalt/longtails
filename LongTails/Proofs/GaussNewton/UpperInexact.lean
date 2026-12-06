import LongTails.Proofs.GaussNewton.Implementation
import LongTails.Proofs.GaussNewton.UpperBacktracking
import LongTails.Proofs.GaussNewton.UpperRates
import LongTails.Proofs.GaussNewton.UpperPhases

open Set
open scoped RealInnerProductSpace
open LongTails.Proofs GaussNewtonThreeSquaresPL

namespace GaussNewton.Upper
namespace Inexact

open GaussNewtonJMLR.Implementation (modelGradient model_expansion inexact_test)
local notation "Q" => GaussNewtonJMLR.Implementation.model

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in
private theorem model_eq (F : E → Y) (J : E → E →L[ℝ] Y) (x : E) {M : ℝ} (hf : 0 < ‖F x‖) (v : E) :
    Q (F x) (J x) M v = upperModel F J (M*‖F x‖) x v := by
  unfold GaussNewtonJMLR.Implementation.model upperModel squaredModel
  field_simp; ring

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in
private theorem model_zero (r : Y) (A : E →L[ℝ] Y) (M : ℝ) (hr : 0 < ‖r‖) :
    Q r A M 0 = ‖r‖ := by simp [GaussNewtonJMLR.Implementation.model]; field_simp; ring

omit [FiniteDimensional ℝ E] [CompleteSpace Y] in

theorem fraction_of_min (F : E → Y) (J : E → E →L[ℝ] Y) (x h v : E) {M θ : ℝ}
    (hf : 0 < ‖F x‖) (ht : 0 ≤ θ) (hv : IsMinOn (squaredModel F J (M*‖F x‖) x) univ v)
    (hfrac : θ*(Q (F x) (J x) M 0-Q (F x) (J x) M v) ≤ Q (F x) (J x) M 0-Q (F x) (J x) M h)
    (w : E) : θ*(Q (F x) (J x) M 0-Q (F x) (J x) M w) ≤ Q (F x) (J x) M 0-Q (F x) (J x) M h := by
  apply le_trans _ hfrac
  apply mul_le_mul_of_nonneg_left (sub_le_sub_left _ _) ht
  rw [model_eq F J x hf v,model_eq F J x hf w]
  exact upperModel_minimal F J x v w hf hv

theorem tested_fraction (r : Y) (J : E →L[ℝ] Y) {M : ℝ} (hM : 0 < M) (h : E)
    (htest : ‖modelGradient r J M h‖^2 ≤ M*(Q r J M 0-Q r J M h)) :
    ∀ w, (2:ℝ)/3*(Q r J M 0-Q r J M w) ≤ Q r J M 0-Q r J M h :=
  fun w ↦ inexact_test r J hM h w htest

theorem one_step (F : E → Y) (J : E → E →L[ℝ] Y) (x h : E) {M L μ θ : ℝ}
    (hM : 0 < M) (hML : M ≤ L) (hμ : 0 < μ) (hθ : 0 < θ) (hf : 0 < ‖F x‖)
    (hF : ∀ y, HasFDerivAt F (J y) y) (hJ : ∀ y z, ‖J y-J z‖ ≤ L*‖y-z‖)
    (hfraction : ∀ w, θ*(Q (F x) (J x) M 0-Q (F x) (J x) M w) ≤ Q (F x) (J x) M 0-Q (F x) (J x) M h)
    (hacc : ‖F (x+h)‖ ≤ Q (F x) (J x) M h) :
    ((∀ y, ‖F y‖ ≤ ‖F x‖ → μ*‖F y‖^2 ≤ ‖(J y).adjoint (F y)‖^2) →
       θ*(μ*‖F x‖/(2*(2*L*‖F x‖+μ))) ≤ ‖F x‖-‖F (x+h)‖) ∧
    ((∀ u : Y, Real.sqrt μ*‖u‖ ≤ ‖(J x).adjoint u‖) →
       θ*(μ*‖F x‖/(2*(L*‖F x‖+μ))) ≤ ‖F x‖-‖F (x+h)‖) := by
  have hL := hM.trans_le hML
  obtain ⟨v,hv⟩ := squaredModel_minimum_exists F J (mul_pos hL hf) x
  let f := ‖F x‖
  have hm : Q (F x) (J x) M v ≤ upperModel F J (L*f) x v := by
    rw [← model_eq F J x hf v]
    unfold GaussNewtonJMLR.Implementation.model
    linarith [mul_le_mul_of_nonneg_right hML (sq_nonneg ‖v‖)]
  have hh := hfraction v
  rw [model_zero _ _ _ hf] at hh
  have hdrop : θ*(f-upperModel F J (L*f) x v) ≤ f-‖F (x+h)‖ := by
    have hr := mul_le_mul_of_nonneg_left (sub_le_sub_left hm f) hθ.le
    linarith
  constructor
  · intro hPL
    have hgr := three_progress F J hL hF hJ x v hf le_rfl (by positivity)
      (solvable_comparisons F J x hF hμ hPL) hv le_rfl
    have heq : f/(2*(2*L*(1/μ)*f+1)) = μ*f/(2*(2*L*f+μ)) := by field_simp
    rw [heq] at hgr
    exact (mul_le_mul_of_nonneg_left hgr hθ.le).trans hdrop
  · intro hND
    have hg := GaussNewtonDualRates.squaredModel_dual_value F J (Real.sqrt_pos.mpr hμ)
      (mul_nonneg hL.le hf.le) x v hND hv
    rw [Real.sq_sqrt hμ.le] at hg
    have hbound : upperModel F J (L*f) x v ≤ f-μ*f/(2*(L*f+μ)) := by
      unfold upperModel
      apply (div_le_iff₀ (by positivity)).mpr
      have hden : 0 < L*f+μ := by dsimp [f]; positivity
      change squaredModel F J (L*f) x v ≤ L*f*f^2/(μ+L*f) at hg
      rw [add_comm μ] at hg
      have heq : (f-μ*f/(2*(L*f+μ)))*(2*f) = f^2 + L*f*f^2/(L*f+μ) := by
        ring_nf
        field_simp [show f*L+μ ≠ 0 by nlinarith only [hden]]
        ring
      change f^2 + squaredModel F J (L*f) x v ≤ (f-μ*f/(2*(L*f+μ)))*(2*f)
      rw [heq]; linarith
    exact (mul_le_mul_of_nonneg_left (le_sub_comm.mp hbound) hθ.le).trans hdrop

theorem phases {f u L μ θ : ℝ} (hf : 0 ≤ f) (hL : 0 < L) (hμ : 0 < μ) (hθ : 0 < θ)
    (h : θ*(μ*f/(2*(2*L*f+μ))) ≤ f-u) :
    (L*f ≤ μ → u ≤ (1-θ/6)*f) ∧ (μ ≤ L*f → θ*μ/(6*L) ≤ f-u) := by
  have hden : 0 < 2*(2*L*f+μ) := by positivity
  constructor
  · intro hsmall
    have he : μ/ (2*(2*L*f+μ)) ≥ 1/6 := (le_div_iff₀ hden).mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hf) hθ.le
    ring_nf at hh h ⊢
    linarith
  · intro hlarge
    have he : μ/(6*L) ≤ μ*f/(2*(2*L*f+μ)) := by
      apply (div_le_div_iff₀ (by positivity) hden).mpr
      nlinarith [mul_le_mul_of_nonneg_left hlarge hμ.le]
    refine le_trans ?_ h
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left he hθ.le

theorem gradient_test_of_relative_gap (r : Y) (J : E →L[ℝ] Y) (h v : E) {M : ℝ}
    (hM : 0 < M) (hf : 0 < ‖r‖) (hv : IsMinOn (Q r J M) univ v)
    (hrel : (2*(1+‖J‖^2/(M*‖r‖))+1)*(Q r J M h-Q r J M v) ≤ Q r J M 0-Q r J M v) :
    ‖modelGradient r J M h‖^2 ≤ M*(Q r J M 0-Q r J M h) := by
  let g := modelGradient r J M h
  let B := M + ‖J‖^2/‖r‖
  have hB : 0 < B := add_pos_of_pos_of_nonneg hM (by positivity)
  let w := h-B⁻¹ • g
  have hw : w-h = -(B⁻¹ • g) := by dsimp [w]; abel
  have he := model_expansion r J M h w
  rw [hw,map_neg,map_smul,norm_neg,norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hB)] at he
  change Q r J M w-Q r J M h = ⟪g,-(B⁻¹ • g)⟫ + _ + _ at he
  rw [inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at he
  have hJ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (J.le_opNorm g)
  rw [mul_pow] at hJ
  have hh := hv (mem_univ w)
  change Q r J M v ≤ Q r J M w at hh
  have hedge : ‖g‖^2 ≤ 2*B*(Q r J M h-Q r J M v) := by
    have hscale := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ (B⁻¹)^2/(2*‖r‖))
    have hid : -B⁻¹*‖g‖^2 + ((B⁻¹)^2/(2*‖r‖))*(‖J‖^2*‖g‖^2) + M/2*(B⁻¹*‖g‖)^2 = -‖g‖^2/(2*B) := by
      field_simp [hB.ne', hf.ne']; dsimp [B]; field_simp; ring
    have hu : Q r J M w-Q r J M h ≤ -‖g‖^2/(2*B) := by
      rw [← hid, he]; ring_nf at hscale ⊢; linarith
    have hh' : ‖g‖^2/(2*B) ≤ Q r J M h-Q r J M v := by rw [neg_div] at hu; linarith
    have hh'' := (div_le_iff₀ (by positivity : 0 < 2*B)).mp hh'
    linarith
  have hκ : M*(1+‖J‖^2/(M*‖r‖)) = B := by dsimp [B]; field_simp
  change ‖g‖^2 ≤ _
  have hrel' := mul_le_mul_of_nonneg_left hrel hM.le
  nlinarith [congrArg (· * (Q r J M h-Q r J M v)) hκ]

theorem history_span (x : ℕ → E) (J : ℕ → E →L[ℝ] Y)
    (h : ∀ k, x (k+1)-x k ∈ (J k).adjoint.range) (n : ℕ) :
    x n-x 0 ∈ ⨆ i : Fin n, (J i.val).adjoint.range := by
  induction n with
  | zero => simp
  | succ n ih =>
    let T : Submodule ℝ E := ⨆ i : Fin (n+1), (J i.val).adjoint.range
    have hle : (⨆ i : Fin n, (J i.val).adjoint.range) ≤ T := iSup_le fun i ↦
      (le_iSup (fun j : Fin (n+1) ↦ (J j.val).adjoint.range) i.castSucc)
    have hlast : (J n).adjoint.range ≤ T := le_iSup (fun i : Fin (n+1) ↦ (J i.val).adjoint.range) (Fin.last n)
    have hadd := T.add_mem (hlast (h n)) (hle ih)
    simpa using hadd

theorem zero_jacobian_trap (x : ℕ → E) (J : E → E →L[ℝ] Y) (hzero : J (x 0)=0)
    (hquery : ∀ n, x n-x 0 ∈ ⨆ i : Fin n, (J (x i.val)).adjoint.range) (n : ℕ) :
    x n=x 0 ∧ (⨆ i : Fin n, (J (x i.val)).adjoint.range) = ⊥ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hspan : (⨆ i : Fin n, (J (x i.val)).adjoint.range) = ⊥ := by
      apply le_antisymm _ bot_le
      apply iSup_le; intro i
      rw [(ih i.val i.isLt).1,hzero]; simp
    refine ⟨sub_eq_zero.mp ?_,hspan⟩
    simpa [hspan] using hquery n

theorem stationarity (F : E → Y) (J : E → E →L[ℝ] Y) (x v : ℕ → E) {L θ c : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) (hfloor : ∀ k, c ≤ ‖F (x k)‖)
    (hroot : ∀ k, F (x k) = 0 → x (k+1) = x k ∧ v k = 0)
    (hexact : ∀ k, IsMinOn (squaredModel F J (L*‖F (x k)‖) (x k)) univ (v k))
    (hinexact : ∀ k, F (x k) ≠ 0 →
      let q := Q (F (x k)) (J (x k)) L
      θ*(q 0-q (v k)) ≤ q 0-q (x (k+1)-x k) ∧ ‖F (x (k+1))‖ ≤ q (x (k+1)-x k))
    (N : ℕ) (hN : 0 < N) :
    ∃ k<N, L*‖v k‖ ≤ Real.sqrt (2*L*(‖F (x 0)‖-c)/(θ*N)) := by
  have hs (k : ℕ) : L/2*‖v k‖^2 ≤ ‖F (x k)‖/θ - ‖F (x (k+1))‖/θ := by
    by_cases hr : F (x k) = 0
    · obtain ⟨hx,hv⟩ := hroot k hr
      rw [hv,hx]; simp
    · obtain ⟨hfrac,hacc⟩ := hinexact k hr
      have hf := norm_pos_iff.mpr hr
      rw [model_zero _ _ _ hf,model_eq F J (x k) hf (v k)] at hfrac
      have hg := (three_model_decrease F J (x k) (v k) hL hf (hexact k)).2.2
      rw [← sub_div,le_div_iff₀ hθ]
      linarith [mul_le_mul_of_nonneg_left hg hθ.le]
  have h := (energy_and_short_step (fun k ↦ ‖F (x k)‖/θ) (fun k ↦ ‖v k‖) hL
    (fun k ↦ norm_nonneg _) (fun k ↦ div_le_div_of_nonneg_right (hfloor k) hθ.le) hs N hN).2.2
  have he : 2*L*(‖F (x 0)‖/θ-c/θ)/(N:ℝ) = 2*L*(‖F (x 0)‖-c)/(θ*N) := by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  simpa only [he] using h

private theorem run_budget (f : ℕ → ℝ) {C L μ θ : ℝ} (hC : 0<C) (hL : 0<L) (hm : 0<μ)
    (ht : 0<θ) (ht1 : θ≤1) (hn : ∀ k, 0≤f k) (ha : Antitone f)
    (hcoarse : ∀ k, μ ≤ L*f k → θ*μ/(C*L) ≤ f k-f (k+1))
    (hlocal : ∀ k, L*f k ≤ μ → f (k+1) ≤ (1-θ/6)*f k) :
    (∃ K : ℕ, (K:ℝ) ≤ C*L*f 0/(θ*μ) ∧ f K ≤ μ/L ∧
      ∀ j : ℕ, f (K+j) ≤ (1-θ/6)^j*(μ/L)) ∧
    (∀ ε>0, ∀ N : ℕ, C*L*f 0/(θ*μ)+(6/θ)*max (Real.log ((μ/L)/ε)) 0 ≤ N → f N ≤ ε) := by
  have hb : 0<θ*μ/(C*L) := by positivity
  obtain ⟨K,hK,hcount⟩ := coarse_phase f hn hb (a := μ/L) (fun k hk ↦ by
    have hmul := (div_le_iff₀ hL).mp hk
    linarith [hcoarse k (by linarith)])
  have hcap : (K:ℝ) ≤ C*L*f 0/(θ*μ) := by
    apply (le_div_iff₀ (mul_pos ht hm)).mpr
    have h := (div_le_iff₀ (mul_pos hC hL)).mp
      (show K*(θ*μ)/(C*L) ≤ f 0 by simpa [mul_div_assoc] using hcount)
    linarith
  have hloc k : f (K+k+1) ≤ (1-θ/6)*f (K+k) := by
    have hh := (le_div_iff₀ hL).mp ((ha (Nat.le_add_right K k)).trans hK.le)
    exact hlocal _ (by linarith)
  refine ⟨⟨K,hcap,hK.le,fun j ↦ ?_⟩,?_⟩
  · induction j with
    | zero => simpa using hK.le
    | succ j ih =>
      have h := mul_le_mul_of_nonneg_left ih (by linarith : 0≤1-θ/6)
      rw [pow_succ]; simpa [←Nat.add_assoc,mul_assoc,mul_left_comm,mul_comm] using (hloc j).trans h
  · intro ε he N hN
    have hpart : 0 ≤ (6/θ)*max (Real.log ((μ/L)/ε)) 0 := by positivity
    have hKN : K ≤ N := by exact_mod_cast (show (K:ℝ)≤N by linarith)
    have hb' : 1/(6/θ)=θ/6 := by field_simp
    have htime : (6/θ)*Real.log ((μ/L)/ε) ≤ (N-K : ℕ) := by
      rw [Nat.cast_sub hKN]
      linarith [mul_le_mul_of_nonneg_left (le_max_left (Real.log ((μ/L)/ε)) 0)
        (show 0≤6/θ by positivity)]
    have hout := linear_phase (fun i ↦ f (K+i)) (B := 6/θ) (by positivity) (div_pos hm hL) he
      (by simpa using hK.le) (fun k ↦ hn _) (fun k ↦ by simpa [hb',←Nat.add_assoc] using hloc k) (N-K) htime
    simpa [Nat.add_sub_of_le hKN] using hout

theorem iteration_budget (F : E → Y) (J : E → E →L[ℝ] Y) (x : ℕ → E) (m : ℕ → ℝ) {L μ θ : ℝ}
    (hm : 0<μ) (ht : 0<θ) (ht1 : θ≤1) (hM : ∀ k, 0<m k) (hML : ∀ k, m k ≤ L)
    (hF : ∀ y, HasFDerivAt F (J y) y) (hJ : ∀ y z, ‖J y-J z‖ ≤ L*‖y-z‖)
    (hroot : ∀ k, F (x k)=0 → x (k+1)=x k)
    (hstep : ∀ k, F (x k)≠0 →
      let q := Q (F (x k)) (J (x k)) (m k)
      (∀ w, θ*(q 0-q w) ≤ q 0-q (x (k+1)-x k)) ∧ ‖F (x (k+1))‖ ≤ q (x (k+1)-x k))
    (nd : Bool)
    (hreg : if nd then ∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → ∀ u : Y, Real.sqrt μ*‖u‖ ≤ ‖(J y).adjoint u‖
      else ∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → μ*‖F y‖^2 ≤ ‖(J y).adjoint (F y)‖^2) :
    let f (k : ℕ) := ‖F (x k)‖
    let C : ℝ := if nd then 4 else 6
    (∃ K : ℕ, (K:ℝ) ≤ C*L*f 0/(θ*μ) ∧ f K ≤ μ/L ∧
      ∀ j : ℕ, f (K+j) ≤ (1-θ/6)^j*(μ/L)) ∧
    (∀ ε>0, ∀ N : ℕ, C*L*f 0/(θ*μ)+(6/θ)*max (Real.log ((μ/L)/ε)) 0 ≤ N → f N ≤ ε) := by
  let f (k : ℕ) := ‖F (x k)‖
  have hn k : 0 ≤ f k := norm_nonneg _
  have hL := (hM 0).trans_le (hML 0)
  have ha : Antitone f := by
    apply antitone_nat_of_succ_le; intro k
    by_cases hz : F (x k)=0
    · simp [f,hroot k hz]
    have H := hstep k hz
    have hp := H.1 0
    rw [sub_self,mul_zero,model_zero _ _ _ (norm_pos_iff.mpr hz)] at hp
    exact H.2.trans (by change _ ≤ ‖F (x k)‖; linarith)
  let c : ℝ := if nd then 1 else 2
  have hc : 0<c := by dsimp [c]; split <;> norm_num
  have hglobal k : θ*(μ*f k/(2*(c*L*f k+μ))) ≤ f k-f (k+1) := by
    by_cases hz : F (x k)=0
    · simp [f,hroot k hz,hz]
    have H := hstep k hz
    have H' := one_step F J (x k) (x (k+1)-x k) (hM k) (hML k) hm ht (norm_pos_iff.mpr hz) hF hJ
      H.1 (by simpa only [add_sub_cancel] using H.2)
    cases nd
    · simpa [f,c] using H'.1 (fun y hy ↦ hreg y (hy.trans (ha (Nat.zero_le k))))
    · simpa [f,c] using H'.2 (hreg _ (ha (Nat.zero_le k)))
  let C : ℝ := if nd then 4 else 6
  have hC : 0<C := by dsimp [C]; split <;> norm_num
  have hid : C=2*(c+1) := by cases nd <;> norm_num [C,c]
  apply run_budget f hC hL hm ht ht1 hn ha
  · intro k hk
    have den : 0<2*(c*L*f k+μ) := by have := hn k; positivity
    have h1 : μ/(C*L) ≤ μ*f k/(2*(c*L*f k+μ)) := by
      apply (div_le_div_iff₀ (mul_pos hC hL) den).mpr
      rw [hid]; nlinarith [mul_le_mul_of_nonneg_left hk hm.le]
    rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left h1 ht.le).trans (hglobal k)
  · intro k hk
    have hc2 : c ≤ 2 := by cases nd <;> norm_num [c]
    have hl := div_le_div_of_nonneg_left (mul_nonneg hm.le (hn k))
      (by have := hn k; positivity : 0<2*(c*L*f k+μ))
      (by nlinarith [mul_le_mul_of_nonneg_right hc2 (mul_nonneg hL.le (hn k))] :
        2*(c*L*f k+μ) ≤ 2*(2*L*f k+μ))
    exact (phases (hn k) hL hm ht ((mul_le_mul_of_nonneg_left hl ht.le).trans (hglobal k))).1 hk

end Inexact
end GaussNewton.Upper

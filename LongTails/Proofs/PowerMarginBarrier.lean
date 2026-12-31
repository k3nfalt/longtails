import LongTails.Proofs.PowerMarginOutcome
import LongTails.Proofs.PowerMarginWeightedPick

open MeasureTheory ProbabilityTheory OracleTemplate Finset Real Module
open scoped unitInterval RealInnerProductSpace
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginContrast

open PowerMarginPrefix PowerMarginLink PowerMarginPolicy PowerMarginExecution
  PowerMarginHash PowerMarginRequest PowerMarginResponse PowerMarginBackdrop PowerMarginTerrain
  PowerMarginLogBook PowerMarginRegistry PowerMarginValley PowerMarginTube

variable {d n : ℕ} {p : Params} {a τ : ℝ} {M : Model}

variable (B : Grid d) (U : Split p.d d) (A : Space d →L[ℝ] Space d)
  (T : Tree n p.d) (H : Scale p M d a τ) {x : B.E}

structure Barrier (p : Params) (B : Grid d) (M : Model) (a τ : ℝ) (n l k r j : ℕ)
    extends Scale p M d a τ where
  dimension : 2*d ≤ p.d
  stable : B.Stable j
  length : n ≤ 2^l
  small : (1/2:ℝ)^k * 4 ≤ M.γ
  slope : 0 < M.a
  hγ : M.γ ≤ 2
  hδ : 32*M.δ ≤ 1
  mesh : 2*(1024*τ*(4*(1/2:ℝ)^B.l)+(4*B.l+2)*(2*n+1:ℝ)^2*(4/5:ℝ)^B.m) ≤
    12*(1024*τ)*B.R*√M.γ
  charge : ∀ (Q : Request n d) (D : Space d →L[ℝ] Space d),
    √r+(l+1)*B.cost Q D ht M l k ≤ √d/32
  scarce : (2:ℝ)^n*((2*n+1+1:ℝ)^2)^r * exp (-(d:ℝ)*r/2) ≤ 1/64
  trim : M.δ*M.γ^p.β*n ≤ 1/128
  room : 64*p.ε ≤ a*τ

variable {B A} {l k r j : ℕ} (P : Barrier p B M a τ n l k r j)

lemma gain_pos (q : Ball p.d × Ball p.d → I) (f : Point p.d → ℝ) {u : Ball p.d}
    (hu : IsMinOn f (Ball p.d) u.val) :
    0 ≤ gain T q (loss f u) :=
  sum_nonneg fun t _ => mul_nonneg ((PowerMarginPolicy.model T q).pos _ _)
    (sub_nonneg.mpr (hu (T.out t).property))

include P in
lemma barrier (hψ : Transfer p (power p)) : Hard p hψ n := by
  classical
  intro α hα D w hw hw'
  obtain ⟨S⟩ := split_exists P.dimension
  let Q (i) := req S (D i)
  obtain ⟨A,V,hA,hV,hx⟩ := PowerMarginRegistry.restrict w hw hw' (fun i => (Q i).book)
    P.hd (by push_cast; exact P.scarce)
  obtain ⟨v,hv,hvw,hvo,hmin,hmax⟩ := Grid.select w hw hw' hV
  let q (i) := output S A (D i) τ
  let f (i) := B.signal (Q i) A P.ht M (q i)
  have hh (i) (hi : 0 < v i) :
      -(1/32:ℝ) ≤ ∫ x, f i x ∂stdGaussian B.E := by
    have hh' (t) : (finrank ℝ (((Q i).panel A τ).P t n)ᗮ : ℝ) ≤ r :=
      by exact_mod_cast (hx i (hvo i hi) t τ (Request.time n)).le
    exact B.weak (Q i) A P.ht M (q i) P.hd P.length P.small P.slope P.hγ P.hδ
      P.mesh hh' (output_small S A (D i) τ) (P.charge _ _)
  obtain ⟨x,hfit,hf⟩ := Grid.Stable.choose v P.stable hv hmax
    (f:=f) (fun i => B.int_signal _ _ _ _ _)
    (fun i => B.signal_le (Q i) A P.ht M (q i) (output_small S A (D i) τ)) hh
  let g := goal B S A a τ x
  refine ⟨g,convex_scene S hfit.2.1 hfit.2.2 hfit.1.2 P.ha P.ht,
    lipschitz_scene S hfit.2.1 hfit.2.2 hfit.1.2 P.ha P.ht P.ht' hA P.hg,
    fun z y => (PowerMarginContrast.range S P.toScale hfit hA z y).trans P.hr,?_⟩
  intro u hu
  calc
    2*p.ε < a*τ*((∑ i, v i)/8 + ∑ i, v i*f i x) := by
      have he := P.hp.2.2.2.2.2.2
      nlinarith only [mul_le_mul_of_nonneg_left hmin (mul_pos P.ha P.ht).le,
        mul_le_mul_of_nonneg_left hf (mul_pos P.ha P.ht).le,P.room,he]
    _ = ∑ i, v i * (a*τ*(1/8+f i x)) := by
      simp_rw [mul_left_comm (v _) (a*τ)]
      rw [←mul_sum]
      simp only [mul_add,sum_add_distrib,←sum_mul]
      ring
    _ ≤ _ := sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left
        (outcome S (D i) P.toScale hfit hA hψ P.trim hu) (hv i)).trans
      (mul_le_mul_of_nonneg_right (hvw i) (gain_pos _ _ _ hu))

end LongTails.Proofs.PowerMarginContrast

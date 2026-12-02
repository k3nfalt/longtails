import LongTails.Setups.LocalGeneralizedSmoothConvex
import LongTails.Proofs.FinitePrefixExpectation
import LongTails.Proofs.RadiusFreeSherpaBasic
import LongTails.Proofs.Execution

namespace LongTails.Proofs.LocalOraclePrefix

open MeasureTheory OracleTemplate Setups
open LocalGeneralizedSmoothConvex (atPoint Space Reply)
open GeneralizedSmoothConvexFull (Params)

def reduced (p : Params) : Params := { p with d := p.d / 16, x0 := 0 }

lemma valid_reduced (p : Params) (hp : LocalGeneralizedSmoothConvex.spec.valid p) :
    GeneralizedSmoothConvexFull.spec.valid (reduced p) := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_⟩
  exact (Nat.le_div_iff_mul_le (by decide)).mpr ((Nat.mul_comm ..) ▸ hp.2.2.2.2.2)

lemma valid_old (p : Params) (hp : LocalGeneralizedSmoothConvex.spec.valid p) :
    GeneralizedSmoothConvexFull.spec.valid p := by
  have hh := valid_reduced p hp
  exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.trans (Nat.div_le_self ..)⟩

noncomputable abbrev oracle {d : ℕ} (f : Space d → ℝ) : Oracle (Space d) (Reply d) where
  answer _ q _ := atPoint f q.2

lemma admissible (p : Params) (hp : GeneralizedSmoothConvexFull.spec.valid p)
    (f : Space p.d → ℝ) (O : Oracle (Space p.d) (Space p.d))
    (h : GeneralizedSmoothConvexFull.spec.admissible p f O) :
    LocalGeneralizedSmoothConvex.spec.admissible p f (oracle f) := by
  obtain ⟨hc, hg, hd, hh, u, hu, hR⟩ := h
  let seed := (Classical.choice O.law.nonempty) 0
  let g := fun x => O.answer [] (0,x) seed
  have H : RadiusFreeSherpa.Hyp f g p.L0 p.L1 u :=
    ⟨hp.1, hp.2.1, hc, hg [] seed, hd [] seed, hh [] seed, hu⟩
  have he : gradient f = g := funext (fun x => (H.grad x).gradient)
  refine ⟨⟨hc, ?_, ?_, ?_⟩, fun _ _ _ => rfl, u, hu, hR⟩ <;> rw [he]
  · exact H.grad
  · exact H.continuous
  · exact H.segment_lipschitz

lemma translated_execute {d : ℕ} (x0 : Space d) (f : Space d → ℝ)
    (A : Algorithm (Space d) (Reply d) (Space d)) (N : ℕ) (seed : A.Seed) (w : ℕ → Unit) :
    execute (oracle (fun x => f (x-x0))) A (fun _ => N) seed w =
    A.output ((fun s => A.update s (atPoint f ((A.query s).2-x0)))^[N] (A.initial seed)) := by
  have he (x : Space d) : atPoint (fun y => f (y-x0)) x = atPoint f (x-x0) := by
    unfold atPoint
    congr 1
    funext v
    exact congrArg f (show x + v - x0 = x - x0 + v by abel)
  rw [execute_eq_of_answer_eq _ _ (fun h x _ => he x)]
  exact execute_iterate (fun x => atPoint f (x-x0)) A N seed

lemma local_eq {d m : ℕ} {f v : Space d → ℝ} (π : Fin m ↪ Fin d) (r : ℕ)
    {B θ : ℝ} (hB : 0 < B) (hθ : 0 < θ)
    (he : ∀ x, (‖x‖ < B → ∀ i : Fin m, r ≤ i.val → |x (π i)| ≤ θ) → v x = f x)
    (x : Space d) (hx : ‖x‖ < 2 * B → ∀ i : Fin m, r ≤ i.val → |x (π i)| ≤ θ/2) :
    atPoint v x = atPoint f x := by
  apply Filter.Germ.coe_eq.mpr
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min B (θ/2), lt_min hB (by positivity), ?_⟩
  intro h hh
  rw [dist_zero_right] at hh
  apply he
  intro hn i hi
  have hn' := norm_sub_le (x+h) h
  simp only [add_sub_cancel_right] at hn'
  have hxx : ‖x‖ < 2*B := by linarith [hh.trans_le (min_le_left _ _)]
  have hcoord : |h (π i)| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h (π i)
  change |x (π i) + h (π i)| ≤ θ
  linarith [abs_add_le (x (π i)) (h (π i)), hx hxx i hi, hh.trans_le (min_le_right _ _)]

lemma exists_failure {d k : ℕ} {S Ω Y : Type*} [MeasurableSpace Ω]
    (B θ D gap ε : ℝ) (hB : 0 ≤ B) (hθ : 0 < θ) (hD : 0 < D) (hgap : 0 ≤ gap)
    (hd : D + (k+1 : ℕ) ≤ d) (hsize : 2*((k+1 : ℕ) : ℝ)^2*(B^2/θ^2) ≤ D) (hε : 2*ε < gap)
    (partialReply : (Fin (k+1) ↪ Fin d) → ℕ → Space d → Y)
    (reply : (Fin (k+1) ↪ Fin d) → Space d → Y) (loss : (Fin (k+1) ↪ Fin d) → Space d → ℝ)
    (hp : ∀ π ρ r x, (∀ i, i.val ≤ r → π i = ρ i) → partialReply π r x = partialReply ρ r x)
    (he : ∀ π r x, r < k → (‖x‖ < B → ∀ i, r ≤ i.val → |x (π i)| ≤ θ) → partialReply π r x = reply π x)
    (hn : ∀ π x, 0 ≤ loss π x) (hnear : ∀ π x, |x (π (Fin.last k))| ≤ θ → gap ≤ loss π x)
    (hfar : ∀ π x, B ≤ ‖x‖ → gap ≤ loss π x) (query output : S → Space d)
    (update : S → Y → S) (initial : Ω → S) (P : ProbabilityMeasure Ω) :
    ∃ π : Fin (k+1) ↪ Fin d,
      let l := fun ω => loss π (output ((fun s => update s (reply π (query s)))^[k] (initial ω)))
      ¬ (Integrable l (P : Measure Ω) ∧ (∫ ω, l ω ∂(P : Measure Ω)) ≤ ε) := by
  classical
  have hkd : k+1 ≤ d := by exact_mod_cast (show ((k+1 : ℕ) : ℝ) ≤ (d : ℝ) by linarith)
  let J := Fin (k+1) ↪ Fin d
  let _ : Nonempty J := ⟨Fin.castLEEmb hkd⟩
  let i : Fin d := ⟨0, by omega⟩
  let code (j : J) : Space d := EuclideanSpace.single i ((Fintype.equivFin J j).val : ℝ)
  have hinj : Function.Injective code := by
    intro a b h
    have hv := congrArg (fun x : Space d => x i) h
    simp [code] at hv
    exact (Fintype.equivFin J).injective (Fin.ext hv)
  let enc (x : Space d) (v : Y) := code (Function.invFun (fun j => reply j x) v)
  let dec (x z : Space d) := reply (Function.invFun code z) x
  have hdec (x : Space d) (j : J) : dec x (enc x (reply j x)) = reply j x := by
    dsimp [dec, enc]
    rw [Function.leftInverse_invFun hinj]
    exact Function.apply_invFun_apply (f := fun j => reply j x) (a := j)
  apply FinitePrefixExpectation.exists_failure B θ D gap ε hB hθ hD hgap hd hsize hε
    (fun π r x => enc x (partialReply π r x)) (fun π x => enc x (reply π x)) loss
    (fun π ρ r x h => congrArg (enc x) (hp π ρ r x h))
    (fun π r x h hx => congrArg (enc x) (he π r x h hx)) hn hnear hfar query output
    (fun s z => update s (dec (query s) z)) initial P |>.imp
  intro j h
  simpa only [hdec] using h

end LongTails.Proofs.LocalOraclePrefix

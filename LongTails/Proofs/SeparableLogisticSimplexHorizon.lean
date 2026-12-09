import LongTails.Proofs.SeparableLogisticSimplexWitness
import LongTails.Proofs.SeparableLogisticShadowScale

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticSimplexWitness
open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticShadowScale
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticSimplexHorizon

set_option maxHeartbeats 1600000 in
lemma horizon {p : Params} {r : ℕ} (hn : r+1=(p.n : ℕ)) (hr : 2 ≤ r)
    (i : Fin r) (tail : List (Fin r)) (hnod : (i :: tail).Nodup) (m : ℕ) (hm : 0 < m)
    {s a g δ D Z V B : ℝ} (hg : 0 < g) (hg' : g ≤ 1/8) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : 0 < s) (he : s=1-((r : ℝ)-1)*a) (hnorm : (r : ℝ)*s=1/4)
    (hgeom : (r : ℝ)*g^2 ≤ s/6) (hD : D ≤ ((r : ℝ)*g^2/s)/4096)
    (hDs : D ≤ s/8) (hD' : D ≤ 1/64) (hDpos : 0 < D)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hl : 2*δ ≤ a^((2*m+1)*tail.length)*(D/2))
    (hacc : (p.n : ℝ)*p.ε < δ/4) (h0 : p.ε < Real.log 2)
    (hZ : (r : ℝ)+2 ≤ Z) (hZδ : 8 ≤ δ*Z) (hZD : 4 ≤ D*Z)
    (hV : 0 < V) (hV₁ : V ≤ (r : ℝ)*g^2/s/128) (hV₂ : V ≤ a*δ/4)
    (hscale : 4*Z*(((schedule m i tail).length : ℝ)+4)^2 ≤ B*V^2)
    (hsmall : ((schedule m i tail).length : ℝ)*(2*Real.log (2/δ)/B)
      ≤ min (D/2) (min (a*δ/4) (min δ (1/4)))) (hscl : Real.log (2/δ)/B ≤ δ/2) :
    ∃ I : Instance p, ∀ j ≤ (schedule m i tail).length, p.ε <
      loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  classical
  let index : (Fin r ⊕ Unit) ≃ Fin p.n := Fintype.equivOfCardEq (by simp; omega)
  let f : Fin r ↪ Fin p.n := Fin.castLEEmb (by omega)
  let last : Fin p.n := ⟨r,by omega⟩
  have hf (j : Fin r) : f j ≠ last := by
    intro h
    have hh := congrArg Fin.val h
    change (j : ℕ)=r at hh
    omega
  obtain ⟨u,v,hu,ho,hv⟩ := coordinate_frame f last hf (by omega : 0 < r) ha he
    (show 0 ≤ s-r*g^2 by linarith)
  let z := fun j : Fin r => if j=i then D/2 else 0
  let l := schedule m i tail
  have hzp (j : Fin r) : 0 ≤ z j := by dsimp [z]; split <;> positivity
  have hz : (∑ j,z j)=D/2 := by simp [z]
  have hab := above_mono a (hl.trans_eq (by simp [z] : _ = a^((2*m+1)*tail.length)*z i)) _ _
    (schedule_above ha ha' m hm i tail hnod z hzp)
  have hBp : 0 < B := by linarith
  obtain ⟨w,hw,ht⟩ := reverse_witness ha ha' (by simpa using (show ((r : ℝ)-1)*a ≤ 1 by linarith))
    hBp hδ hscl l z hzp hz.le (by linarith : D ≤ 1/4) hab hsmall
  let H := Real.exp (-(B*((r : ℝ)*g^2/s/128)))
  let C := (r : ℝ)*Real.exp (-(B*a*δ/4))
  have hsum : H+C ≤ (r+1)*Real.exp (-(B*V)) := by
    have h₁ := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hV₁ hBp.le))
    have h₂ := Real.exp_le_exp.mpr (show -(B*a*δ/4) ≤ -(B*V) by
      nlinarith [mul_le_mul_of_nonneg_left hV₂ hBp.le])
    dsimp only [H,C]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg r : 0 ≤ (r : ℝ))]
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  obtain ⟨err,err0,errs,errb⟩ := cumulative_errors l.length hB (by linarith : 2 ≤ Z)
    (by positivity : 0 ≤ (r : ℝ)) hZ hZδ hZD (by dsimp [H]; positivity) (by dsimp [C]; positivity)
    hsum (log_scale l.length hBp (by linarith) hV hscale)
  have hp : 0 ≤ 2*Real.log (2/δ)/B := by
    have hlog := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith) : 1 ≤ 2/δ)
    positivity
  have hz' : (∑ j, |z j|)=D/2 := by simpa only [abs_of_nonneg (hzp _)] using hz
  obtain ⟨I,hI⟩ := hard_prefix index u v i hg hg' (by simpa using hr') ha ha' hs
    (by simpa using he) (by simpa using hnorm) (by simpa using hgeom) (by simpa using hD)
    hDs hD' hu ho hv hR hγ rfl hBp l z w hw ht err err0 (fun j _ => by simpa [H,C] using errs j)
    (fun j hj => by
      rw [hz']; simp only [Fintype.card_fin]
      have hh := (le_min_iff.mp hsmall).1
      change (l.length : ℝ)*(2*Real.log (2/δ)/B) ≤ D/2 at hh
      nlinarith [mul_nonneg (Nat.cast_nonneg j) hp,(errb j hj).2])
    (fun j hj => by linarith [(errb j hj.le).1])
  refine ⟨I,fun j hj => ?_⟩
  have miss (t : ℕ) (hh : t ≤ j) :
      p.ε < loss I.val ((step I.val (B*(p.n : ℝ)/p.R^2))^[t] 0) := by
    cases t with
    | zero => simpa only [Function.iterate_zero_apply,loss_zero] using h0
    | succ t => apply hI t; change j ≤ l.length at hj; omega
  rw [stopped_of_miss I.val _ j (fun t h => miss t h.le)]
  exact miss j le_rfl

end LongTails.Proofs.SeparableLogisticSimplexHorizon

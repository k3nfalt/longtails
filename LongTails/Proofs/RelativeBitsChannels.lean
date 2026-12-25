import LongTails.Proofs.RelativeBitsGeometry
import LongTails.Proofs.RelativeBitsCounting
import LongTails.Proofs.RelativeBitsMask

open OracleTemplate

namespace LongTails.Proofs.RelativeBitsChannels

open LongTails.Setups.RelativeGradientBits
open RelativeBitsGeometry RelativeBitsCounting RelativeBitsMask
open BitBudgetHard BitBudgetInstance BitBudgetLeaves BitBudgetLowerBound BitBudgetStationarity

structure Block (d : ℕ) where
  T : ℕ
  a : ℝ
  s : ℝ
  start : Space d

variable {d m : ℕ} (X : Block d) (Y : Block m)

abbrev Signs (X : Block d) := Sig X.T (Fin d)

noncomputable def dataOf (w : Signs X) := inst (layout d) X.T w

noncomputable def obj (I : Inst (Fin d)) :=
  hardFn (layout d) X.T I X.a X.s X.start

noncomputable def certFn (I : Inst (Fin d)) :=
  center (layout d) X.T I X.a X.s X.start

lemma diff (I : Inst (Fin d)) : Differentiable ℝ (obj X I) :=
  d_hard _ _ _ _ _ _

lemma isoU (I : Inst (Fin d)) (j : ℕ) (x : Space d)
    (hq : qv (blockSet (layout d) j) (I.u j) (coords X.s X.start x) ≤ 1 / 8)
    (hw : 2 ≤ nsq (workSet (layout d) X.T) (coords X.s X.start x - (2 : ℝ) • I.v j)) :
    obj X I x = obj X (I.zeroU j) x ∧ gradient (obj X I) x = gradient (obj X (I.zeroU j)) x :=
  hard_iso _ _ _ _ _ _ _ _ (fun η => FJ_congr_u _ _ _ _ _ η hq hw)

lemma isoV (I : Inst (Fin d)) (j : ℕ) (x : Space d) (hj : 0 < j)
    (hq : qv (blockSet (layout d) (j - 1)) (I.u (j - 1)) (coords X.s X.start x) ≤ 1 / 8) :
    obj X I x = obj X (I.zeroV j) x ∧ gradient (obj X I) x = gradient (obj X (I.zeroV j)) x :=
  hard_iso _ _ _ _ _ _ _ _ (fun η => FJ_congr_v _ _ _ _ hj _ η (hq.trans (by norm_num)))

variable (p : Params) (U : Split p.d d m) (I : Inst (Fin d)) (J : Inst (Fin m))

noncomputable def loss := joint U (obj X I) (obj Y J)

noncomputable def surrogate (x : Point p) :=
  pair U (gradient (obj X I) (left U x))
    (if p.ρ ≤ 1 / 2 then p.ρ • gradient (certFn Y J) (right U x)
      else gradient (obj Y J) (right U x))

noncomputable def proxy (x : Point p) :=
  obj X I (left U x) + (if p.ρ ≤ 1 / 2 then p.ρ * certFn Y J (right U x)
    else obj Y J (right U x))

noncomputable def simulated (q : Query p) :=
  answer p (loss X Y p U I J) (proxy X Y p U I J) (surrogate X Y p U I J) q

lemma grad (x : Point p) :
    gradient (loss X Y p U I J) x =
      pair U (gradient (obj X I) (left U x)) (gradient (obj Y J) (right U x)) :=
  (joint_has _ _ _ (diff X I) (diff Y J) _).gradient

noncomputable def full : Channel (layout d) X.T X.s X.start (Query p) (Reply p) (Point p) where
  pt := Prod.fst
  read := left U
  send H := simulated X Y p U H J
  hu j H q hq hw := by
    obtain ⟨e, e'⟩ := isoU X H j (left U q.1) hq hw
    unfold simulated answer
    rw [grad, grad]
    unfold loss joint surrogate proxy
    rw [e, e']
  hv j H q hj hq := by
    obtain ⟨e, e'⟩ := isoV X H j (left U q.1) hj hq
    unfold simulated answer
    rw [grad, grad]
    unfold loss joint surrogate proxy
    rw [e, e']

noncomputable def partialInfo : Channel (layout m) Y.T Y.s Y.start (Query p) (Reply p) (Point p) where
  pt := Prod.fst
  read := right U
  send H := simulated X Y p U I H
  hu j H q hq hw := by
    obtain ⟨e, e'⟩ := isoU Y H j (right U q.1) hq hw
    have eb : certFn Y H (right U q.1) = certFn Y (H.zeroU j) (right U q.1) ∧
        gradient (certFn Y H) (right U q.1) =
        gradient (certFn Y (H.zeroU j)) (right U q.1) := center_u _ _ _ _ _ _ _ _ hq
    unfold simulated answer
    rw [grad, grad]
    unfold loss joint surrogate proxy
    rw [e, e', eb.1, eb.2]
  hv j H q hj hq := by
    obtain ⟨e, e'⟩ := isoV Y H j (right U q.1) hj hq
    unfold simulated answer
    rw [grad, grad]
    unfold loss joint surrogate proxy
    rw [e, e']
    rfl

noncomputable def decoder (q : Query p) (w : Word p) : Reply p :=
  ((surrogate X Y p U I J q.1, proxy X Y p U I J q.1), w)

lemma limited (n : ℕ) (hn : 0 < n → p.ρ ≤ 1 / 2) :
    Limited (partialInfo X Y p U I) (decoder X Y p U I) n := by
  intro j H q h
  refine ⟨(simulated X Y p U I H q).2, Prod.ext ?_ rfl⟩
  change (surrogate X Y p U I H q.1, proxy X Y p U I H q.1) =
    (surrogate X Y p U I (H.zeroV j) q.1, proxy X Y p U I (H.zeroV j) q.1)
  simp only [surrogate, proxy, hn h, ↓reduceIte]
  rfl

end LongTails.Proofs.RelativeBitsChannels

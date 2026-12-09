import LongTails.Proofs.SeparableLogisticCoupledBox
import LongTails.Proofs.SeparableLogisticMixedRows

namespace LongTails.Proofs.SeparableLogisticNominalScores

open SeparableLogisticMixedStages (Timing)
open SeparableLogisticMixedRows (gram)
open SeparableLogisticMixedPivots (Gate mass)
open SeparableLogisticShiftedScale (frame)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticShiftedStages SeparableLogisticShiftedPropagation SeparableLogisticShiftedOutput
open SeparableLogisticCoupledBox (Schedule Regular)
open SeparableLogisticClippedResidual (error)

inductive Action (K P : ℕ)
  | half
  | saturated (hot : Bool)
  | pivot (k : Fin K) (g : Gate P)
deriving DecidableEq

def Action.sign {K P : ℕ} : Action K P → Option Bool
  | .half | .pivot _ _ => none
  | .saturated b => some b

noncomputable def amount {K P : ℕ} (δ r v : ℝ) (w : Trace K P) : Action K P→ℝ
  | .half => 1/2
  | .saturated b => if b then 1 else 0
  | .pivot k g => mass (frame δ r w.β w.κ) (w.state δ r v k) (w.inputs k) g

noncomputable def matrix {K P : ℕ} (δ r : ℝ) (w : Trace K P) := gram (frame δ r w.β w.κ)

noncomputable def schedule {J K P : ℕ} (δ r v : ℝ) (word : Fin J→Fin 3→Action K P)
    (loc : Fin K×Gate P→Fin J×Fin 3) : Schedule J K P :=
  ⟨matrix δ r,fun w j i => error (matrix δ r w) (fun s a => amount δ r v w (word s a)) j i,
    fun j i => (word j i).sign,loc⟩

lemma unit {δ r v τ : ℝ} {K P : ℕ} (S : Scale δ r v) (w : Trace K P) (Q : w.inside τ) :
    ∀ i j,|matrix δ r w i j|≤1 := by
  intro i j
  let f := frame δ r w.β w.κ
  have C := (S.bounds Q.1 Q.2.1).1
  have a : |f.a|≤1 := abs_le.mpr ⟨by linarith only [C.angle,S.tiny],by linarith only [C.angle,S.pos]⟩
  have b : 0≤f.b := by linarith only [C.first.1]
  have dd : |f.d|≤1 := abs_le.mpr ⟨by linarith only [C.gap.2,C.first.1],by linarith only [C.gap.1,C.first.2]⟩
  have zz : |f.z|≤1 := abs_le.mpr ⟨by linarith only [C.diag.1],C.diag.2⟩
  have fb : f.b≤1 := C.first.2
  change |gram f i j|≤1
  fin_cases i <;> fin_cases j <;> simp [gram,abs_of_nonneg b,fb,dd,zz,a]

lemma changes {δ r v τ D : ℝ} {K P : ℕ} (S : Scale δ r v) (w u : Trace K P)
    (Q : w.inside τ) (U : u.inside τ) (dp : 0≤D) (rel : w.close u τ D) :
    ∀ i j,|matrix δ r w i j-matrix δ r u i j|≤D := by
  intro i j
  let f := frame δ r w.β w.κ
  let g := frame δ r u.β u.κ
  have H := S.lip Q.1 Q.2.1 U.1 U.2.1 dp rel.1 rel.2.1
  have ss : 88*δ^2≤1 := by nlinarith only [mul_le_mul_of_nonneg_left S.tiny S.pos.le,S.tiny,S.pos]
  have big := mul_le_mul_of_nonneg_right ss dp
  have ha : f.a=g.a := H.angle
  have af : |-f.a- -g.a|≤D := by rw [ha,sub_self,abs_zero];exact dp
  have bf : |-f.b- -g.b|≤D := by
    rw [neg_sub_neg,abs_sub_comm]
    nlinarith only [H.first,big,mul_nonneg (sq_nonneg δ) dp]
  have df : |f.d-g.d|≤D := by nlinarith only [H.gap,big,mul_nonneg (sq_nonneg δ) dp]
  have zf : |f.z-g.z|≤D := by linarith only [H.diag,big]
  change |gram f i j-gram g i j|≤D
  fin_cases i <;> fin_cases j <;> first | exact af | exact bf | exact df | exact zf | simpa [gram] using dp

lemma bounded {δ r v τ : ℝ} {K P : ℕ} (S : Scale δ r v) (T : Timing δ τ P K) (w : Trace K P)
    (Q : w.inside τ) (a : Action K P) : |amount δ r v w a|≤1 := by
  cases a with
  | half => norm_num [amount]
  | saturated b => cases b <;> norm_num [amount]
  | pivot j G =>
    have C := (S.bounds Q.1 Q.2.1).1
    have q := (invariants S T Q.1 Q.2.1 Q.2.2.1 w.inputs Q.2.2.2 j j.isLt.le).2
    obtain ⟨m,h⟩ := SeparableLogisticRelativePivots.local_range T C q (Q.2.2.2 j) G
    apply abs_le.mpr
    exact ⟨(show -1≤SeparableLogisticRelativePivots.scale δ G by linarith only [m]).trans h.1,h.2.trans (by linarith only [m])⟩

lemma secant {δ r v τ D : ℝ} {K P : ℕ} (S : Scale δ r v) (T : Timing δ τ P K) (w u : Trace K P)
    (Q : w.inside τ) (U : u.inside τ) (dp : 0≤D) (rel : w.close u τ D) (a : Action K P) :
    |amount δ r v w a-amount δ r v u a|≤128*D := by
  cases a with
  | half => change |(1/2:ℝ)-1/2|≤_;rw [sub_self,abs_zero];positivity
  | saturated b => cases b <;> simp [amount,dp]
  | pivot j G =>
    obtain ⟨hb,hk,hA,hω⟩ := Q
    obtain ⟨bb,kk,AA,vω⟩ := U
    obtain ⟨db,dk,da,dω⟩ := rel
    have C := (S.bounds hb hk).1
    have C' := (S.bounds bb kk).1
    have q := (invariants S T hb hk hA w.inputs hω j j.isLt.le).2
    have q' := (invariants S T bb kk AA u.inputs vω j j.isLt.le).2
    obtain ⟨_,dy,dx,dh⟩ := sensitivity S T hb hk hA bb kk AA w.inputs u.inputs hω vω dp db dk da dω j j.isLt.le
    exact SeparableLogisticMixedPivots.lip C C' dp (S.lip hb hk bb kk dp db dk) q q'
      (by linarith only [T.small,S.pos]) (hω j) (vω j) (dω j) dx dy dh G

lemma regular {J K P : ℕ} {δ r v τ : ℝ} (S : Scale δ r v) (T : Timing δ τ P K)
    (word : Fin J→Fin 3→Action K P) (loc : Fin K×Gate P→Fin J×Fin 3) :
    Regular (schedule δ r v word loc) τ (768*J) := by
  refine ⟨unit S,fun w u Q U D dp rel => changes S w u Q U dp rel,?_⟩
  intro w u Q U D dp rel s i
  have h := SeparableLogisticClippedResidual.error_lip (by norm_num : (0:ℝ)≤128) dp
    (unit S w Q) (changes S w u Q U dp rel) (fun j a => (bounded S T u U (word j a)).trans (by norm_num))
    (fun j a => secant S T w u Q U dp rel (word j a)) s i
  apply h.trans_eq
  ring

end LongTails.Proofs.SeparableLogisticNominalScores

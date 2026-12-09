import LongTails.Proofs.SeparableLogisticRelay.RelayInitialWeights
import LongTails.Proofs.SeparableLogisticRelay.RelayFarWeights
import LongTails.Proofs.SeparableLogisticRelay.RelayAngles
namespace LogisticUniformCollision.Param
open Replay RelayLip Warm Set
lemma word_binary (t:Fin 11) (i:Fin 3):prescribed (kind t) 0 0 i=0 ∨ prescribed (kind t) 0 0 i=1:=by
  cases kt:kind t <;> fin_cases i <;> norm_num [prescribed]
lemma same_sweep {B c e v ν:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ee:|e|≤μ) (vv:|v|≤μ)
    {j:ℕ} (le:j≤rounds B) (safe:∀a:ℝ,a=e ∨ a=v→∀t≤j,danger B (frame (V (rounds B)) c a) t≤1/1000)
    (cut:∀a:ℝ,a=e ∨ a=v→Real.exp (-B/1000)+atX B (frame (V (rounds B)) c a) j+atD B (frame (V (rounds B)) c a) j≤ν)
    (t:Fin 11) (i:Fin 3):
    let q:=fun a:ℝ=>let f:=frame (V (rounds B)) c a;weights B f (orbit B f (run B f j) t.val) i
    (q e≤ν ∧ q v≤ν) ∨ (1-q e≤ν ∧ 1-q v≤ν):=by
  intro q
  have Q (a:ℝ) (hx:a=e ∨ a=v):|q a-prescribed (kind t) 0 0 i|≤ν:=by
    have ax:|a|≤μ:=by rcases hx with rfl|rfl <;> assumption
    exact (old_binary large cp ax le (safe a hx) t i).trans (cut a hx)
  have x:=Q e (Or.inl rfl);have y:=Q v (Or.inr rfl)
  rcases word_binary t i with z|z
  · rw [z,sub_zero] at x y;exact Or.inl ⟨(le_abs_self _).trans x,(le_abs_self _).trans y⟩
  · rw [z,abs_le] at x y;exact Or.inr ⟨by linarith only [x.1],by linarith only [y.1]⟩
lemma far_cut {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ)
    {j:ℕ} (l:j≤shell (rounds B)):
    let f:=frame (V (rounds B)) c e
    B*(Real.exp (-B/1000)+atX B f j+atD B f j)≤3/10^22:=by
  intro f
  obtain ⟨_,_,_,_,_,sj,_,_,_⟩:=counts large
  have b:0<B:=by linarith only [large]
  have d:=tail_far large cp ep (l.trans sj) (fun k kh=>safeFar large cp ep k (kh.trans l))
  have x:atX B f j≤Real.exp (-(B*m)):=(le_max_left ..).trans d
  have y:atD B f j≤Real.exp (-(B*m)):=(le_max_right ..).trans d
  have η:=error large
  change B*Real.exp (-(B*m))≤1/10^22 at η
  have h:=Real.exp_le_exp.mpr (show -B/1000≤ -(B*m) by dsimp [m,μ];linarith only [b])
  nlinarith only [mul_le_mul_of_nonneg_left x b.le,mul_le_mul_of_nonneg_left y b.le,mul_le_mul_of_nonneg_left h b.le,η]
end LogisticUniformCollision.Param

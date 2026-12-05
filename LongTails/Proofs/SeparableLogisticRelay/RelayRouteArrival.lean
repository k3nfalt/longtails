import LongTails.Proofs.SeparableLogisticRelay.RelayRouteAdvance
namespace LogisticUniformCollision.Param.Route
open Replay Warm Set LogisticUniformRelay
lemma reaches {B c:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c):
    ∃m:ℕ,arrived B c m:=by
  classical
  by_contra! reject
  have each (m:ℕ):scope B c m:=by
    induction m with
    | zero=>exact span_initial large lg cp
    | succ m ih=>exact (next large lg cp m ih).resolve_left (reject m)
  let m:ℕ:=⌈c⌉₊
  let j:=epoch (count B) m
  obtain ⟨_,x,z,o,_,_,h⟩:=each m
  have g:Good B c x j m:=(h x (left_mem_Icc.mpr o)).1.2
  have q:=guarded_block large lg cp g 0 (by decide)
  simp only [Nat.add_zero] at q
  have cc:0≤(F B c x).K+(F B c x).b/(F B c x).a:=by
    dsimp only [Frame.K];rw [q.pitch]
    linarith only [q.theta.1,div_nonneg (show 0≤(F B c x).b by linarith only [q.angle2.1]) (show 0≤(F B c x).a by linarith only [q.angle1.1])]
  have pos:0<c:=by linarith only [cp,large]
  have b:0<B:=by linarith only [large]
  have low:(P B c x j).E≤0:=nonpos_of_mul_nonpos_right (by linarith only [g.below,lg]) b
  have hh:1≤(P B c x j).h:=by
    apply le_trans _ g.height
    apply (le_div_iff₀ pos).mpr;simpa only [one_mul] using Nat.le_ceil c
  have ww:=g.center.2
  dsimp only [W] at ww
  linarith only [ww,hh,mul_nonpos_of_nonneg_of_nonpos cc low]
end LogisticUniformCollision.Param.Route

import LongTails.Proofs.SeparableLogisticRelay.CollisionRaw
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmHistory
import LongTails.Proofs.SeparableLogisticRelay.RelayBlockBand
import LongTails.Proofs.SeparableLogisticRelay.RelayPhysicalControl
namespace LogisticUniformCollision.Param.Route
open Replay Warm Set
lemma functions {B c:ℝ} (large:10^50≤B) (cp:10^25*B≤c):
    ContinuousFrame (F B c) ∧ ∀j,ContinuousState (fun e=>P B c e j):=by
  obtain ⟨_,upper,n,_,_,_,_,_,_⟩:=counts large
  have cv:10^24*V (rounds B)≤c:=by linarith only [upper,cp,large]
  have C:ContinuousFrame (F B c):=cf n cv
  have origin:ContinuousState (fun e=>State.start (F B c e)):=by rcases C with ⟨d,t,k,s⟩;constructor <;> dsimp only [State.start] <;> fun_prop
  have first:ContinuousState (fun e=>run B (F B c e) (rounds B+1)):=iter _ C B _ origin _
  exact ⟨C,fun j=>iter _ C B _ first _⟩
lemma following (B c e:ℝ) (j k:ℕ):
    P B c e (j+k)=orbit B (F B c e) (P B c e j) (3*k):=by dsimp only [P];rw [Nat.mul_add,orbit_add]
lemma guarded_block {B c:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c) {j m:ℕ} {e:ℝ}
    (g:Good B c e j m) (i:ℕ) (le:i≤10):
    Corridor B (F B c e) (P B c e (j+i)):=by
  let f:=F B c e
  obtain ⟨_,hi,n,_,_,_,_,_,_⟩:=counts large
  have cv:10^24*V (rounds B)≤c:=by linarith only [hi,cp,large]
  have C:=seed_corridor large lg cp (clamp e)
  have s:=setup large cp (clamp e)
  have b:=coefficients large cp (clamp e)
  have p:0≤(P B c e j).h:=(div_nonneg (Nat.cast_nonneg _) (by linarith only [large,cp]:0≤c)).trans g.height
  rw [following]
  exact block_corridor C b.1 (frame_budget n cv (clamp e)).2.2 s.1.scale.2 p (by linarith only [g.lower]) g.below g.center _ (by omega)
end LogisticUniformCollision.Param.Route

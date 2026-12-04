import LongTails.Proofs.SeparableLogisticRelay.RelayMarkedHistory
import LongTails.Proofs.SeparableLogisticRelay.RelayFreeCenter
namespace LogisticUniformCollision.Param.Route
open Replay Warm Set LogisticUniformRelay
noncomputable def F (B c e:ℝ):=frame (V (rounds B)) c (clip e)
noncomputable def P (B c e:ℝ) (j:ℕ):=orbit B (F B c e) (run B (F B c e) (rounds B+1)) (3*j)
noncomputable def X (B c e:ℝ) (j:ℕ):=(P B c e j).X (F B c e) B
def past (B c:ℝ) (j:ℕ) (adr:ℕ→Bool) (e:ℝ):Prop:=
  e∈Icc (-μ) μ ∧ (∀t≤rounds B,danger B (F B c e) t≤1/1000) ∧
  ∀i<j,Corridor B (F B c e) (P B c e i) ∧ |X B c e i|≤8 ∧
    Warm.r B (F B c e) (P B c e i) 0 1∈Icc (if adr i then 55/100 else 14/100:ℝ) (if adr i then 86/100 else 37/100)
structure Good (B c e:ℝ) (j m:ℕ):Prop where
  height:(m:ℝ)/c≤(P B c e j).h
  below:B*(P B c e j).E≤ -(65/100)*Real.log B
  lower:-(25/1000:ℝ)≤(P B c e j).E
  center:W (P B c e j) (F B c e)∈Icc (1871/10000:ℝ) (1879/10000)
noncomputable def count (B:ℝ):=⌊B/100000⌋₊
def epoch (T m:ℕ):=T+10*m
def scope (B c:ℝ) (m:ℕ):Prop:=
  let T:=count B;let j:=epoch T m
  ∃adr:ℕ→Bool,spanLength (fun e=>(X B c e j+8)/16)
    (fun e=>past B c j adr e ∧ Good B c e j m) (2*μ/(2:ℝ)^(T+m))
lemma span_initial {B c:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c):scope B c 0:=by
  let T:=count B;have b:0<B:=by linarith only [large]
  have bt:(T:ℝ)≤B/100000:=Nat.floor_le (by positivity)
  obtain ⟨adr,a,q,aq,len,ends,h⟩:=marked_prepare large lg cp T bt
  change ∃adr:ℕ→Bool,spanLength (fun e=>(X B c e (epoch T 0)+8)/16) _ _
  simp only [epoch,Nat.mul_zero,Nat.add_zero]
  refine ⟨adr,a,q,aq,len,ends,?_⟩
  intro e he
  obtain ⟨⟨ep,olds,word⟩,raw⟩:=h e he
  refine ⟨⟨⟨ep,olds,?_⟩,?_⟩,raw⟩
  · intro i lt
    have cap:((3*i:ℕ):ℝ)≤B/1000:=by
      push_cast
      have ii:(i:ℝ)≤T:=by exact_mod_cast lt.le
      linarith only [ii,bt,large]
    exact ⟨free_corridor large lg cp (clamp e) _ cap,word i lt⟩
  · have cap:((3*T:ℕ):ℝ)≤B/1000:=by push_cast;linarith only [bt,large]
    obtain ⟨w,u,l,positive⟩:=free_center large lg cp (clamp e) _ cap
    change W (P B c e (count B)) (F B c e)∈Icc _ _ at w
    change (P B c e (count B)).E≤ -1/100 at u
    change -(21/1000:ℝ)≤(P B c e (count B)).E at l
    change 0≤(P B c e (count B)).h at positive
    have g:=Real.log_le_sub_one_of_pos (div_pos b (by norm_num:(0:ℝ)<1000))
    rw [Real.log_div b.ne' (by norm_num)] at g
    have log:Real.log B≤B/500:=by linarith only [g,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<1000),large]
    exact ⟨by simpa using positive,by nlinarith only [mul_le_mul_of_nonneg_left u b.le,log,b],by linarith only [l],⟨by linarith only [w.1],by linarith only [w.2]⟩⟩
end LogisticUniformCollision.Param.Route

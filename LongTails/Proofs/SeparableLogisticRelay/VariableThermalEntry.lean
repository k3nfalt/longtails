import LongTails.Proofs.SeparableLogisticRelay.VariableThermalTime
import LongTails.Proofs.SeparableLogisticRelay.AdjustableWeak
import LongTails.Proofs.SeparableLogisticRelay.WideThermalDeparture
namespace LogisticUniformCollision.Balanced.Wide.Variable
open Replay Param Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting

lemma prepare {B δ:ℝ} (big:10^50≤B) (lg:100≤log B)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (core:∀x,O x→Profile B δ (f x)) (hot:∀x,O x→1000≤B*(f x).δ) (ht:∀x,O x→100*log B≤B*(w x).h)
    (energy:∀x,O x→8*(B*(f x).δ)≤U (f x) (w x) B ∧ 1600*U (f x) (w x) B≤B)
    (input:span (fun x=>(u (f x) (w x) B+1)/2) O):
    let v:=fun x=>realStep B (f x) (w x)
    span (fun x=>(u (f x) (v x) B/width B (y (f x) (v x) B)+1)/2) (fun x=>O x ∧
      B*(f x).δ≤U (f x) (v x) B ∧ y (f x) (v x) B∈Icc 0 (log B) ∧ (v x).h∈Icc (w x).h ((w x).h+(f x).s/100) ∧
      ∃a,1/(1+B)≤weights B (f x) (w x) a):=by
  intro v
  have bp:0<B:=by linarith only [big]
  let X:=fun x=>u (f x) (w x) B;let Y:=fun x=>u (f x) (v x) B
  have cv:ContinuousState v:=Param.advance f CF B w CW
  have cc:Continuous Y:=continuous_const.mul cv.l
  let O':=fun x=>O x ∧ |X x|≤1
  have begin':span (fun x=>(Y x/16+1)/2) O':=by
    apply transfer input (((cc.div_const _).add continuous_const).div_const _)
    · intro x o r
      change (X x+1)/2∈Icc (0:ℝ) 1 at r
      exact ⟨o,abs_le.mpr ⟨by linarith only [r.1],by linarith only [r.2]⟩⟩
    · right;intro x o
      let G:=core x o;obtain ⟨l,h⟩:=energy x o
      have base:1≤U (f x) (w x) B:=by linarith only [l,hot x o]
      have lower:1600≤B*U (f x) (w x) B:=by nlinarith only [mul_le_mul_of_nonneg_left base bp.le,big]
      have crossing (site:|X x|≤1):=
        depart G.co G.angle (by linarith only [big]) lower h
          (Adjustable.quiet G.co (by linarith only [big]) site (by linarith only [h,base]) (by linarith only [ht x o,lg]))
      constructor <;> intro e
      · have z:X x= -1:=by change (X x+1)/2=0 at e;linarith only [e]
        have hit:16≤Y x:=(crossing (by rw [z];norm_num)).2 z
        change 1≤(Y x/16+1)/2;linarith only [hit]
      · have z:X x=1:=by change (X x+1)/2=1 at e;linarith only [e]
        have hit:Y x≤ -16:=(crossing (by rw [z];norm_num)).1 z
        change (Y x/16+1)/2≤0;linarith only [hit]
  have stock (x:ℝ) (o:O' x):B*(f x).δ≤U (f x) (v x) B ∧ y (f x) (v x) B∈Icc 0 (log B) ∧ (v x).h∈Icc (w x).h ((w x).h+(f x).s/100) ∧
      ∃a,1/(1+B)≤weights B (f x) (w x) a:=by
    let G:=core x o.1;obtain ⟨l,h⟩:=energy x o.1
    have base:1≤U (f x) (w x) B:=by linarith only [l,hot x o.1]
    have hp:=hot x o.1
    obtain ⟨gain,cold⟩:=AdjustableWeak.hot_step G.co big (by linarith only [ht x o.1,lg]) o.2 base (by linarith only [h,base])
      (by linarith only [hp]) l G.pitch
    have R:=Reset.probabilities B (f x) (w x) 2
    have upper:U (f x) (v x) B≤B:=by linarith only [gain.2,l,h,base]
    have lower:1≤U (f x) (v x) B:=by linarith only [gain.1,l,hp]
    have rc:weights B (f x) (w x) 2≤1/100:=by
      have bd:100≤B:=by linarith only [big]
      nlinarith only [cold,mul_le_mul_of_nonneg_right bd R.1]
    refine ⟨by linarith only [gain.1,l,hp],⟨one_le_exp_iff.mp lower,?_⟩,?_,active_pair (by linarith only [G.co.aa.1]) B (by linarith only [h,base])⟩
    · have z:=log_le_log (exp_pos _) upper;change log (exp _)≤_ at z;rwa [log_exp] at z
    · change (w x).h+(f x).s*weights B (f x) (w x) 2∈Icc _ _
      constructor <;> nlinarith only [mul_nonneg G.axis R.1,mul_le_mul_of_nonneg_left rc G.axis]
  obtain ⟨a,b,ab,edges,all⟩:=begin'
  have same (x:ℝ) (h:x∈Icc a b):width B (y (f x) (v x) B)=16:=by
    have e:=(stock x (all x h).1).2.1.2
    dsimp only [width,excess];rw [max_eq_left (by linarith only [e])];ring
  refine ⟨a,b,ab,?_,?_⟩
  · dsimp only;rw [same a ⟨le_rfl,ab⟩,same b ⟨ab,le_rfl⟩];exact edges
  · intro x sx;dsimp only;rw [same x sx];exact ⟨⟨(all x sx).1.1,stock x (all x sx).1⟩,(all x sx).2⟩

end LogisticUniformCollision.Balanced.Wide.Variable

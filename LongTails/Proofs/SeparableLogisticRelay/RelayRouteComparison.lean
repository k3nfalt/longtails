import LongTails.Proofs.SeparableLogisticRelay.RelayRouteSetup
import LongTails.Proofs.SeparableLogisticRelay.RelayWindowControl
import LongTails.Proofs.SeparableLogisticRelay.RelayPhysicalControl
namespace LogisticUniformCollision.Param.Route
open Replay Warm Set LogisticUniformRelay
lemma close_route {B c e v:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c) (m:ℕ) (adr:ℕ→Bool) :
    let T:=count B;let J:=epoch T m;let f:=F B c e;let g:=F B c v;let p:=P B c e J;let q:=P B c v J
    past B c J adr e→past B c J adr v→Good B c e J m→Good B c v J m→|X B c e J|≤8→|X B c v J|≤8→
    |e-v|≤2*μ/(2:ℝ)^(T+m) →
    |p.E-q.E|≤f.δ/100000 ∧ |W p f-W q g|≤f.δ/4:=by
  intro T J f g p q pe pv ge gv ur vr width
  have et:clip e=e:=clipped pe.1
  have vt:clip v=v:=clipped pv.1
  have eq:|clip e-clip v|=|e-v|:=by rw [et,vt]
  obtain ⟨_,high,n,_,_,_,_,_,_⟩:=counts large
  have cv:10^24*V (rounds B)≤c:=by linarith only [high,cp,large]
  have b:0<B:=by linarith only [large]
  have co: B/200000≤(T:ℝ):=by
    have tr:=Nat.lt_floor_add_one (B/100000)
    change B/100000<(T:ℝ)+1 at tr;linarith only [tr,large]
  have ww:|clip e-clip v|≤2/(2:ℝ)^(T+m):=by
    rw [eq];apply width.trans;gcongr;norm_num [μ]
  have safe (a:ℝ) (t:a=clip e ∨ a=clip v):∀j≤rounds B,danger B (frame (V (rounds B)) c a) j≤1/1000:=by
    rcases t with rfl|rfl
    · exact pe.2.1
    · exact pv.2.1
  have hm:=window_control large lg cp (clamp e) (clamp v) T m co ww adr safe
    (fun i hi=>⟨(pe.2.2 i hi).1,(pv.2.2 i hi).1⟩)
    (fun i hi=>by
      by_cases h:i=J
      · subst i;exact ⟨ur,vr⟩
      · have hi':i<J:=Nat.lt_of_le_of_ne hi h
        exact ⟨(pe.2.2 i hi').2.1,(pv.2.2 i hi').2.1⟩)
    (fun i hi=>⟨(pe.2.2 i hi).2.2,(pv.2.2 i hi).2.2⟩)
  change |p.E-q.E|+|p.h-q.h|≤f.δ/100000 at hm
  have corr (x:ℝ) (good:Good B c x J m):Corridor B (F B c x) (P B c x J):=by
    simpa only [Nat.add_zero] using guarded_block large lg cp good 0 (by decide)
  exact ⟨by linarith only [hm,abs_nonneg (p.h-q.h)],centers n cv (clamp e) (clamp v) p q (corr e ge) (corr v gv) vr hm⟩
end LogisticUniformCollision.Param.Route

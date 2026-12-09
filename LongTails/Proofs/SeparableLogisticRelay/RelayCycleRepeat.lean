import LongTails.Proofs.SeparableLogisticRelay.RelayCycleEnd
import LongTails.Proofs.SeparableLogisticRelay.RelayCycleOrigin
namespace LogisticUniformCollision.Param.Route
open Replay Warm _root_.LogisticUniformCollision.Balanced Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting
lemma cycles {B c:ℝ} (b:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c) (j:ℕ) (jp:80≤j)
    (scale:10^6*(2:ℝ)^j≤B) (M:ℕ) (cap:(M:ℝ)≤c/10000):
    ∃e:ℝ,∀z≤M*2^j,∃a,1/(1+100*(2:ℝ)^j)≤weights B (F B c e) (orbit B (F B c e) Physical.zero z) a:=by
  obtain ⟨s,O,S,obs⟩:=warm_floor b lg cp j jp scale
  let f:=F B c;let v:=fun x z=>orbit B (f x) Physical.zero z
  let T:ℝ:=2^j;let J:ℕ:=2^j+j+4
  let t:=fun k:ℕ=>s+J*k
  let P:=fun k x=>O x ∧ U (f x) (v x (t k)) B∈Icc (T/100) (32*T) ∧ (v x (t k)).h∈Icc (1/8:ℝ) (22/100+2*(k:ℝ)*(f x).s) ∧
                     ∀ z < t k,∃a,1/(1+100*T)≤weights B (f x) (v x z) a
  obtain ⟨cf,_⟩:=functions b cp
  have zero:ContinuousState (fun _x:ℝ=>Physical.zero):=by exact ⟨continuous_const,continuous_const,continuous_const⟩
  have cpos:0<c:=by linarith only [b,cp]
  have each (k:ℕ) (le:k≤M):span (fun x=>(u (f x) (v x (t k)) B+1)/2) (P k):=by
    induction k with
    | zero=>
      obtain ⟨a,q,aq,en,h⟩:=S
      refine ⟨a,q,aq,by simpa [t,v,u,f] using en,?_⟩
      intro x hx;obtain ⟨o,r⟩:=h x hx
      obtain ⟨base,hh,l⟩:=obs x o
      simpa [P,t,v,f,T,u] using And.intro (And.intro o (And.intro base.U (And.intro (And.intro base.h.1 hh) l))) r
    | succ k ih=>
      let w:=fun x=>v x (t k)
      have stay (x:ℝ) (o:P k x):Floor B T (f x) (w x):=by
        have sk:=thin_axis b cp x
        change (f x).s≤200/c at sk
        have kc:(k:ℝ)≤M:=by exact_mod_cast ((Nat.le_succ k).trans le)
        have n0:0≤(k:ℝ):=Nat.cast_nonneg _
        have km:(k:ℝ)*(f x).s≤2/100:=by
          have l:=mul_le_mul_of_nonneg_left sk n0
          have e: (k:ℝ)*(200/c)=200*(k/c):=by ring
          rw [e] at l
          have q:(k:ℝ)/c≤1/10000:=(div_le_iff₀ cpos).mpr (by linarith only [kc,cap])
          linarith only [l,q]
        exact ⟨o.2.1,⟨o.2.2.1.1,by change (v x (t k)).h≤28/100;nlinarith only [o.2.2.1.2,km]⟩⟩
      have old:=ih (by omega)
      have cw:ContinuousState w:=iter f cf B _ zero _
      obtain ⟨a,q,aq,en,h⟩:=finish b j jp scale f w cf cw (P k) old (fun x _=>core b cp x) stay
      have clock:t (k+1)=t k+J:=by dsimp only [t];ring
      have now (x:ℝ):v x (t (k+1))=orbit B (f x) (w x) J:=by dsimp only [v];rw [clock,orbit_add]
      refine ⟨a,q,aq,by simpa only [now] using en,?_⟩
      intro x hx;obtain ⟨⟨o,paid⟩,endraw⟩:=h x hx
      have after:(orbit B (f x) (w x) J).h≤(w x).h+2*(f x).s:=paid.height
      refine ⟨⟨o.1,now x ▸ paid.range,⟨?_,?_⟩,?_⟩,by simpa only [now] using endraw⟩
      · rw [now];exact o.2.2.1.1.trans paid.lower
      · rw [now,Nat.cast_succ];have old:(w x).h≤22/100+2*(k:ℝ)*(f x).s:=o.2.2.1.2
        nlinarith only [after,old]
      · intro z l;by_cases pre:z<t k
        · exact o.2.2.2 z pre
        · have r:z-t k<J:=by rw [clock] at l;omega
          dsimp only [v];rw [show z=t k+(z-t k) by omega,orbit_add];exact paid.live _ r
  obtain ⟨a,q,aq,_,h⟩:=each M le_rfl
  have target (n:ℕ) (le:n≤M*2^j):n<t M:=by
    have Jp:2^j≤J:=by dsimp only [J];omega
    have sPos:0<s:=by
      by_contra! none;have e:s=0:=Nat.eq_zero_of_le_zero none
      obtain ⟨x,z,ord,ends,_⟩:=S
      simp only [e,orbit,Function.iterate_zero_apply,Physical.zero,u,mul_zero,zero_add] at ends
      norm_num at ends
    dsimp only [t];have mul:=Nat.mul_le_mul_left M Jp;rw [Nat.mul_comm M J] at mul;omega
  refine ⟨a,fun z le=>(h a (left_mem_Icc.mpr aq)).1.2.2.2 z (target z le)⟩
end LogisticUniformCollision.Param.Route

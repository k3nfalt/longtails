import LongTails.Proofs.SeparableLogisticRelay.ShortWarmStability
import LongTails.Proofs.SeparableLogisticRelay.ShortWarmWord
import LongTails.Proofs.SeparableLogisticRelay.ShortWarmPath
import LongTails.Proofs.SeparableLogisticRelay.ShortWarmReserve
import LongTails.Proofs.SeparableLogisticRelay.RelaySeedSlow

namespace LogisticUniformCollision.ShortSeed

open Param Replay Warm Real Set LongTails.Proofs.SeparableLogisticPlanarShooting

lemma follow {B c:ℝ} (big:10^8≤B) (lg:220≤log B) (noise:exp (-B/1000)≤1/B)
    (c0:1≤c) (g:Frame) (G:LowGeometry g) (small:g.δ≤1/1000000)
    (prec:10^7*exp (1800*c*g.δ)≤log B)
    (a:SlowPoint) (y:a.Y∈Icc (0:ℝ) (3/16)) (h:0≤a.Y+(g.K+g.b/g.a)*a.E)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (seed:∀x,O x→LowReady B (f x) (w x)) (aligned:∀x,O x→Matching (f x) g (1/B))
    (initial:∀x,O x→|(w x).E-a.E|+|W (w x) (f x)-a.Y|≤errorBound B g.δ 0)
    (enter:span (fun x=>((w x).X (f x) B+8)/16) O) (J:ℕ) (cap:J≤⌈5*c⌉₊)
    (before:∀i<J,B*(slow g a i).E< -(7/10)*log B) :
    let v:=fun x=>orbit B (f x) (w x) (3*J)
    span (fun x=>((v x).X (f x) B+8)/16) (fun x=>O x ∧
      |(v x).E-(slow g a J).E|+|W (v x) (f x)-(slow g a J).Y|≤errorBound B g.δ J ∧
      ∀k<3*J,(orbit B (f x) (w x) k).E≤45*g.δ) :=by
  intro v
  let p:=fun (j:ℕ) (x:ℝ)=>orbit B (f x) (w x) (3*j)
  let u:=slow g a
  let P:=fun (j:ℕ) (x:ℝ)=>O x ∧ |(p j x).E-(u j).E|+|W (p j x) (f x)-(u j).Y|≤errorBound B g.δ j ∧
    ∀k<3*j,(orbit B (f x) (w x) k).E≤45*g.δ
  have bp:0<B:=by linarith only [big]
  have dp:0≤g.δ:=by linarith only [G.scale.1,G.scale.2]
  have smoke:exp (-B/1000)≤1/1000000:=noise.trans ((div_le_iff₀ bp).mpr (by linarith only [big]))
  have step (j:ℕ) (x:ℝ):p (j+1) x=orbit B (f x) (p j x) 3:=by
    dsimp only [p];rw [show 3*(j+1)=3*j+3 by omega,orbit_add]
  have spans (j:ℕ) (stay:j≤J):span (fun x=>((p j x).X (f x) B+8)/16) (P j):=by
    induction j with
    | zero =>
      obtain ⟨l,r,lr,ends,q⟩:=enter
      refine ⟨l,r,lr,by simpa only [p,Nat.mul_zero,orbit,Function.iterate_zero,id_eq] using ends,?_⟩
      intro x hx
      obtain ⟨o,raw⟩:=q x hx
      refine ⟨⟨o,by simpa only [p,u,slow,Nat.mul_zero,orbit,Function.iterate_zero,id_eq] using initial x o,by simp⟩,?_⟩
      simpa only [p,Nat.mul_zero,orbit,Function.iterate_zero,id_eq] using raw
    | succ j ih =>
      let hi:=select (u j).Y
      have early:j<J:=by omega
      have yj:=path G small a y h j
      change (u j).Y∈_ ∧ _ ∧ -(21/1000:ℝ)≤(u j).E at yj
      have box:(u j).Y∈Icc (0:ℝ) (19/100):=⟨yj.1.1,by linarith only [yj.1.2,small]⟩
      have limit:=bound_cap (by linarith only [big]:1≤B) dp c0 prec j (early.le.trans cap)
      have coords (x:ℝ) (q:P j x) :
          |(p j x).E-(u j).E|≤errorBound B g.δ j ∧ |W (p j x) (f x)-(u j).Y|≤errorBound B g.δ j :=
        ⟨by linarith only [q.2.1,abs_nonneg (W (p j x) (f x)-(u j).Y)],by linarith only [q.2.1,abs_nonneg ((p j x).E-(u j).E)]⟩
      have temp (x:ℝ) (q:P j x):B*(p j x).E≤ -(3/5)*log B:=by
        have e:=mul_le_mul_of_nonneg_left (abs_le.mp (coords x q).1).2 bp.le
        have z:=before j early
        change B*(u j).E<_ at z
        nlinarith only [z,e,limit.2.1,lg]
      have ready (x:ℝ) (q:P j x):LowReady B (f x) (p j x):=by
        have t:=seed x q.1;have acc:=coords x q
        have height':=(height (f x) B (w x) (3*j) t.geom.scale.1).1
        exact ⟨t.geom,t.coeff,t.phase,t.delta,t.height.trans height',
          by linarith only [(abs_le.mp acc.1).1,yj.2.2,limit.2.2],
          by linarith only [temp x q,lg],
          by linarith only [(abs_le.mp acc.2).2,yj.1.2,small,limit.2.2]⟩
      have lit (on:hi=true) (x:ℝ) (q:P j x):W (p j x) (f x)∈Icc (187/1000:ℝ) (188/1000):=by
        have base:3/16≤(u j).Y:=of_decide_eq_true on
        have w':=(coords x q).2
        constructor <;> linarith only [(abs_le.mp w').1,(abs_le.mp w').2,base,yj.1.2,small,limit.2.2]
      obtain ⟨l,r,lr,ends,q⟩:=word big lg smoke hi f (p j) CF (iter f CF B w CW _) (P j) ready temp lit (ih early.le)
      refine ⟨l,r,lr,by simpa only [step] using ends,?_⟩
      intro x hx
      obtain ⟨⟨⟨prev,raw⟩,t⟩,out⟩:=q x hx
      let s:=orbit B (f x) (p j x) 3
      have out':|s.X (f x) B|≤8:=abs_le.mpr ⟨by linarith only [out.1],by linarith only [out.2]⟩
      have pre:=ready x prev
      change Warm.r B (f x) (p j x) 0 1∈Icc (if hi then 55/100 else 14/100:ℝ) (if hi then 86/100 else 37/100) at t
      have broad:Warm.r B (f x) (p j x) 0 1∈Icc (1/8:ℝ) (7/8):=by
        by_cases high:hi=true
        · rw [ite_eq_left high,ite_eq_left high] at t;constructor <;> linarith only [t.1,t.2]
        · rw [ite_eq_right high,ite_eq_right high] at t;constructor <;> linarith only [t.1,t.2]
      have mark:=aligned x prev.1
      have fit:=compare_step (E:=(u j).E) big pre.geom G mark box noise
        (precise_near big (by linarith only [lg]) noise pre (temp x prev) raw broad) pre.center raw out' hi t
      rw [mark.pitch] at fit
      have pos:0≤1+300*g.δ:=by linarith only [dp]
      refine ⟨⟨prev.1,?_,?_⟩,by simpa only [step] using out⟩
      · rw [step];apply fit.trans
        apply (add_le_add (mul_le_mul_of_nonneg_left prev.2.1 pos) le_rfl).trans
        exact bound_step bp dp j
      · intro k bound
        by_cases old:k<3*j
        · exact prev.2.2 k old
        let z:=k-3*j
        have add:k=3*j+z:=by dsimp only [z];omega
        have capz:(z:ℝ)≤3:=by exact_mod_cast (by dsimp only [z];omega : z≤3)
        have drift:=energy_drift B (f x) (p j x) pre.geom.pitch pre.delta.1 z
        rw [mark.pitch] at drift
        have low:(p j x).E≤0:=nonpos_of_mul_nonpos_right (by linarith only [pre.depth]) bp
        rw [add,orbit_add]
        change (orbit B (f x) (p j x) z).E≤45*g.δ
        nlinarith only [(abs_le.mp drift).2,low,mul_le_mul_of_nonneg_right capz dp,dp]
  exact spans J le_rfl

end LogisticUniformCollision.ShortSeed

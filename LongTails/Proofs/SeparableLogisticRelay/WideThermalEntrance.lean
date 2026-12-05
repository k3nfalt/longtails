import LongTails.Proofs.SeparableLogisticRelay.ThermalFromZero

namespace LogisticUniformCollision.ShortSeed

open Param Replay Real Set LongTails.Proofs.SeparableLogisticPlanarShooting

structure Prepared (B β c T:ℝ) (f:Frame) (s:ℕ) : Prop where
  core : Balanced.ThermalCore B β f
  axis : f.s≤200/c
  energy : Balanced.U f (orbit B f Physical.zero s) B∈Icc (8*β) T
  height : (orbit B f Physical.zero s).h∈Icc (1/8:ℝ) (23/100)
  live : ∀ t<s, ∃a,1/(1+4*T)≤weights B f (orbit B f Physical.zero t) a

lemma entrance {B c δ T:ℝ} (big:10^80≤B) (dp:0<δ) (cp:1≤c) (tp:0<T)
    (heat:1≤B*δ) (band:1000*(B*δ)≤log T) (size:1000*log B≤T)
    (tu:100*T≤B) (margin:10^8≤c*δ) (prec:10^7*exp (1800*c*δ)≤log B) :
    let J:=periods B;let f:=frame (V J) c δ B
    ∃S:ℕ,0<S ∧ span (fun x=>(Balanced.u (f x) (orbit B (f x) Physical.zero S) B+1)/2)
      (fun x=>|x|≤16 ∧ Prepared B (B*δ) c T (f x) S) :=by
  intro J f
  let β:=B*δ
  let K:=Balanced.ignitionCalls B β
  have bp:0<B:=by linarith only [big]
  have b50:10^50≤B:=by linarith only [big]
  have cpos:0<c:=by linarith only [cp]
  have ts:T≤B:=by linarith only [tu,tp]
  have lg:log T≤log B:=log_le_log tp ts
  have bandB:1000*(B*δ)≤log B:=band.trans lg
  have lp:220≤log B:=by linarith only [heat,bandB]
  have log1:1≤log B:=by linarith only [lp]
  have bδ:B*δ≤log B:=by linarith only [heat,bandB]
  obtain ⟨nb,thin,b,_,_,_⟩:=resources big log1 dp heat bδ
  have th:1000*V J*δ≤1:=by change V J*δ≤1/10^8 at thin;nlinarith only [thin]
  have co (x:ℝ) (o:|x|≤16) := geometry nb dp th b o margin
  have bδsmall:δ≤1/100000:=by nlinarith only [thin,mul_le_mul_of_nonneg_right nb dp.le]
  have δeq (x:ℝ):(f x).δ=δ:=rfl
  have no:=cold_scale (by linarith only [big]:10^8≤B)
  have smoke:exp (-B/1000)≤Reset.ε₀:=no.trans ((div_le_iff₀ bp).mpr (by dsimp only [Reset.ε₀];linarith only [big]))
  have core (x:ℝ) (o:|x|≤16):Balanced.ThermalCore B β (f x):=by
    obtain ⟨G,C,phase,sp,_⟩:=co x o
    change LowGeometry (f x) at G
    exact ⟨C,phase,G.pitch,⟨dp.le,bδsmall⟩,⟨sp.le,by linarith only [G.scale.2,G.scale.1]⟩,⟨heat,le_rfl⟩,smoke⟩
  obtain ⟨s,entry⟩:=arrival big (size.trans ts) dp cp heat bandB margin prec
  let w:=fun x=>orbit B (f x) Physical.zero s
  let v:=fun x=>orbit B (f x) (w x) K
  let O:=fun x:ℝ=>|x|≤16 ∧ B*(w x).E∈Icc (-(8/10)*log B) (-(6/10)*log B) ∧
    (w x).h∈Icc (1/8:ℝ) (22/100) ∧ ∀t<s,(orbit B (f x) Physical.zero t).E≤45*δ
  have F:ContinuousFrame f:=continuous (V J) c δ B
  have cw:ContinuousState w:=iter f F B _ ⟨continuous_const,continuous_const,continuous_const⟩ s
  have cv:ContinuousState v:=iter f F B _ cw K
  obtain ⟨count,upper,ct⟩:=Balanced.ignition_costs heat lp band size tu
  obtain ⟨l,r,lr,ends,h⟩:=Balanced.ignite b50 heat bandB K count upper tu f w F cw O entry
    (fun x o=>(core x o.1).c) (fun x o=>⟨by linarith only [(core x o.1).phase.1],by linarith only [(core x o.1).phase.2]⟩)
    (fun x o=>(core x o.1).k) (fun x o=>(core x o.1).s.1) (fun _ _=>rfl) (fun _ o=>o.2.2.1.1) (fun _ o=>o.2.1)
  let P:=fun x=>O x ∧ Balanced.U (f x) (v x) B∈Icc (8*β) T ∧
    (v x).h≤(w x).h+((K:ℝ)/B)*(f x).s ∧ ∀i<K,1/(1+4*T)≤weights B (f x) (orbit B (f x) (w x) i) 1
  have steady:span (fun x=>(Balanced.u (f x) (v x) B+1)/2) P:=⟨l,r,lr,ends,h⟩
  have kp:0<K:=by
    by_contra! neg;have z:K=0:=by omega
    change 20*log B≤β*(K:ℝ) at count;rw [z,Nat.cast_zero,mul_zero] at count;linarith only [count,lp]
  have eq (x):orbit B (f x) Physical.zero (s+K)=v x:=orbit_add ..
  refine ⟨s+K,by omega,l,r,lr,by simpa only [eq] using ends,?_⟩
  intro x hx
  obtain ⟨q,raw⟩:=h x hx
  change P x at q
  let R:=core x q.1.1
  have monot:(w x).h≤(v x).h:=(Replay.height (f x) B (w x) K R.s.1).1
  have cst:((K:ℝ)/B)*(f x).s≤(f x).s:=mul_le_of_le_one_left R.s.1 ct
  refine ⟨⟨q.1.1,⟨R,axis_bound nb dp th b q.1.1 margin cpos,eq x ▸ q.2.1,?_,?_⟩⟩,by simpa only [eq] using raw⟩
  · rw [eq];exact ⟨q.1.2.2.1.1.trans monot,by linarith only [q.2.2.1,q.1.2.2.1.2,cst,R.s.2,R.δ.2]⟩
  · intro t tlt
    by_cases old:t<s
    · obtain ⟨i,live⟩:=Balanced.prefix_weight bp.le (show 0≤(f x).a by linarith only [R.c.aa.1]) tp
        (by change 1000*β≤log T at band;change 1≤β at heat;linarith only [band,heat]:45*β≤log T)
        (by nlinarith only [mul_le_mul_of_nonneg_left (q.1.2.2.2 t old) bp.le] : B*(orbit B (f x) Physical.zero t).E≤45*β)
      exact ⟨i,(one_div_le_one_div_of_le (by linarith only [tp]:0<1+T) (by linarith only [tp])).trans live⟩
    · rw [show t=s+(t-s) by omega,orbit_add];exact ⟨1,q.2.2.2 (t-s) (by omega)⟩

end LogisticUniformCollision.ShortSeed

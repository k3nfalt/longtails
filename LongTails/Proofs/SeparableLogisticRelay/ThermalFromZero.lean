import LongTails.Proofs.SeparableLogisticRelay.ShortWarmArrival
import LongTails.Proofs.SeparableLogisticRelay.ThermalIgnitionStrip
import LongTails.Proofs.SeparableLogisticRelay.ThermalIgnitionCosts
import LongTails.Proofs.SeparableLogisticRelay.ThermalRepeat

namespace LogisticUniformCollision.ShortSeed

open Param Replay Real Set LongTails.Proofs.SeparableLogisticPlanarShooting

lemma axis_bound {N c δ B x:ℝ} (n:10^8≤N) (dp:0<δ) (thin:1000*N*δ≤1) (b:2048*N≤B)
    (site:|x|≤16) (margin:10^8≤c*δ) (cp:0<c) :
    (frame N c δ B x).s≤200/c:=by
  let f:=frame N c δ B x
  obtain ⟨_,_,th,_,_⟩:=geometry n dp thin b site margin
  change f.θ∈Icc _ _ at th
  have cut:2/δ≤c/2:=(div_le_iff₀ dp).mpr (by nlinarith only [margin])
  have den:0<c-2/δ:=by linarith only [cp,cut]
  have num:(1+f.θ+8)^2≤100:=by
    have hi:=mul_self_le_mul_self (by linarith only [th.1]:0≤1+f.θ+8) (by linarith only [th.2]:1+f.θ+8≤10)
    nlinarith only [hi]
  change (1+f.θ+8)^2/(c-2/δ)≤200/c
  rw [div_le_div_iff₀ den cp];nlinarith only [mul_le_mul_of_nonneg_right num cp.le,cut]

lemma from_zero {B c δ:ℝ} (j M:ℕ) (j0:80≤j) (big:10^80≤B) (dp:0<δ) (cp:1≤c)
    (heat:1≤B*δ) (band:1000*(B*δ)≤log ((2:ℝ)^j)) (size:1000*log B≤(2:ℝ)^j)
    (scaled:10^6*(B*δ)*(2:ℝ)^j≤B) (margin:10^8≤c*δ) (prec:10^7*exp (1800*c*δ)≤log B)
    (budget:(M:ℝ)≤c/10000) :
    let J:=periods B;let f:=frame (V J) c δ B
    ∃x,|x|≤16 ∧ ∀t≤M*2^j,∃i,
      1/(1+100*((B*δ)*(2:ℝ)^j))≤weights B (f x) (orbit B (f x) Physical.zero t) i :=by
  intro J f
  let T:ℝ:=2^j
  let β:=B*δ
  let K:=Balanced.ignitionCalls B β
  have tp:0<T:=by dsimp [T];positivity
  have bp:0<B:=by linarith only [big]
  have b50:10^50≤B:=by linarith only [big]
  have cpos:0<c:=by linarith only [cp]
  have ts:T≤B:=by change 10^6*β*T≤B at scaled;change 1≤β at heat;nlinarith only [scaled,mul_le_mul_of_nonneg_right heat tp.le,tp]
  have tu:100*T≤B:=by change 10^6*β*T≤B at scaled;change 1≤β at heat;nlinarith only [scaled,mul_le_mul_of_nonneg_right heat tp.le,tp]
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
  obtain ⟨x,q,post⟩:=Balanced.thermal_repeat b50 j M j0 heat (by linarith only [heat,band]) scaled f v F cv P steady
    (fun x q=>core x q.1.1) (fun x q=>⟨q.2.1.1,by change Balanced.U (f x) (v x) B≤14*T;linarith only [q.2.1.2,tp]⟩)
    (fun x q=>by
      have R:=core x q.1.1
      have monot:=(Replay.height (f x) B (w x) K R.s.1).1
      change (w x).h≤(v x).h at monot
      have cap:((K:ℝ)/B)*(f x).s≤(f x).s:=mul_le_of_le_one_left R.s.1 ct
      exact ⟨q.1.2.2.1.1.trans monot,by linarith only [q.2.2.1,q.1.2.2.1.2,cap,R.s.2,R.δ.2]⟩)
    (fun x q=>by
      have sc:=axis_bound nb dp th b q.1.1 margin cpos
      change (f x).s≤200/c at sc
      have u:=mul_le_mul budget sc (core x q.1.1).s.1 (by positivity)
      apply u.trans_eq;field_simp [cpos.ne'];ring)
  refine ⟨x,q.1.1,?_⟩
  intro t ht
  have dt:T≤β*T:=by change 1≤β at heat;nlinarith only [mul_le_mul_of_nonneg_right heat tp.le]
  by_cases old:t<s
  · obtain ⟨i,iok⟩:=Balanced.prefix_weight bp.le (show 0≤(f x).a by linarith only [(core x q.1.1).c.aa.1]) tp
      (by change 1000*β≤log T at band;change 1≤β at heat;linarith only [band,heat]:45*β≤log T)
      (by nlinarith only [mul_le_mul_of_nonneg_left (q.1.2.2.2 t old) bp.le] : B*(orbit B (f x) Physical.zero t).E≤45*β)
    exact ⟨i,(one_div_le_one_div_of_le (by linarith only [tp]:0<1+T) (by nlinarith only [dt,tp])).trans iok⟩
  by_cases warm:t<s+K
  · have eq:t=s+(t-s):=by omega
    rw [eq,orbit_add]
    have hit:=q.2.2.2 (t-s) (by omega)
    exact ⟨1,(one_div_le_one_div_of_le (by linarith only [tp]:0<1+4*T) (by nlinarith only [dt,tp])).trans hit⟩
  have kp:0<K:=by
    by_contra! le;have z:K=0:=by omega
    change 20*log B≤β*(K:ℝ) at count;rw [z,Nat.cast_zero,mul_zero] at count;linarith only [count,lp]
  have eq:t=s+K+(t-(s+K)):=by omega
  have limit:t-(s+K)<M*(2^j+j+4):=by have large:M*2^j≤M*(2^j+j+4):=Nat.mul_le_mul_left _ (by omega);omega
  rw [eq,orbit_add,orbit_add]
  exact post _ limit

end LogisticUniformCollision.ShortSeed

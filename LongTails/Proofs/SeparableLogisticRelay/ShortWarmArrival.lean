import LongTails.Proofs.SeparableLogisticRelay.ShortWarmAnchor
import LongTails.Proofs.SeparableLogisticRelay.ShortWarmTrack
import LongTails.Proofs.SeparableLogisticRelay.ShortWarmSwitch
import LongTails.Proofs.SeparableLogisticRelay.ShortSeedHistory

namespace LogisticUniformCollision.ShortSeed

open Param Replay Warm Real Set LongTails.Proofs.SeparableLogisticPlanarShooting

lemma arrival {B c δ:ℝ} (big:10^80≤B) (lg:1000*log B≤B) (dp:0<δ) (c0:1≤c)
    (beta:1≤B*δ) (band:1000*(B*δ)≤log B) (margin:10^8≤c*δ)
    (prec:10^7*exp (1800*c*δ)≤log B) :
    let J:=periods B;let f:=frame (V J) c δ B
    ∃s:ℕ,let v:=fun x=>orbit B (f x) Physical.zero s
      span (fun x=>(Balanced.u (f x) (v x) B+1)/2) (fun x=>|x|≤16 ∧
        B*(v x).E∈Icc (-(8/10)*log B) (-(6/10)*log B) ∧ (v x).h∈Icc (1/8:ℝ) (22/100) ∧
        ∀t<s,(orbit B (f x) Physical.zero t).E≤45*δ) :=by
  intro J f
  let g:=f 0
  let a:=anchor (V J) δ g
  let w:=fun x=>run B (f x) J
  let O:=fun x:ℝ=>|x|≤16
  have bp:0<B:=by linarith only [big]
  have b8:10^8≤B:=by linarith only [big]
  have logp:220≤log B:=by linarith only [band,beta]
  have log1:1≤log B:=by linarith only [logp]
  have β':B*δ≤log B:=by linarith only [band,beta]
  obtain ⟨nb,thin,b,thick,cap,err⟩:=resources big log1 dp beta β'
  have zero:|(0:ℝ)|≤16:=by norm_num
  have gδ:g.δ=δ:=rfl
  have fδ (x:ℝ):(f x).δ=δ:=rfl
  have th:1000*V J*δ≤1:=by change V J*δ≤1/10^8 at thin;nlinarith only [thin]
  obtain ⟨G,_,_,_,sl⟩:=geometry nb dp th b zero margin
  change LowGeometry g at G
  have small:g.δ≤1/1000000:=by rw [gδ];nlinarith only [mul_le_mul_of_nonneg_right nb dp.le,thin]
  obtain ⟨init,hstart,first⟩:=anchor_data (show 0≤V J by change 10^8≤V J at nb;linarith only [nb]) dp gδ G thin log1 thick
  obtain ⟨j,_,jn,old,hot,where'⟩:=crossing G small a init hstart bp log1 first (by linarith only [c0]) sl
  have F:ContinuousFrame f:=continuous (V J) c δ B
  have cw:ContinuousState w:=by
    apply iter f F B (fun x=>State.start (f x)) _ (time J)
    rcases F with ⟨d,t,k,s⟩;constructor <;> dsimp only [State.start] <;> fun_prop
  obtain ⟨ar,enter⟩:=entry J nb dp thin b margin (by linarith only [thick,log1]) cap err
  let v:=fun x=>orbit B (f x) (w x) (3*j)
  let O':=fun x=>O x ∧ |(v x).E-(slow g a j).E|+|W (v x) (f x)-(slow g a j).Y|≤errorBound B g.δ j ∧
    ∀i<3*j,(orbit B (f x) (w x) i).E≤45*g.δ
  have noise:=cold_scale b8
  have st:span (fun x=>((v x).X (f x) B+8)/16) O':=follow b8 logp noise c0 g G small prec a init hstart f w F cw O
    (fun x o=>(ar x o).1) (fun x o=>aligned nb dp th b margin o) (fun x o=>anchor_error J nb dp thin b margin o cap err)
    enter j jn old
  have lim:=bound_cap (by linarith only [big]:1≤B) dp.le c0 prec j jn
  have detail (x:ℝ) (q:O' x):B*(v x).E∈Icc (-(72/100)*log B) (-(68/100)*log B) ∧
      W (v x) (f x)∈Icc (186/1000:ℝ) (189/1000) :=by
    have total:=q.2.1
    change |(v x).E-(slow g a j).E|+|W (v x) (f x)-(slow g a j).Y|≤errorBound B δ j at total
    have e:|(v x).E-(slow g a j).E|≤errorBound B δ j:=by linarith only [total,abs_nonneg (W (v x) (f x)-(slow g a j).Y)]
    have u:|W (v x) (f x)-(slow g a j).Y|≤errorBound B δ j:=by linarith only [total,abs_nonneg ((v x).E-(slow g a j).E)]
    rw [gδ] at hot
    exact ⟨⟨by nlinarith only [hot.1,mul_le_mul_of_nonneg_left (abs_le.mp e).1 bp.le,lim.2.1,logp],
      by nlinarith only [hot.2,mul_le_mul_of_nonneg_left (abs_le.mp e).2 bp.le,lim.2.1,band,logp]⟩,
      ⟨by linarith only [where'.1,(abs_le.mp u).1,lim.2.2],by linarith only [where'.2,(abs_le.mp u).2,lim.2.2]⟩⟩
  have physical (x:ℝ) (o:O' x):LowReady B (f x) (v x) ∧ (v x).h∈Icc (14/100:ℝ) (21/100):=by
    have p:=(ar x o.1).1
    obtain ⟨en,ww⟩:=detail x o
    have low: -(1/1000:ℝ)≤(v x).E:=by apply (mul_le_mul_iff_right₀ bp).mp;linarith only [en.1,lg,logp]
    have neg:(v x).E≤0:=nonpos_of_mul_nonpos_right (by linarith only [en.2,logp]) bp
    let K:=(f x).K+(f x).b/(f x).a
    have eq:(v x).h=W (v x) (f x)+K*(v x).E:=by dsimp only [W,K];ring
    have kp:0≤K:=by dsimp only [K];linarith only [p.geom.tilt.1]
    have ku:K≤10:=by dsimp only [K];linarith only [p.geom.tilt.2]
    have h:(v x).h∈Icc (14/100:ℝ) (21/100):=by
      constructor <;> nlinarith only [eq,ww.1,ww.2,mul_le_mul_of_nonneg_left low kp,ku,mul_nonpos_of_nonneg_of_nonpos kp neg]
    exact ⟨⟨p.geom,p.coeff,p.phase,p.delta,by linarith only [h.1],by linarith only [low],by linarith only [en.2,logp],by linarith only [ww.2]⟩,h⟩
  have smoke:=noise.trans ((div_le_iff₀ bp).mpr (by linarith only [big]:1≤1/1000000*B))
  obtain ⟨l,r,lr,ends,h⟩:=change_chart b8 lg logp smoke f v F (iter f F B w cw _) O'
    (fun x o=>(physical x o).1) (fun _ _=>band) (fun x o=>(detail x o).1) (fun x o=>(physical x o).2) st
  let n:=1+time J
  let s:=n+3*j+3
  have start (x:ℝ):orbit B (f x) Physical.zero n=w x:=by
    dsimp only [n];rw [orbit_add,show orbit B (f x) Physical.zero 1=State.start (f x) by simpa [orbit] using Physical.first B (f x)];rfl
  have stage (x:ℝ):orbit B (f x) Physical.zero (n+3*j)=v x:=by rw [orbit_add,start]
  have last (x:ℝ):orbit B (f x) Physical.zero s=orbit B (f x) (v x) 3:=by dsimp only [s];rw [orbit_add,stage]
  refine ⟨s,l,r,lr,by simpa only [last] using ends,?_⟩
  intro x hx;obtain ⟨⟨o,en,ht,past⟩,raw⟩:=h x hx
  refine ⟨⟨o.1,by simpa only [last] using en,by simpa only [last] using ht,?_⟩,by simpa only [last] using raw⟩
  intro t ts
  by_cases pre:t<n
  · exact early big log1 dp beta β' margin o.1 t pre
  by_cases middle:t<n+3*j
  · have eq:t=n+(t-n):=by omega
    rw [eq,orbit_add,start]
    exact o.2.2 _ (by omega)
  have eq:t=n+3*j+(t-(n+3*j)):=by omega
  rw [eq,orbit_add,stage]
  exact past _ (by dsimp only [s] at ts;omega)

end LogisticUniformCollision.ShortSeed

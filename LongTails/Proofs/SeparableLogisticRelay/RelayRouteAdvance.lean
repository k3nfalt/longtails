import LongTails.Proofs.SeparableLogisticRelay.RelayTwoWords
import LongTails.Proofs.SeparableLogisticRelay.RelayRouteSetup
import LongTails.Proofs.SeparableLogisticRelay.RelayRouteComparison
import LongTails.Proofs.SeparableLogisticRelay.RelayHold
namespace LogisticUniformCollision.Param.Route
open Replay Warm Set LogisticUniformRelay
def arrived (B c:ℝ) (m:ℕ):Prop:=
  let j:=epoch (count B) m
  ∃ref:ℝ,∃adr:ℕ→Bool,LongTails.Proofs.SeparableLogisticPlanarShooting.span (fun v=>(X B c v j+8)/16)
    (fun v=>past B c j adr v ∧ Good B c v j m ∧ -(67/100)*Real.log B≤B*(P B c v j).E ∧ B*|(P B c v j).E-(P B c ref j).E|≤1/1000 ∧ |v-ref|≤1/B)
lemma next {B c:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c) (m:ℕ) (cur:scope B c m):
    arrived B c m ∨ scope B c (m+1):=by
  let T:=count B;let j:=epoch T m;let f:=F B c;let w:=fun x=>P B c x j
  obtain ⟨adr,a,b,ab,len,ends,all⟩:=cur
  let ok:=fun e=>past B c j adr e ∧ Good B c e j m
  change ∀x∈Icc a b,ok x ∧ (X B c x j+8)/16∈Icc _ _ at all
  have raw (e:ℝ) (hit:e∈Icc a b):|X B c e j|≤8:=by
    rw [abs_le];exact ⟨by linarith only [(all e hit).2.1],by linarith only [(all e hit).2.2]⟩
  have H (e:ℝ) (he:e∈Icc a b) (v:ℝ) (hv:v∈Icc a b): |(w e).E-(w v).E|≤(f e).δ/100000 ∧ |W (w e) (f e)-W (w v) (f v)|≤(f e).δ/4:=by
    apply close_route large lg cp m adr (all e he).1.1 (all v hv).1.1 (all e he).1.2 (all v hv).1.2 (raw e he) (raw v hv)
    change b-a≤2*μ/(2:ℝ)^(T+m) at len
    rw [abs_le];constructor <;> linarith only [len,he.1,he.2,hv.1,hv.2]
  by_cases done:∃z∈Icc a b,-(66/100)*Real.log B≤B*(w z).E
  · left;obtain ⟨z,hz,en⟩:=done
    refine ⟨z,adr,a,b,ab,ends,?_⟩
    intro e he
    have q:=(H e he z hz).1
    have pitch:= (coefficients large cp (clamp e)).1
    change B*(f e).δ≤_ at pitch
    have pos:0<B:=by linarith only [large]
    have width:|e-z|≤1/B:=by
      have tr:=Nat.lt_floor_add_one (B/100000)
      change B/100000<(T:ℝ)+1 at tr
      have pow:(T:ℝ)+1≤(2:ℝ)^(T+m):=by
        have aux (i:ℕ):(i:ℝ)+1≤(2:ℝ)^i:=by
          induction i with
          | zero=>norm_num
          | succ i ih=>rw [Nat.cast_succ,pow_succ];linarith only [ih,Nat.cast_nonneg (α:=ℝ) i]
        have y:=aux (T+m)
        push_cast at y
        linarith only [y,Nat.cast_nonneg (α:=ℝ) m]
      have ab':0≤b-a:=sub_nonneg.mpr ab
      change b-a≤2*μ/(2:ℝ)^(T+m) at len
      have amp: B/100000≤(2:ℝ)^(T+m):=by linarith only [tr,pow]
      have p1:=(le_div_iff₀ (show 0<(2:ℝ)^(T+m) by positivity)).mp len
      have p2:=mul_le_mul_of_nonneg_left amp ab'
      apply (le_div_iff₀ pos).mpr
      apply (mul_le_mul_of_nonneg_right (show |e-z|≤b-a by rw [abs_le];constructor <;> linarith only [he.1,he.2,hz.1,hz.2]) pos.le).trans
      norm_num [μ] at p1
      nlinarith only [p1,p2]
    refine ⟨⟨(all e he).1.1,(all e he).1.2,?_,?_,width⟩,(all e he).2⟩
    · change -(67/100)*Real.log B≤B*(w e).E
      nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp q).1 (by linarith only [large]:0≤B),en,pitch,lg]
    · nlinarith only [mul_le_mul_of_nonneg_left q pos.le,pitch]
  right
  push Not at done
  obtain ⟨_,high,n,_,_,_,_,_,_⟩:=counts large
  have cv:10^24*V (rounds B)≤c:=by linarith only [high,cp,large]
  have bp:0<B:=by linarith only [large]
  have cpos:0<c:=by linarith only [large,cp]
  let up:=decide ((1875/10000:ℝ)≤W (w a) (f a))
  have co (i:ℕ) (le:i<10) (v:ℝ) (hr:v∈Icc a b):Corridor B (f v) (orbit B (f v) (w v) (3*i)):=by
    rw [←following];exact guarded_block large lg cp (all v hr).1.2 i le.le
  obtain ⟨CF,CP⟩:=functions large cp
  obtain ⟨spin,l,r',lr,sz,ee,A⟩:=twowords f w CF (CP j) ok up a b ab len ends all co
  let new:=fun i=>if i<j then adr i else activation up spin (i-j)
  have jn:epoch T (m+1)=j+10:=by dsimp only [j,epoch];omega
  have last (x:ℝ):P B c x (epoch T (m+1))=orbit B (f x) (w x) 30:=by rw [jn,following]
  have eq:(fun x=>(X B c x (epoch T (m+1))+8)/16)=(fun x=>((orbit B (f x) (w x) 30).X (f x) B+8)/16):=by funext x;dsimp only [X];rw [last]
  change ∃adr', spanLength (fun e=>(X B c e (epoch T (m+1))+8)/16) _ _
  rw [eq]
  refine ⟨new,l,r',lr,?_,ee,?_⟩
  · change r'-l≤(2*μ/(2:ℝ)^(T+m))/2 at sz
    convert sz using 1;rw [show T+(m+1)=(T+m)+1 by omega,pow_succ,div_mul_eq_div_div]
  intro x hx
  obtain ⟨⟨prev,orig,word⟩,within⟩:=A x hx
  let f':=f x;let w':=w x;let p:=fun (i:ℕ)=>orbit B f' w' (3*i)
  have lband (i:ℕ) (hi:i<10):Corridor B f' (p i):=co i hi x orig
  have lraw (i:ℕ) (hi:i≤10):|(p i).X f' B|≤8:=by
    rcases lt_or_eq_of_le hi with hi|rfl
    · exact (word i hi).1
    · rw [abs_le];constructor <;> linarith only [within.1,within.2]
  have par:=frame_budget n cv (clamp x)
  have d:0<f'.δ:=(main n cv (clamp x)).1
  obtain ⟨W0,hp,down,rise⟩:=cost w' up spin lband lraw (fun i hi=>(word i hi).2) d par.1
  have rr:W (p 10) f'∈Icc (1871/10000:ℝ) (1879/10000):=by
    apply regulate prev.2.center (H x orig a (left_mem_Icc.mpr ab)).2 par.2.2 d.le W0
    · intro yes;exact down (decide_eq_true yes)
    · intro no;exact rise (decide_eq_false (not_le.mpr no))
  have full:Good B c x (epoch T (m+1)) (m+1):=by
    have h:(m:ℝ)/c+1/c≤(p 10).h:=by
      change w'.h+f'.s≤(p 10).h at hp
      have hh:(m:ℝ)/c≤w'.h:=prev.2.height
      exact (add_le_add hh (show 1/c≤f'.s from par.2.1)).trans hp
    have lower:-(25/1000:ℝ)≤(p 10).E:=by
      by_contra! neg
      have cc:8≤f'.K+f'.b/f'.a:=by
        have z:=lband 0 (by decide);have b:0<f'.a:=by linarith only [z.angle1.1]
        dsimp only [Frame.K];rw [z.pitch];linarith only [z.theta.1,div_nonneg (show 0≤f'.b by linarith only [z.angle2.1]) b.le]
      dsimp only [W] at rr
      nlinarith only [mul_le_mul_of_nonpos_right cc (show (p 10).E≤0 by linarith only [neg]),neg,rr.2,h,div_nonneg (Nat.cast_nonneg m (α:=ℝ)) cpos.le,one_div_pos.mpr cpos]
    have dE:=energy_drift B f' w' (by exact (lband 0 (by decide)).pitch) d.le 30
    have pitch: B*f'.δ≤1/1000:=(coefficients large cp (clamp x)).1
    have en:B*(p 10).E≤ -(65/100)*Real.log B:=by
      change |(p 10).E-w'.E|≤(30:ℝ)*(4*f'.δ) at dE
      nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp dE).2 bp.le,done x orig,pitch,lg]
    constructor <;> rw [last]
    · rw [Nat.cast_succ,add_div];exact h
    · exact en
    · exact lower
    · exact rr
  refine ⟨⟨⟨prev.1.1,prev.1.2.1,?_⟩,full⟩,within⟩
  intro i hi
  by_cases old:i<j
  · simpa only [new,ite_eq_left old] using prev.1.2.2 i old
  · let k:=i-j
    have i0:j+k=i:=by dsimp only [k];omega
    have kn:k<10:=by rw [jn] at hi;omega
    obtain ⟨r,wt⟩:=word k kn
    have next:P B c x i=p k:=by rw [←i0,following]
    have sym:new i=activation up spin k:=by dsimp only [new,k];rw [ite_eq_right old]
    dsimp only [X];rw [next,sym]
    exact ⟨lband k kn,r,wt⟩
end LogisticUniformCollision.Param.Route

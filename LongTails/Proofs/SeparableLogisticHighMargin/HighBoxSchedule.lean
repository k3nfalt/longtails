import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxSplice
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxPrefix
namespace LogisticUniformCollision.HighBox
open Real Set Replay Adjustable HighWarm Param LongTails.Proofs.SeparableLogisticMixedRows
structure Schedule (B c ν:ℝ) (J m j:ℕ) (d₀:ℝ):Prop where
  M:1000≤total J
  length:100*total J≤(j:ℝ)
  positive:0<d₀
  small:d₀≤1/10^7
  room:1000≤c*d₀
  centre:pulse c (129/100) (total J) d₀=0
  adjust:(m:ℝ)+1+(1-129/100)*total J-(129/100)/6= -(94/100)
  horizon:10000≤B
  weight:1000*log B≤B*(d₀/2)
  time:((11*J+6:ℕ):ℝ)≤B^2 ∧ (m:ℝ)≤B^2
  frozen:exp (-(B*(d₀/2000)))≤ν
  thin:ν≤d₀/200000
  careful:((26*j:ℕ):ℝ)*ν≤1/10000
  above:1000*d₀≤(j:ℝ)/c
  below:2000*(total J+1+100*(j:ℝ))≤c
noncomputable def widthAt (d₀ M x:ℝ):=d₀*(1+((x/2-1/4)/M))
set_option genInjectivity false in
structure Config (B c ν Δ K T:ℝ) (J m j:ℕ) (d₀:ℝ) where
  f:Frame
  tap:ℝ
  data:f=axes c (slopeAt (total J) j K) (widthAt d₀ (total J) Δ)
  dose:tap=preTap f T
  env:Env B ν f
  angle:f.δ∈Icc (99*d₀/100) (101*d₀/100)
  norm:100≤c*f.δ
  source:Supply B ν (total J) f (seed f B tap J m) (26*j)
  reserve:(seed f B tap J m).h+3*((26*j:ℕ):ℝ)*f.s≤1/8
  initial: (T=0→(seed f B tap J m).second f≤ -(f.δ/10)) ∧ (T=1→f.δ/10≤(seed f B tap J m).second f)
  first:(Δ=0→(burnEnd f B J).third f≤ -(f.δ/10)) ∧ (Δ=1→f.δ/10≤(burnEnd f B J).third f)
  history:tap=weights B f (burnEnd f B J) 2→∀z<1+(11*J+6)+2+m,∃i,margin (orbit B f Physical.zero z) f i≤0
lemma configure {B c ν d₀ Δ K T:ℝ} {J m j:ℕ} (C:Schedule B c ν J m j d₀)
    (angle:Δ∈Icc (0:ℝ) 1) (pitch:K∈Icc (0:ℝ) 1) (control:T∈Icc (0:ℝ) 1):
    Nonempty (Config B c ν Δ K T J m j d₀):=by
  let M:=total J;let k:=slopeAt M j K;let w:=Δ/2-1/4;let d:=widthAt d₀ M Δ
  let f:=axes c k d;let t:=preTap f T;let E:=anchorLevel M k
  have mp:0≤M:=by linarith only [C.M]
  have cp:0<c:=pos_of_mul_pos_left (by linarith only [C.room] : 0<c*d₀) C.positive.le
  have bp:0<B:=by linarith only [C.horizon]
  obtain ⟨kr,fee,tilted,eBound,ks⟩:=tilt_scale j (by linarith only [C.M]) C.length pitch
  have wk:w∈Icc (-(1/4):ℝ) (1/4):=⟨by dsimp only [w];linarith only [angle.1],by dsimp only [w];linarith only [angle.2]⟩
  obtain ⟨dBand,near⟩:=narrow (by linarith only [C.M]) C.positive (by linarith only [C.room]) wk kr fee C.centre
  change d∈Icc (99*d₀/100) (101*d₀/100) at dBand
  change |pulse c k M d-w*d₀|≤d₀/25 at near
  have dp:0<d:=by linarith only [dBand.1,C.positive]
  have du:d≤1/10^6:=by linarith only [dBand.2,C.small]
  have cd:100≤c*d:=by nlinarith only [mul_le_mul_of_nonneg_left dBand.1 cp.le,C.room]
  obtain ⟨co,sl,su,sd,KK,G⟩:=body kr dp (by linarith only [du]) cd
  have s0:0≤f.s:=(by positivity : 0≤1/c).trans sl
  have gh:exp (-(B*(d/1000)))≤ν:=(exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left dBand.1 bp.le,mul_nonneg bp.le C.positive.le])).trans C.frozen
  have env:Env B ν f:=⟨co,kr,rfl,⟨dp,du⟩,⟨s0,sd⟩,bp,gh,by change ν≤d/100000;linarith only [C.thin,dBand.1,C.positive]⟩
  have fk : f.k=k:=rfl
  have fd : f.δ=d:=rfl
  have fb : f.k∈Icc (0:ℝ) 4:=by rw [fk];exact ⟨by linarith only [kr.1],by linarith only [kr.2]⟩
  have val:t-1/6∈Icc d (3*d/2):=by
    change d≤1/6+d*(1+T/2)-1/6 ∧ 1/6+d*(1+T/2)-1/6≤3*d/2;constructor <;> nlinarith only [mul_le_mul_of_nonneg_left control.1 dp.le,mul_le_mul_of_nonneg_left control.2 dp.le,dp]
  have heat:1000*log B≤B*d:=by nlinarith only [C.weight,mul_le_mul_of_nonneg_left dBand.1 bp.le,mul_nonneg bp.le C.positive.le]
  have lo:1≤log B:=(le_log_iff_exp_le bp).mpr (by linarith only [exp_one_lt_three,C.horizon])
  have hot:1000≤B*d:=by linarith only [heat,lo]
  have err:1/(1000*B)≤d/1000000:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [hot])
  have id:pulse c k M d=M*drift f-f.b/8:=by dsimp only [f,pulse,axes,drift,Frame.K,Frame.b];ring
  have good:|M*drift f-f.b/8|≤d:=by
    rw [←id,abs_le];constructor <;> nlinarith only [(abs_le.mp near).1,(abs_le.mp near).2,mul_le_mul_of_nonneg_right wk.1 C.positive.le,mul_le_mul_of_nonneg_right wk.2 C.positive.le,dBand.1,C.positive]
  have eq: (m:ℝ)+1+(1-f.k)*M-f.k/6=E:=match_pitch C.adjust k
  have prep:=landed (by linarith only [C.horizon] :100≤B) (by linarith only [C.horizon]) (show B≤B^3 by nlinarith only [one_le_pow₀ (by linarith only [C.horizon]:1≤B) (n:=2),mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [C.horizon]:1≤B) (n:=2)) bp.le])
    C.time.1 C.time.2 (show f.θ=3/4 by rfl) kr dp du s0 heat hot val eBound eq good G
  let a:=seed f B t J m
  change |(burnEnd f B J).third f-(M*drift f-f.b/8)|≤1/(1000*B) ∧ |tilt f a-d*E|≤d/1000 ∧ |a.h-f.s*(M+t)|≤15/(1000*B) ∧ _ at prep
  have tp:t∈Icc (1/8:ℝ) (1/4):=⟨by linarith only [val.1,dp],by linarith only [val.2,du]⟩
  have tz:|t-1/6|≤3*d/2:=by rw [abs_of_nonneg (dp.le.trans val.1)];exact val.2
  have cap:0≤(j:ℝ):=by positivity
  have height:0≤a.h:=by
    let p:=burnEnd f B J
    have start_h:0≤p.h:=by
      have ab:0≤(State.start f).h:=by change 0≤f.s/2;linarith only [s0]
      exact ab.trans (AdjustableReset.motion B f (State.start f) (11*J+6) fb dp.le s0).2.2.1
    have h1:0≤(tapped B t f p).h:=by change 0≤p.h+f.s*t;nlinarith only [start_h,mul_nonneg s0 (by linarith only [tp.1] :0≤t)]
    have h2:0≤(realStep B f (tapped B t f p)).h:=by
      change 0≤(tapped B t f p).h+f.s*(weights B f (tapped B t f p) 2)
      exact add_nonneg h1 (mul_nonneg s0 (Reset.probabilities B f _ 2).1)
    exact h2.trans (AdjustableReset.motion B f _ m fb dp.le s0).2.2.1
  have count:fires (26*j)=25*j:=by unfold fires;omega
  have subrent:(M+t+3*((26*j:ℕ):ℝ))*f.s≤1/10:=by
    have sc:M+t+3*((26*j:ℕ):ℝ)≤c/2000:=by push_cast;nlinarith only [C.below,tp.2,cap]
    have z:=mul_le_mul sc su s0 (by positivity : 0≤c/2000)
    have id:c/2000*(50/c)=1/40:=by field_simp;ring
    rw [id] at z;linarith only [z]
  have supply:Supply B ν M f a (26*j):=by
    refine ⟨?_,height,?_,?_,mp,C.careful⟩
    · change |tilt f a-d*level M k 0|≤d/1000;simpa [level,centre,fires,anchorLevel,E] using prep.2.1
    · nlinarith only [(abs_le.mp prep.2.2.1).2,subrent,err,du,show 15/(1000*B)=15*(1/(1000*B)) by ring]
    · rw [count,Nat.cast_mul];norm_num only [Nat.cast_ofNat];rw [fk]; change (M+1/6+25*(j:ℝ))*|k-129/100|≤8/100 at tilted; linarith only [tilted]
  refine ⟨⟨f,t,rfl,rfl,env,dBand,cd,supply,?_,?_,?_,?_⟩⟩
  · change a.h+3*((26*j:ℕ):ℝ)*f.s≤1/8
    nlinarith only [(abs_le.mp prep.2.2.1).2,subrent,err,du,show 15/(1000*B)=15*(1/(1000*B)) by ring]
  · constructor
    · intro face;apply prep.2.2.2.1;change 1/6+d*(1+T/2)-1/6=d;rw [face];ring
    · intro face;apply prep.2.2.2.2;change 1/6+d*(1+T/2)-1/6=3*d/2;rw [face];ring
  · rw [fd];rw [←id] at prep
    constructor <;> intro face <;> dsimp only [w] at near <;> rw [face] at near
    all_goals nlinarith only [(abs_le.mp prep.1).1,(abs_le.mp prep.1).2,(abs_le.mp near).1,(abs_le.mp near).2,err,dBand.1,dBand.2,C.positive]
  · intro eq'
    apply seed_prior (by linarith only [C.horizon] :100≤B) (by linarith only [C.horizon]) _ C.time.1 C.time.2 rfl kr dp (by linarith only [fd,du]) s0 heat hot tp tz (by linarith only [eBound.2]) eq good eq' G
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [C.horizon]:1≤B) (n:=2)) bp.le]
end LogisticUniformCollision.HighBox

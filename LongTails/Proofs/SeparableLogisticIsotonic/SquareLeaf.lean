import LongTails.Proofs.SeparableLogisticIsotonic.StageRelay
import LongTails.Proofs.SeparableLogisticIsotonic.StageCalendar

namespace LogisticRenewal.Octave
open Motif Weighted Seal PilotFrontier
noncomputable section

def normal (a:ℝ):ℝ:=Real.sqrt (1-a)
lemma normalRadius {a:ℝ} (an:0≤a) (hi:a≤(1:ℝ)/2):
    1/2≤normal a ∧ normal a≤1 ∧ 1/2≤(normal a)^2 ∧ a+(normal a)^2≤1:=by
  have eq:(normal a)^2=1-a:=Real.sq_sqrt (by linarith)
  have low:0≤normal a:=Real.sqrt_nonneg _
  constructor
  · by_contra! no
    nlinarith only [eq,hi,mul_nonneg low (sub_nonneg.mpr no.le)]
  constructor
  · exact le_of_sq_le_sq (by linarith only [eq,an]) zero_le_one
  · constructor <;> linarith only [eq,hi]

def band {c c':PilotStage.Settings} {P D:ℝ} (pp:0<P) (dp:0<D)
    (amount:c.D=D) (fund:c'.reserve=(D/2)*17/16) (full:c'.root=price P 1)
    (scale:c.α=shift P D) (scale':c'.α=shift (price P 1) (D/2))
    (cap:c.cutoff=cut P) (lo:c'.α≤(1:ℝ)/2)
    (size:2*c.U≤c'.U) (rates:c.R≤c'.R) (base:c.sizes.base≤c'.sizes.base/2/20)
    (steps:c'.sizes.steps+1≤c.sizes.steps) (ratio:2*(c.cutoff+2)≤c.sizes.ratio)
    (jump1:20*(c.cutoff+2)*c'.sizes.ratio≤c.sizes.jump)
    (jump2:40*c.R*c'.sizes.ratio≤c.sizes.jump) (jump:c'.sizes.jump≤c.sizes.jump):
    Band c c' (normal c.α) (normal c'.α):=by
  have inc:c.α≤c'.α:=by
    rw [scale,scale'];dsimp only [price,shift];norm_num;field_simp [pp.ne'];nlinarith only [mul_pos pp dp]
  have old:0<1-c.α:=by linarith only [inc,lo]
  have neo:0<1-c'.α:=by linarith only [lo]
  let ρ:=(1-c'.α)/(1-c.α)
  have rp:0<ρ:=div_pos neo old
  have ru:ρ≤1:=(div_le_one old).mpr (by linarith only [inc])
  have rb:1-c'.α≤ρ:=le_div_self neo.le old (by linarith only [c.alpha_pos])
  have rh:1/2≤ρ:=by linarith only [lo,rb]
  have exactD:(normal c'.α)^2=ρ*(normal c.α)^2:=by
    rw [normal,normal,Real.sq_sqrt neo.le,Real.sq_sqrt old.le,div_mul_cancel₀ _ old.ne']
  refine ⟨ρ,rp,ru,exactD,?_,?_,size,rates,base,steps,ratio,jump1,jump2,jump⟩
  · intro q dq small
    rw [amount] at dq ⊢;rw [fund]
    obtain bound|bad:=localRoom pp dp dq (cap ▸ small) (scale' ▸ rb) rh
    · rw [mul_comm ρ]
      apply (div_le_iff₀ rp).mp
      linarith only [bound]
    · linarith only [bad,c.tariffLarge,amount]
  · rw [cap,full]
    dsimp [cut,price];linarith only [pp]

end
end LogisticRenewal.Octave

namespace LogisticRenewal.Octave.Design
open Motif Weighted Seal PilotFrontier
noncomputable section
variable (b:Design)

lemma radius (i:ℕ) (hi:i≤b.N) : (b.stage i hi).α≤(1:ℝ)/2:=by
  change shift (b.Pj i) (b.Dj i)≤1/2
  have h: b.Dj i≤cut (b.Pj i):=(stages b.big b.upper hi).2.2
  dsimp only [shift,cut] at h ⊢
  rw [div_le_iff₀ (mul_pos (by norm_num) (b.price_pos i))]
  linarith only [h,b.price_pos i]

def bottom : Ground (b.stage b.N le_rfl):=by
  let r:=2*b.s^19
  obtain ⟨r2,cover,cost⟩:=terminalRadix b.big b.lower b.upper
  have small:r≤b.P:=by
    have sn:1≤b.s:=by linarith only [b.big]
    dsimp only [r,P];nlinarith only [pow_le_pow_right₀ sn (by decide:19≤80),pow_nonneg (zero_le_one.trans sn) 80]
  have pn:=b.positive.le
  have q:cut (b.Pj b.N)≤b.P:=(div_le_self (b.price_pos _).le (by norm_num)).trans (b.under _)
  refine ⟨r,r2,cost,(show cut (b.Pj b.N)≤b.Pj b.N from div_le_self (b.price_pos _).le (by norm_num)).trans cover,?_,?_⟩
  · change 2*r+80*(cut (b.Pj b.N)+2+b.R)≤(b.sizes b.N).jump
    dsimp only [sizes,dimensions]
    nlinarith only [small,q,pn,b.rate,sq_nonneg b.P,mul_nonneg pn b.rate]
  · change 2*(cut (b.Pj b.N)+2)≤(b.sizes b.N).ratio
    dsimp only [sizes,dimensions];linarith only [q,pn]

def link {i:ℕ} (hi:i<b.N):
    Band (b.stage i hi.le) (b.stage (i+1) hi)
      (normal (b.stage i hi.le).α) (normal (b.stage (i+1) hi).α):=by
  have next':b.Pj (i+1)=price (b.Pj i) 1:=by
    rw [show price (b.Pj i) 1=b.Pj i/2^24 by norm_num [price]]
    exact (next b.P b.D i).1
  have half:b.Dj (i+1)=b.Dj i/2:=(next b.P b.D i).2
  have q:cut (b.Pj i)≤b.P:=(div_le_self (b.price_pos _).le (by norm_num)).trans (b.under _)
  obtain ⟨small,raise,adj,last⟩:=b.transitions i q
  apply band (c:=b.stage i hi.le) (c':=b.stage (i+1) hi) (b.price_pos i) (b.room_pos i) rfl _ next' rfl _ rfl (b.radius _ hi) _ le_rfl _ (b.nextSizes hi).1.le small raise adj last
  · change b.Dj (i+1)+b.Dj (i+1)/16=(b.Dj i/2)*17/16
    rw [half];ring
  · change shift (b.Pj (i+1)) (b.Dj (i+1))=_
    rw [next',half]
  · change 2*((2:ℝ)^i*b.U)≤(2:ℝ)^(i+1)*b.U
    rw [pow_succ];ring_nf;exact le_rfl
  · have fit:=(b.nextSizes hi).2
    change (b.sizes i).base≤(b.sizes (i+1)).base/2/20
    rw [fit];ring_nf;exact le_rfl

lemma solves : Solves (b.stage 0 (Nat.zero_le _)) (normal (b.stage 0 (Nat.zero_le _)).α):=by
  have aux (j:ℕ):∀i (hi:i≤b.N),i+j=b.N→Solves (b.stage i hi) (normal (b.stage i hi).α):=by
    induction j with
    | zero=>
      intro i hi eq
      have same:i=b.N:=by omega
      subst i
      intro p s n Q pn I
      exact land b.bottom _ pn I
    | succ j ih=>
      intro i hi eq p s n Q pn I
      have less:i<b.N:=by omega
      exact oneStage (b.link less) (normalRadius (b.stage (i+1) less).alpha_pos.le (b.radius _ less))
        (fun jp data=>ih (i+1) less (by omega) jp data) pn I
  intro p s n Q pn I
  exact aux b.N 0 (Nat.zero_le _) (by omega) pn I

end
end LogisticRenewal.Octave.Design

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open LogisticRenewal LogisticRenewal.Octave LogisticRenewal.Thermal CalendarSource CalendarPrice
noncomputable section
attribute [local instance] Piece.ng Piece.ip

lemma rootData {P:ℝ} (pp:1≤P) (wins:2^94*Real.sqrt P<2^60*P^(6/11:ℝ)):
    ∃s:ℝ,512≤s ∧ s^80=P ∧ s^40=Real.sqrt P := by
  have pos:=zero_lt_one.trans_le pp
  let r:=P^(1/22:ℝ)
  let s:=P^(1/80:ℝ)
  have sp:0<s:=Real.rpow_pos_of_pos pos _
  have rp:0<r:=Real.rpow_pos_of_pos pos _
  have root:=Real.sqrt_pos.mpr pos
  have sx:s^80=P:=by dsimp only [s];rw [←Real.rpow_natCast,←Real.rpow_mul pos.le];norm_num
  have rx:r^22=P:=by dsimp only [r];rw [←Real.rpow_natCast,←Real.rpow_mul pos.le];norm_num
  have rs:Real.sqrt P*r=P^(6/11:ℝ):=by
    dsimp only [r];rw [Real.sqrt_eq_rpow,←Real.rpow_add pos];norm_num
  rw [←rs] at wins
  have floor:(2:ℝ)^34<r:=by
    apply lt_of_mul_lt_mul_right (a:=Real.sqrt P) _ root.le
    nlinarith only [wins]
  have low:512≤s:=by
    by_contra! small
    have low:=pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)^34) floor.le 22
    have high:=pow_le_pow_left₀ sp.le small.le 80
    rw [rx] at low;rw [sx] at high
    norm_num at low high
    linarith only [low,high]
  refine ⟨s,low,sx,?_⟩
  rw [←sx,show s^80=(s^40)^2 by ring,Real.sqrt_sq (pow_nonneg sp.le 40)]

lemma squareLeaf {P x A Z:ℝ} (z0:10000000000≤Z) (top:P≤Z^2)
    (x1:1≤x) (xc:x+5≤P) (a1:1≤A) (area:6*((x+1)*A)≤(2:ℝ)^(levels Z))
    (wins:2^94*Real.sqrt P<2^60*P^(6/11:ℝ)) (fund:2^94*Real.sqrt P≤P)
    :
    ∃ B:Piece A x (Z^32) (Z^7), ‖B.trace.axis‖^2 ≤ x+(2^94*Real.sqrt P-26) :=by
  have pp:1≤P:=by linarith only [x1,xc]
  have pos:=zero_lt_one.trans_le pp
  obtain ⟨s,big,sx,sqrt⟩:=rootData pp wins
  have s1:1≤s:=by linarith only [big]
  obtain ⟨N,lower,upper,count⟩:=stageDepth big
  let b:Design:=⟨s,N,6*((x+1)*A),2*(P+16),levels Z,big,lower,upper,area,by linarith only [pos]⟩
  let c:=b.stage 0 (Nat.zero_le _)
  let D:ℝ:=2^82*Real.sqrt P
  let Q:=x+2*D
  have zsq:1≤Real.sqrt P:=(Real.le_sqrt (by norm_num) pos.le).mpr (by simpa using pp)
  have D0:2^40≤D:=by dsimp only [D];nlinarith only [zsq]
  have taxes:2*D+28≤2^94*Real.sqrt P:=by dsimp only [D];nlinarith only [zsq]
  have nominal:c.root=4*P:=by change price (4*s^80) 0=_;simp [price,sx]
  have discount:c.D=D:=by change room (2^82*s^40) 0=_;simp [room,sqrt,D]
  have debit:c.reserve=D+D/16:=by change c.D+c.D/16=_;rw [discount]
  have slope:c.α=D/(32*(4*P)):=by
    change shift c.root c.D=_;rw [nominal,discount];rfl
  have unc:Q≤c.root:=by rw [nominal];dsimp only [Q];linarith only [xc,taxes,fund,pos]
  have apr:c.α≤1/2:=by
    rw [slope,div_le_iff₀ (by positivity)]
    nlinarith only [taxes,fund,D0]
  have paid:x+5≤(Q-c.reserve)*(1-c.α):=by
    have aa:0≤c.α:=c.alpha_pos.le
    have tax:c.α*(4*P)=D/32:=by rw [slope];field_simp [pos.ne']
    have hit:Q*c.α≤D/32:=by rw [←tax,mul_comm c.α];apply mul_le_mul_of_nonneg_right _ aa;exact unc.trans_eq nominal
    rw [debit]
    dsimp only [Q] at *
    nlinarith only [hit,D0,mul_nonneg (show 0≤D by linarith only [D0]) aa]
  have obs:=rampBounds z0 big (sx ▸ top : s^80≤Z^2) upper count
  have sizes:c.sizes=dimensions (4*s^80) (2*(s^80+16)) N (levels Z+N+4) 0:=by
    change dimensions (4*s^80) (2*(P+16)) _ _ _=_
    rw [sx]
    rfl
  obtain ⟨B,fee⟩:=supplyStage c z0 top x1 xc a1 area unc apr paid
    (by dsimp only [Q];linarith only [xc,taxes,fund,top]) (by dsimp only [Q];linarith only [x1,D0])
    (by change 6*(x+1)*A≤2^0*(6*((x+1)*A));simp only [pow_zero,one_mul];rw [mul_assoc])
    (by rfl) (sizes ▸ obs.1) (sizes ▸ obs.2.1) (sizes ▸ obs.2.2.1) (sizes ▸ obs.2.2.2)
    (fun np inp=>b.solves np inp)
  refine ⟨B,?_⟩
  dsimp only [Q] at fee
  linarith only [fee,taxes]

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

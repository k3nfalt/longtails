import LongTails.Proofs.SeparableLogisticIsotonic.TerminalDose
import LongTails.Proofs.SeparableLogisticIsotonic.PoolBudget
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.NominalRecursion

namespace LogisticRenewal.PilotLedger.Drawdown
open Motif MixedPilot
noncomputable section

lemma pressure {S a h q A : ℝ} (sp:0<S) (hp:0<h)
    (hard:q*h≤S+2*a) (old:S≤(q-A^440)*h) (pos:0<A) (qp:0<q) :
    A^440≤2*q*(a/S) := by
  have room : A^440*h≤2*a := by linarith only [hard,old]
  rw [←mul_div_assoc,le_div_iff₀ sp]
  have left := mul_le_mul_of_nonneg_left (old.trans (show (q-A^440)*h≤q*h by
    nlinarith only [mul_nonneg (pow_nonneg pos.le 440) hp.le])) (pow_nonneg pos.le 440)
  nlinarith only [left,mul_le_mul_of_nonneg_left room qp.le]

lemma demandBound {S a h q P : ℝ} (sp:0<S) (ap:0<a) (qp:0<q) (hh:q*h≤S+2*a)
    (actual:31*S/32≤P) :
    let u:=a/S
    let y:=demand S (2*a) h q/P
    q*y^2≤2^20*u ∨ q*y≤2^14*(1+u) := by
  let b:=demand S (2*a) h q
  have zpos:0≤b:=(mul_nonneg (by norm_num : 0≤(32:ℝ)) (Real.sqrt_nonneg _)).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have high:b≤2*b:=by linarith only [zpos]
  have d:=dose sp (show 0<2*a by positivity) qp hh (b:=b) le_rfl high
  have src:=normalized sp d
  have pp:0<P:=by linarith only [actual,sp]
  have ratio:b/P≤2*(b/S) := by
    rw [←mul_div_assoc,div_le_div_iff₀ pp sp]
    nlinarith only [mul_le_mul_of_nonneg_left actual zpos, mul_nonneg zpos sp.le]
  have v0:0≤b/P:=div_nonneg zpos pp.le
  change q*(b/P)^2≤_ ∨ q*(b/P)≤_
  rcases src with left|right
  · left
    have le:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0 ratio 2) qp.le
    rw [mul_div_assoc] at left
    linarith only [le,left,div_nonneg ap.le sp.le]
  · right
    rw [mul_div_assoc] at right
    linarith only [mul_le_mul_of_nonneg_left ratio qp.le,right,div_nonneg ap.le sp.le]

lemma localCharge {A q u y r : ℝ} (big : 2^20≤A) (up:0<u) (yn:0≤y)
    (large:A^880≤q) (low:A^440≤2*q*u) (long:A^330*u≤1)
    (bounds:q*y^2≤2^20*u ∨ q*y≤2^14*(1+u)) (growth:1+q*u^2/3≤r) :
    A^605*y≤2^20*Real.log r := by
  have a1:1≤A:=by linarith only [big]
  have ap:=zero_lt_one.trans_le a1
  have qp:0<q:=(pow_pos ap 880).trans_le large
  have pwr {i j:ℕ} (ij:i≤j): A^i≤A^j := pow_le_pow_right₀ a1 ij
  have one:u≤1:=by nlinarith only [long,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=330) a1) up.le]
  have cap:A^605*y≤2^15 := by
    rcases bounds with h|h
    · apply le_of_sq_le_sq _ (by norm_num)
      have m:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right large (sq_nonneg y)) (pow_nonneg ap.le 330)
      nlinarith only [m,mul_le_mul_of_nonneg_right h (pow_nonneg ap.le 330),long]
    · nlinarith only [mul_le_mul_of_nonneg_right ((pwr (by decide : 605≤880)).trans large) yn,h,one]
  have ratio:A^605*y≤2^15*(q*u^2):=by
    rcases bounds with h|h
    · apply le_of_sq_le_sq _ (by positivity)
      have t:=pow_le_pow_left₀ (pow_nonneg ap.le 440) low 3
      have w:=mul_le_mul_of_nonneg_right (pwr (by decide:1210≤1320)) (sq_nonneg y)
      have pay:=mul_le_mul_of_nonneg_right h (show 0≤q^2*u^3 by positivity)
      have gain:=mul_le_mul_of_nonneg_right t (sq_nonneg y)
      nlinarith only [w,pay,gain,mul_nonneg (sq_nonneg q) (pow_nonneg up.le 4)]
    · have t:=pow_le_pow_left₀ (pow_nonneg ap.le 440) low 2
      have w : A^605≤q^2*u^2:=by
        have raised:=mul_le_mul_of_nonneg_right big (pow_nonneg ap.le 605)
        nlinarith only [raised,pwr (by decide:606≤880),t]
      apply le_of_mul_le_mul_left (a:=q) _ qp
      nlinarith only [w,mul_le_mul_of_nonneg_left h (pow_nonneg ap.le 605),
        mul_le_mul_of_nonneg_left one (pow_nonneg ap.le 605)]
  have g0:1≤r:=by linarith only [growth,mul_nonneg qp.le (sq_nonneg u)]
  have lg:=Real.log_nonneg g0
  by_cases full:3≤q*u^2
  · have ln:=Real.log_le_log (by norm_num : 0<(2:ℝ)) (by linarith only [full,growth] : 2≤r)
    linarith only [cap,ln,Real.log_two_gt_d9]
  · let g:=q*u^2/3
    have gn:0≤g:=by dsimp [g];positivity
    have g1:g≤1:=by dsimp [g];linarith only [full]
    have gp:0<1+g:=by linarith only [gn]
    have ln:=Real.log_le_sub_one_of_pos (inv_pos.mpr gp)
    rw [Real.log_inv] at ln
    have mul:=mul_le_mul_of_nonneg_right ln gp.le
    rw [sub_mul,inv_mul_cancel₀ gp.ne',one_mul,neg_mul] at mul
    have le:=Real.log_le_log gp growth
    have nn:0≤Real.log (1+g):=Real.log_nonneg (by linarith only [gn])
    have tmp:=mul_le_mul_of_nonneg_left g1 nn
    have step:g≤2*Real.log r:=by nlinarith only [mul,le,tmp]
    dsimp only [g] at step
    linarith only [ratio,step,lg]

end
end LogisticRenewal.PilotLedger.Drawdown

namespace LogisticRenewal.PilotLedger.Drawdown
open Motif MixedPilot
noncomputable section

lemma hardEnergy {S E a h q : ℝ} (sp:0<S) (ep:0<E) (_ap:0<a) (qp:0<q)
    (long:a≤S) (ceil:E≤h*S) (hard:q*h≤S+2*a) :
    1+q*(a/S)^2/3≤(E+a^2)/E := by
  have e:q*E≤3*S^2:=by
    nlinarith only [mul_le_mul_of_nonneg_left ceil qp.le,
      mul_le_mul_of_nonneg_right hard sp.le,mul_le_mul_of_nonneg_right long sp.le]
  field_simp [sp.ne',ep.ne']
  nlinarith only [mul_le_mul_of_nonneg_right e (sq_nonneg a)]

lemma factor {A S E a h q P : ℝ} (big : 2^20≤A) (sp:0<S) (ep:0<E) (ap:0<a)
    (hp:0<h) (rich:A^880≤q) (old:S≤(q-A^440)*h) (hard:q*h≤S+2*a)
    (long:A^330*a≤S) (ceil:E≤h*S) (actual:31*S/32≤P) :
    let f:=demand S (2*a) h q/P
    0≤f ∧ A^605*f≤2^20*(Real.log (E+a^2)-Real.log E) := by
  intro f
  have a1:1≤A:=by linarith only [big]
  have pa:=zero_lt_one.trans_le a1
  have qp:0<q:=(pow_pos pa 880).trans_le rich
  have pp:0<P:=by linarith only [sp,actual]
  have nn:0≤f:=div_nonneg ((mul_nonneg (by norm_num : 0≤(32:ℝ)) (Real.sqrt_nonneg _)).trans
    ((le_max_left _ _).trans (le_max_right _ _))) pp.le
  refine ⟨nn,?_⟩
  rw [←Real.log_div (by positivity : E+a^2≠0) ep.ne']
  apply localCharge big (div_pos ap sp) nn rich (pressure sp hp hard old pa qp)
  · rw [←mul_div_assoc,div_le_one sp];exact long
  · exact demandBound sp ap qp hard actual
  · apply hardEnergy sp ep ap qp _ ceil hard
    exact (le_mul_of_one_le_left ap.le (one_le_pow₀ a1)).trans long

structure Step where
  rawFraction : ℝ
  incoming : ℝ
  outgoing : ℝ

def Step.paid (A:ℝ) (s:Step) :=
  0<s.incoming ∧ s.incoming≤s.outgoing ∧ 0≤s.rawFraction ∧
    A^605*s.rawFraction≤2^20*(Real.log s.outgoing-Real.log s.incoming)

def Traced (A lo : ℝ) : List Step → ℝ → Prop
  | [], hi => lo≤hi
  | v::vs, hi => lo≤v.incoming ∧ v.paid A ∧ Traced A v.outgoing vs hi

lemma envelope {A:ℝ} (_big:2^20≤A) (steps:List Step) {lo hi:ℝ} (lp:0<lo)
    (all:Traced A lo steps hi) :
    A^605*(steps.map Step.rawFraction).sum≤2^20*(Real.log hi-Real.log lo) := by
  induction steps generalizing lo with
  | nil=>
    have g:=Real.log_le_log lp all;simp;linarith only [g]
  | cons x xs ih=>
    obtain ⟨start,pay,tail⟩:=all
    have rise:=Real.log_le_log lp start
    have rest:=ih (pay.1.trans_le pay.2.1) tail
    simp only [List.map_cons,List.sum_cons,mul_add]
    linarith only [rest,rise,pay.2.2.2]

lemma allnon {A lo hi:ℝ} {xs:List Step} (h:Traced A lo xs hi) : ∀x∈xs,0≤x.rawFraction := by
  induction xs generalizing lo with
  | nil=>simp
  | cons x xs ih=>
    obtain ⟨_,p,t⟩:=h
    intro m mem;rcases List.mem_cons.mp mem with rfl|mem
    · exact p.2.2.1
    · exact ih t _ mem

lemma unionFraction (xs:List Step) (nn:∀x∈xs,0≤x.rawFraction)
    (cost:(xs.map Step.rawFraction).sum≤1/8) :
    1-(xs.map Step.rawFraction).sum≤(xs.map (fun v=>1-v.rawFraction)).prod := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have good:=nn x List.mem_cons_self
    have rest:∀w∈xs,0≤w.rawFraction:=fun w hw=>nn w (List.mem_cons_of_mem _ hw)
    have rem:0≤(xs.map Step.rawFraction).sum:=List.sum_nonneg (fun m hm=>by
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hm;exact rest w hw)
    simp only [List.map_cons,List.sum_cons] at cost ⊢
    have out:=ih rest (by linarith only [cost,good])
    simp only [List.prod_cons]
    have enough:=mul_le_mul_of_nonneg_left out (show 0≤1-x.rawFraction by linarith only [cost,rem])
    nlinarith only [enough,mul_nonneg good rem]

lemma surviving {A:ℝ} (big:2^20≤A) (xs:List Step) {lo hi:ℝ} (lp:0<lo)
    (events:Traced A lo xs hi) (cap:Real.log hi-Real.log lo≤A^600*2^40) :
    7/8≤(xs.map (fun v=>1-v.rawFraction)).prod := by
  have total:=envelope big xs lp events
  have pos:0<A:=by linarith only [big]
  have lift:=pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)^20) big 5
  have room:(8:ℝ)*2^20*2^40≤A^5:=by norm_num at lift ⊢;linarith only [lift]
  have spent:(xs.map Step.rawFraction).sum≤1/8:=by
    apply le_of_mul_le_mul_left (a:=A^605) _ (pow_pos pos _)
    have t:=mul_le_mul_of_nonneg_right room (pow_nonneg pos.le 600)
    nlinarith only [total,cap,t]
  have nn:=allnon events
  have out:=unionFraction xs nn spent
  linarith only [out,spent]

end
end LogisticRenewal.PilotLedger.Drawdown

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif Drawdown MixedPilot
noncomputable section

def exposure (A S a q:ℝ) : ℝ :=
  if A^330*a≤S then demand S (2*a) ((S+2*a)/q) q/(31*S/32) else 0

lemma expose {A S a h q P:ℝ} (sp:0<S) (_ap:0<a) (hp:0<h) (qp:0<q)
    (long:A^330*a≤S) (hard:q*h≤S+2*a) (cash:31*S/32≤P) :
    demand S (2*a) h q/P ≤ exposure A S a q := by
  rw [exposure,ite_eq_left long]
  have hq:h≤(S+2*a)/q := (le_div_iff₀ qp).mpr (by linarith only [hard])
  have bn:0≤demand S (2*a) h q := (mul_nonneg (by norm_num : 0≤(256:ℝ)) hp.le).trans (le_max_left _ _)
  apply div_le_div₀ (bn.trans (max_le_max_right _ (mul_le_mul_of_nonneg_left hq (by norm_num)))) _ (by positivity) cash
  exact max_le_max_right _ (mul_le_mul_of_nonneg_left hq (by norm_num))

lemma hardPay {A S E a h q:ℝ} (big:2^20≤A) (sp:0<S) (ep:0<E) (ap:0<a) (hp:0<h)
    (rich:A^880≤q) (old:S≤(q-A^440)*h) (hard:q*h≤S+2*a) (ceil:E≤h*S) :
    (Step.mk (exposure A S a q) E (E+a^2)).paid A := by
  refine ⟨ep,le_add_of_nonneg_right (sq_nonneg _),?_⟩
  have pa:0<A:=by linarith only [big]
  have qp:0<q:=(pow_pos pa 880).trans_le rich
  by_cases long:A^330*a≤S
  · simp only [exposure,ite_eq_left long]
    let h':=(S+2*a)/q
    have hpos:0<h':=div_pos (by positivity) qp
    have exactH:q*h'=S+2*a:=by dsimp [h'];field_simp
    have hh:h≤h':= (le_div_iff₀ qp).mpr (by linarith only [hard])
    have non:0≤q-A^440:=by
      by_contra! o;linarith only [old,sp,mul_neg_of_neg_of_pos o hp]
    exact Drawdown.factor big sp ep ap hpos rich (old.trans (mul_le_mul_of_nonneg_left hh non)) exactH.le
      long (ceil.trans (mul_le_mul_of_nonneg_right hh sp.le)) le_rfl
  · simp only [exposure,ite_eq_right long,mul_zero]
    have lg:=Real.log_le_log ep (le_add_of_nonneg_right (sq_nonneg a))
    constructor;exact le_rfl;linarith only [lg]

lemma Trace.widen {A lo hi':ℝ} {xs:List Step} {hi:ℝ} (t:Traced A lo xs hi) (en:hi≤hi') :
    Traced A lo xs hi' := by
  induction xs generalizing lo with
  | nil=>exact t.trans en
  | cons x xs ih=>exact ⟨t.1,t.2.1,ih t.2.2⟩

lemma Trace.push {A lo hi:ℝ} {xs:List Step} {v:Step}
    (t:Traced A lo xs hi) (mem:hi≤v.incoming) (pay:v.paid A) :
    Traced A lo (xs++[v]) v.outgoing := by
  induction xs generalizing lo with
  | nil=>exact ⟨t.trans mem,pay,le_rfl⟩
  | cons x xs ih=>exact ⟨t.1,t.2.1,ih t.2.2⟩

def Layout.rawPath {a e : ℕ→ℝ} {v:Span} (T:Layout a e v) (A:ℝ) (i:ℕ) : List Step :=
  match T with
  | .leaf _=>[]
  | .divide _ _ k l r=>if i<k then l.rawPath A i else r.rawPath A i
  | .risky _ _ t=>t.rawPath A i
  | @Layout.quiet _ _ v x _ t=>t.rawPath A i ++
      [⟨exposure A (roll a x.s (x.stop-x.s)) (a x.stop) v.q,
        roll e x.s (x.stop-x.s),roll e v.s (v.stop-v.s)⟩]

end
end LogisticRenewal.PilotLedger.Snapshot

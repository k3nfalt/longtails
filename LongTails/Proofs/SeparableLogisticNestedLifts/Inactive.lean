import LongTails.Proofs.SeparableLogisticNestedLifts.Chronology
import LongTails.Proofs.SeparableLogisticNestedLifts.Matched
import LongTails.Proofs.SeparableLogisticNestedLifts.Nominal

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
noncomputable section

lemma support (_e:Env) (i:Fin 9) (small:i.val<4):
    (∃b,i=row b) ∨ (∃b,i=(row (n:=5) b).succ.succ):=by
  fin_cases i <;> first | exact Or.inl ⟨true,rfl⟩ | exact Or.inl ⟨false,rfl⟩ | exact Or.inr ⟨true,rfl⟩ | exact Or.inr ⟨false,rfl⟩ | contradiction

lemma pick {n:ℕ} {α:Type*} (b:Bool) (x z:α) (i:Fin (n+2)):
    injection b x z i=if i=row b then x else z:=by
  cases b <;> refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun s=>?_) j) i <;> simp [injection,row,join,Fin.succ_ne_zero]
  intro eq
  have bad:=congrArg Fin.val eq
  change s.val+1+1=1 at bad
  omega

lemma Data.funding {e:Env} (Z:Data e) (x:e.X):∀t<e.horizon,
    (∀i,0≤e.nine x t i) ∧ ∃i,1/e.d^12≤e.nine x t i:=by
  have dp:0<e.d:=by linarith only [Z.size.2.2.2.2.1]
  have one:1≤e.d:=by linarith only [Z.size.2.2.2.2.1]
  have v:0<e.v:=by linarith only [Z.seed.large]
  have vd:e.v≤e.d:=by nlinarith only [Z.small,Z.large,v]
  have le8:1/e.d^12≤1/e.d^8:=one_div_le_one_div_of_le (pow_pos dp 8) (pow_le_pow_right₀ one (by decide))
  have le4:1/e.d^12≤1/e.v^4:=one_div_le_one_div_of_le (pow_pos v 4)
    ((pow_le_pow_left₀ v.le vd 4).trans (pow_le_pow_right₀ one (by decide)))
  have half:1/e.d^12≤(1:ℝ)/2:=one_div_le_one_div_of_le (by norm_num)
    ((show 2≤e.d by linarith only [Z.size.2.2.2.2.1]).trans (by simpa using pow_le_pow_right₀ one (show 1≤12 by decide)))
  have R:=Z.both x
  have cp:0<e.C₂:=by
    have k:=Z.seed.kp;have p:=Z.seed.pp;have j:0<e.J:=Z.seed.jp;have l:0<e.L:=Z.seed.lp
    change 0<(e.K*(2*e.P)*(2*e.J))*(2*e.L);positivity
  have nn:=extended_positive e.F cp R.second.positive (Z.positive x).2 (fun h hc j jc b=>
    (one_div_pos.mpr (pow_pos dp _)).le.trans (R.second.active h hc j jc b).1)
  intro t live
  refine ⟨nn t,?_⟩
  obtain ⟨act,mid,last⟩:=Z.actions x
  rcases Z.decompose live with ⟨s,sc,rfl⟩|(⟨h,hc,j,jc,b,rfl⟩|⟨h,hc,j,jc,b,rfl⟩)
  · have old:s<ExpandedClock.horizon e.burn e.K e.P e.J:=by
      exact (Dates.endDate e.burn e.K e.P e.J Z.seed.pp Z.seed.jp) ▸ sc
    obtain ⟨i,hit⟩:=activeMark (e.W x) e.N e.burn ⟨s,old⟩
    refine ⟨i.succ.succ.succ.succ,?_⟩
    rw [(act s sc).1]
    change 1/e.d^12≤(e.W x).amount ((e.W x).calendarMark e.N e.burn s i)
    rcases hit with h|⟨p,h⟩|h
    · rw [show (e.W x).calendarMark e.N e.burn s i=.half from h];exact half
    · rw [show (e.W x).calendarMark e.N e.burn s i=.gate p from h]
      exact le4.trans ((min_weight Z.seed.scales (e.core x)).trans (Model.all_weights (tuned Z.seed.scales (e.core x)) p).1)
    · rw [show (e.W x).calendarMark e.N e.burn s i=.sat true from h];exact half.trans (by norm_num [Model.amount])
  · refine ⟨(row (n:=5) b).succ.succ,?_⟩
    rw [(mid _ hc _ jc b).1]
    change 1/e.d^12≤ injection b ((e.D x).amount h j b) 0 (row (n:=5) b)
    rw [pick,ite_eq_left rfl]
    exact le8.trans (R.first.active h hc j jc b).1
  · refine ⟨row b,?_⟩
    rw [(last _ hc _ jc b).1,pick,ite_eq_left rfl]
    exact (R.second.active h hc j jc b).1

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair StackClock
noncomputable section

lemma new_angle {n:ℕ} (G:Fin n→Fin n→ℝ) {k β:ℝ} {u:Tilt} (within:2*k-1≤ -β)
    (plus:β≤k*u.plus) (minus:β≤k*u.minus)
    {i a:Fin (n+2)} (row:i.val<2) (ne:a≠i):matrix u k G a i≤ -β:=by
  have r:i=0 ∨ i=1:=by apply Or.imp Fin.ext Fin.ext;change i.val=0 ∨ i.val=1;omega
  rcases r with r|r
  · subst i
    refine Fin.cases (fun ne=>False.elim (ne rfl)) (fun j=>Fin.cases (fun _=>within) (fun _ _=>neg_le_neg plus) j) a ne
  · subst i
    refine Fin.cases (fun _=>within) (fun j=>Fin.cases (fun ne=>False.elim (ne rfl)) (fun _ _=>neg_le_neg minus) j) a ne

lemma lifted_angle {n:ℕ} (G:Fin n→Fin n→ℝ) {b β k:ℝ} {u:Tilt} (fit:b≤1) (floor:β≤b/2)
    (up:0≤u.unit k) (uu:u.unit k≤1) (cost:4*(1-u.unit k)≤b)
    (plus:β≤k*u.plus) (minus:β≤k*u.minus) (i:Fin n) (old:∀a,a≠i→G a i≤ -b)
    (a:Fin (n+2)) (ne:a≠i.succ.succ):matrix u k G a i.succ.succ≤ -β:=by
  refine Fin.cases (fun _=>neg_le_neg plus) (fun j=>Fin.cases (fun _=>neg_le_neg minus) (fun s ne=>?_) j) a ne
  exact (preserve_angle (old s (fun eq=>ne (congrArg (fun t:Fin n=>t.succ.succ) eq))) fit up uu cost).trans (neg_le_neg floor)

lemma Data.angles {e:Env} (Z:Data e) (x:e.X):
    let β:=1/(8*e.d^2)
    ∀i:Fin 9,i.val<4→∀a,a≠i→e.A₉ x a i≤ -β:=by
  intro β
  obtain ⟨H,F⟩:=Z.fees x
  let c:=e.c
  let d:=e.d
  let s:=e.S
  let b:=1/(2*(c*s))
  have cp:1≤c:=by linarith only [H.price]
  have dp:1≤d:=by linarith only [F.price]
  have sp:2≤s:=H.start
  have sl:s+1≤d:=Z.size.2.2.2.1
  have cd:10^12*c≤d:=Z.size.2.2.2.2.2.2
  have inn (u:Tilt) (k S P:ℝ) (A:Hardware u k S P):
      1/(2*(P*S))≤k*u.plus ∧ 1/(2*(P*S))≤k*u.minus:=by
    have kp:=A.rates.1
    have nn:0≤1/(2*S):=by positivity [show 0<S by linarith only [A.start]]
    rw [show 1/(2*(P*S))=(1/P)*(1/(2*S)) by ring]
    exact ⟨mul_le_mul A.fee.1 A.plus.1 nn kp.le,mul_le_mul A.fee.1 A.minus.1 nn kp.le⟩
  have rates:=F.rates
  have pos₁:0<c:=zero_lt_one.trans_le cp
  have pos₂:0<d:=zero_lt_one.trans_le dp
  have poss:0<s:=by linarith only [sp]
  have bsmall:b≤1/2:=one_div_le_one_div_of_le (by norm_num) (by nlinarith only [mul_le_mul cp sp (by norm_num) pos₁.le])
  have coeff:β≤b/2:=by
    change 1/(8*d^2)≤(1/(2*(c*s)))/2
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_le_mul (show c≤d by linarith only [cd,cp]) (show s≤d by linarith only [sl]) poss.le pos₂.le,sq_nonneg d]
  have out:β≤1/(2*(d*(s+1))):=by
    apply one_div_le_one_div_of_le (by positivity)
    change 2*(d*(s+1))≤8*d^2
    nlinarith only [mul_le_mul_of_nonneg_left sl pos₂.le,sq_nonneg d]
  have ⟨ip,im⟩:=inn _ _ _ _ H
  obtain ⟨op,om⟩:=inn _ _ _ _ F
  have dis:=(distortion rates.2.2.1.le rates.2.2.2.1.le rates.1.le (rates.2.1.trans (by norm_num)) rates.2.2.2.2.1).2
  have cheap:e.l x≤2/d:=F.fee.2.trans ((div_le_div_iff₀ (by positivity [pos₂]) pos₂).mpr (by linarith only [pos₂]))
  have dist:4*(1-(e.V x).unit (e.l x))≤b:=by
    have g:=mul_le_mul_of_nonneg_right cheap (sq_nonneg (1/(s+1)))
    have eq:16/d*(1/(s+1))^2≤b:=by
      change 16/d*(1/(s+1))^2≤1/(2*(c*s))
      field_simp
      have p:=(mul_le_mul_of_nonneg_right (show 32*c≤d by linarith only [cd,cp]) poss.le)
      have q:=mul_nonneg pos₂.le (sq_nonneg s)
      nlinarith only [p,q,mul_nonneg pos₂.le poss.le,pos₂]
    change 1-(e.V x).unit (e.l x)≤2*e.l x*(1/(s+1))^2 at dis
    nlinarith only [dis,g,eq,show (2/d)*8=16/d by ring,show (2/d*(1/(s+1))^2)*8=16/d*(1/(s+1))^2 by ring]
  have inner (i:Fin 7) (h:i.val<2) (a:Fin 7) (ne:a≠i):e.A₇ x a i≤ -b:=
    new_angle _ (by linarith only [H.rates.2.1,bsmall]) ip im h ne
  intro i tiny a ne
  by_cases outer:i.val<2
  · exact new_angle _ (by linarith only [F.rates.2.1,coeff,bsmall]) (out.trans op) (out.trans om) outer ne
  · let j:Fin 7:=⟨i.val-2,by have:=i.isLt;omega⟩
    have eq:i=j.succ.succ:=by apply Fin.ext;change i.val=i.val-2+1+1;omega
    rw [eq] at ne ⊢
    exact lifted_angle _ (bsmall.trans (by norm_num)) coeff (by linarith only [rates.2.2.2.2.2.2.2.2.2.1])
      rates.2.2.2.2.2.2.2.2.2.2 dist (out.trans op) (out.trans om) j (inner j (by change i.val-2<2;omega)) a ne

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
open SeparableLogisticBoxInverse (odds)
noncomputable section

def Env.raw (e:Env) (x:e.X):=orbit (e.A₉ x) (e.nine x)
variable {e:Env} {x:e.X}

lemma Matched.endExtra (A:Matched e x) (i:Fin 9) (small:i.val<4):e.raw x e.horizon i=0:=by
  have z:=A.outer.enter (e.A₇ x) e.C₂ le_rfl
  change e.raw x e.horizon=full (e.V x) (e.l x) ((e.G x).stop (e.C₂-e.C₂)) (orbit (e.A₇ x) (e.seven x) (e.F e.C₂)) at z
  rw [z,Nat.sub_self]
  have n:0<e.L:=A.data.seed.lp
  have zz:=A.inner.enter (e.A₅ x) e.C le_rfl
  change orbit (e.A₇ x) (e.seven x) (edge e.f (2*e.L) e.C)=full (e.U x) (e.k x) ((e.D x).stop (e.C-e.C)) _ at zz
  rw [show e.F e.C₂=edge e.f (2*e.L) e.C from boundary _ _ _ (by omega),zz,Nat.sub_self]
  rcases support e i small with ⟨b,rfl⟩|⟨b,rfl⟩
  · cases b <;> rfl
  · cases b <;> change (e.V x).unit (e.l x)*0+(e.V x).correction (e.l x) 0 0=0 <;> simp [Tilt.correction]

lemma Matched.extraOn (A:Matched e x) {s:ℕ} (live:s<e.horizon) (i:Fin 9) (small:i.val<4)
    (paid:0<e.nine x s i):0≤e.raw x s i:=by
  have Z:=A.data
  obtain ⟨a,m,o⟩:=Z.actions x
  have d:1≤e.d:=by linarith only [Z.size.2.2.2.2.1]
  have dp:=zero_lt_one.trans_le d
  have low:1/e.d^20≤1/e.d^12:=one_div_le_one_div_of_le (pow_pos dp 12) (pow_le_pow_right₀ d (by decide))
  have low':1/e.d^20≤1/e.d^8:=one_div_le_one_div_of_le (pow_pos dp 8) (pow_le_pow_right₀ d (by decide))
  have hp:4≤e.d^20:=(show 4≤e.d by linarith only [Z.size.2.2.2.2.1]).trans (by simpa using pow_le_pow_right₀ d (show 1≤20 by decide))
  have positive {w:ℝ} (atSite:e.raw x s i+e.error x s i=odds w/e.B) (lo:1/e.d^20≤w) (hi:w≤1/4):
      0≤e.raw x s i:=by
    have P:=(ThermalResolution.inverse hp Z.hot lo (hi.trans (by norm_num)) (Z.ghost x live.le i)).2 hi
    linarith only [P,atSite]
  rcases Z.decompose live with ⟨t,tc,eq⟩|(⟨h,hc,j,jc,b,eq⟩|⟨h,hc,j,jc,b,eq⟩)
  · by_cases z:t=0
    · have time:s=0:=by
        have f:e.f 0=e.burn+1:=Dates.origin ..
        have p:0<e.f 0:=by omega
        have q:e.F 0=e.f 0:=by simp [Env.F,StackClock.next]
        rw [eq,z];simp [Env.finalDate,Env.middleDate,stamp,ite_eq_left p,q]
      rw [time];exact le_rfl
    · rw [eq,(a t tc).1] at paid
      simp only [ite_eq_right z] at paid
      rcases support e i small with ⟨b,rfl⟩|⟨b,rfl⟩ <;> cases b <;> exact (lt_irrefl 0 paid).elim
  · have mid:=m _ hc _ jc b
    have addr:i=(row (n:=5) b).succ.succ:=by
      rw [eq,mid.1] at paid
      rcases support e i small with ⟨v,rfl⟩|⟨v,rfl⟩
      · cases v <;> exact (lt_irrefl 0 paid).elim
      · change 0< injection b ((e.D x).amount h j b) 0 (row (n:=5) v) at paid
        rw [pick] at paid
        split at paid
        · rename_i yes;rw [yes]
        · exact (lt_irrefl 0 paid).elim
    have hit:=A.innerContact hc jc b
    have bd:=(Z.both x).first.active _ hc _ jc b
    apply positive _ (low'.trans bd.1) bd.2
    rw [eq,addr];exact hit
  · have addr:i=row b:=by
      rw [eq,(o _ hc _ jc b).1,pick] at paid
      split at paid
      · assumption
      · exact (lt_irrefl 0 paid).elim
    have hit:=A.outerContact hc jc b
    have bd:=(Z.both x).second.active _ hc _ jc b
    apply positive _ (low.trans bd.1) bd.2
    rw [eq,addr];exact hit

lemma Matched.extraGuard (A:Matched e x) {t:ℕ} (live:t<e.horizon)
    (i:Fin 9) (small:i.val<4) (off:e.nine x t i=0):
    2/e.d^20≤e.raw x t i:=by
  have dp:0<e.d:=by linarith only [A.data.size.2.2.2.2.1]
  have d:16≤e.d:=by linarith only [A.data.size.2.2.2.2.1]
  have β:0≤1/(8*e.d^2):=by positivity
  have nn:=fun s (sc:s<e.horizon)=>(A.data.funding x s sc).1
  obtain ⟨r,v⟩:=(A.data.funding x t live).2
  have total:=v.trans (Finset.single_le_sum (s:=Finset.univ) (f:=e.nine x t) (fun a _=>nn t live a) (Finset.mem_univ r))
  have cap:2/e.d^20≤1/(8*e.d^2)*(1/e.d^12):=by
    field_simp
    have big:16≤e.d^6:=d.trans (by simpa using pow_le_pow_right₀ (by linarith only [d]:1≤e.d) (show 1≤6 by decide))
    nlinarith only [big]
  apply next_contact_guard (T:=e.horizon) live β (fun _ _=>rfl) nn (A.data.angles x i small)
    (show -(0:ℝ)≤e.raw x e.horizon i by rw [A.endExtra i small];norm_num)
    (fun s sc paid=>by rw [neg_zero];exact A.extraOn sc i small paid) off
  rw [add_zero]
  exact cap.trans (mul_le_mul_of_nonneg_left total β)

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

import LongTails.Proofs.SeparableLogisticIntervals.Calendar
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace Classical
namespace LongTails.Proofs.SeparableLogisticIntervals
noncomputable section
namespace Run
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I]
variable (R:Run E I)

def anchor (t i:ℕ):ℕ:=start R.key R.dates t i

def word (t i:ℕ):Label:=(record R.key R.dates t i).getD ⟨0,0,0⟩

lemma done {t:ℕ}(ht:t∈R.dates):R.anchor t (Fintype.card I)=t:=by
  classical
  apply terminate R.key ht (fun A=>(R.rows A).card) _ (Finset.card_le_univ ..)
  intro i active
  exact R.skip (sub R.key R.dates t i) (inside R.key ht i) active

lemma read {t:ℕ}(i:ℕ)(ne:R.anchor t i≠t):R.word t i=R.key (R.anchor t i) t:=by
  change ((if t=R.anchor t i then none else some _) : Option Label).getD _=_
  rw [ite_eq_right (Ne.symm ne)];rfl

lemma blank {t:ℕ}(i:ℕ)(eq:R.anchor t i=t):R.word t i=⟨0,0,0⟩:=by
  change ((if t=R.anchor t i then none else some _) : Option Label).getD _=_
  rw [ite_eq_left eq.symm];rfl

lemma nextSmall {t:ℕ}(ht:t∈R.dates)(i:ℕ)(active:R.anchor t i<t):
    32*((R.key (R.anchor t i) t).fee:ℝ)*R.dose (R.anchor t (i+1)) t≤R.dose (R.anchor t i) t:=by
  let A:=path R.key R.dates t i
  let s:=R.anchor t i
  let r:=R.anchor t (i+1)
  have tg:=inside R.key ht (i+1)
  have rg:r∈group R.key A t:=least_mem ⟨t,tg⟩
  have rk:=R.group_key active rg
  have rt:r≤t:=starts_le R.key ht (i+1)
  have time: t≤R.T:=(R.member ht).1.le
  have w:=width R.mp (R.dose_min rk.1 (rt.trans time)) (R.dose_min active time)
    (R.price_one rk.1 (rt.trans time)) rk.2
  change 32*((R.key s r).fee:ℝ)*(R.dose s t-R.dose s r)≤R.dose s t at w
  rw [show R.key s r=R.key s t from rk.2] at w
  convert w using 2
  dsimp [dose];ring

lemma prices {t:ℕ}(ht:t∈R.dates){k:ℕ}(active:∀i<k,R.anchor t i<t):
    R.g^2*∑i∈Finset.range k,R.price (R.anchor t i) t≤5:=by
  have time: t≤R.T:=(R.member ht).1.le
  apply totalPrices R.x R.bp R.u R.un.le R.gp R.rad R.sep (R.anchor t) k t
    (fun i _=>starts_le R.key ht i) (fun i _=>(R.member (sub R.key R.dates t i (least_mem ⟨t,inside R.key ht i⟩))).2)
    (fun j jt=>R.heat j (jt.trans_le time)) (fun i ik=>R.mp.trans_le (R.dose_min (active i ik) time))
  intro i next
  have ai:=active i (by omega)
  have w:=R.nextSmall ht i ai
  have nn:0≤R.dose (R.anchor t (i+1)) t:=sub_nonneg.mpr (total_mono R.x R.B (starts_le R.key ht (i+1)))
  have h:=mul_le_mul_of_nonneg_right (roundFee (R.price_one ai time)).1 nn
  change 2*R.price (R.anchor t i) t*R.dose (R.anchor t (i+1)) t≤R.dose (R.anchor t i) t
  change 32*((feeOf (R.price (R.anchor t i) t)):ℝ)*R.dose (R.anchor t (i+1)) t≤_ at w
  nlinarith only [w,h,mul_nonneg (Nat.cast_nonneg (feeOf (R.price (R.anchor t i) t))) nn]
end Run
end
end LongTails.Proofs.SeparableLogisticIntervals

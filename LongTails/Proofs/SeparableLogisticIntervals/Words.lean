import LongTails.Proofs.SeparableLogisticIntervals.Path
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace Classical
namespace LongTails.Proofs.SeparableLogisticIntervals
noncomputable section
namespace Run
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I]
variable (R:Run E I)

lemma fees {t:ℕ}(ht:t∈R.dates):
    ∑i∈Finset.range (Fintype.card I),(R.word t i).fee≤⌈10/R.g^2⌉₊:=by
  let n:=Fintype.card I
  have existsStop:∃i,R.anchor t i=t:=⟨n,R.done ht⟩
  let k:=Nat.find existsStop
  have kn:k≤n:=Nat.find_min' existsStop (R.done ht)
  have early(i:ℕ)(ik:i<k):R.anchor t i<t:=lt_of_le_of_ne (starts_le R.key ht i) (Nat.find_min existsStop ik)
  have late(i:ℕ)(ki:k≤ i):R.anchor t i=t:=le_antisymm (starts_le R.key ht i)
    (calc t = R.anchor t k := (Nat.find_spec existsStop).symm
      _ ≤ R.anchor t i := starts_mono R.key ht ki)
  have cap:∑i∈Finset.range k,R.price (R.anchor t i) t≤5/R.g^2:=
    (le_div_iff₀ (sq_pos_of_pos R.gp)).mpr (by simpa [mul_comm] using R.prices ht early)
  have each i (ik:i∈Finset.range k):((R.word t i).fee:ℝ)≤2*R.price (R.anchor t i) t:=by
    have h:=early i (Finset.mem_range.mp ik)
    rw [R.read i h.ne]
    exact (roundFee (R.price_one h (R.member ht).1.le)).2
  have sum:=Finset.sum_le_sum each
  rw [←Finset.mul_sum] at sum
  have bd: (∑i∈Finset.range k,((R.word t i).fee:ℝ))≤10/R.g^2:=by
    have id:10/R.g^2=2*(5/R.g^2):=by ring
    rw [id];exact sum.trans (mul_le_mul_of_nonneg_left cap (by norm_num))
  have bound:(∑i∈Finset.range k,(R.word t i).fee)≤⌈10/R.g^2⌉₊:=by exact_mod_cast bd.trans (Nat.le_ceil _)
  have eq: (∑i∈Finset.range k,(R.word t i).fee)=∑i∈Finset.range n,(R.word t i).fee:=by
    apply Finset.sum_subset (Finset.range_mono kn)
    intro i _ ni
    have ki:k≤ i:=Nat.le_of_not_gt (fun lt=>ni (Finset.mem_range.mpr lt))
    rw [R.blank i (late i ki)]
  change (∑i∈Finset.range n,(R.word t i).fee)≤_
  rw [←eq]
  omega

lemma slots {t:ℕ}(ht:t∈R.dates)(i:ℕ):(R.word t i).slot≤64*(R.word t i).fee:=by
  rcases (starts_le R.key ht i).lt_or_eq with lt|eq
  · rw [R.read i lt.ne]
    exact (slot_band R.mp (R.dose_min lt (R.member ht).1.le) (R.price_one lt (R.member ht).1.le)).2.le
  · rw [R.blank i eq];decide

lemma unprice {t:ℕ}(ht:t∈R.dates)(i:ℕ):recoverFee (R.word t i).slot=(R.word t i).fee:=by
  rcases (starts_le R.key ht i).lt_or_eq with lt|eq
  · rw [R.read i lt.ne]
    exact slot_fee R.mp (R.dose_min lt (R.member ht).1.le) (R.price_one lt (R.member ht).1.le)
  · rw [R.blank i eq];decide

def K:ℕ:=level R.m (total R.x R.B R.T)

lemma levelAt {t:ℕ}(i:ℕ):(R.word t i).level=level R.m (R.dose (R.anchor t i) t):=by
  by_cases eq:R.anchor t i=t
  · rw [R.blank i eq,eq];simp [dose,level]
  · rw [R.read i eq];rfl

lemma levels {t:ℕ}(ht:t∈R.dates):Antitone (fun i=>(R.word t i).level):=by
  intro i j ij
  change (R.word t j).level≤(R.word t i).level
  rw [R.levelAt,R.levelAt];apply level_mono R.mp
  exact sub_le_sub_left (total_mono R.x R.B ((starts_mono R.key ht) ij)) _

lemma top {t:ℕ}(ht:t∈R.dates):(R.word t 0).level≤R.K:=by
  rw [R.levelAt];apply level_mono R.mp
  have time:=total_mono R.x R.B (R.member ht).1.le
  have nn:0≤total R.x R.B (R.anchor t 0):=Finset.sum_nonneg (fun i _=>coeff_nonneg ..)
  dsimp only [dose];linarith only [nn,time]

def prior (t:ℕ):ℕ→ℕ
  | 0=>R.K
  | i+1=>(R.word t i).level

def gap (t i:ℕ):ℕ:=R.prior t i-(R.word t i).level

lemma le_prior {t:ℕ}(ht:t∈R.dates)(i:ℕ):(R.word t i).level≤R.prior t i:=by
  cases i with
  | zero=>exact R.top ht
  | succ i=>exact R.levels ht (Nat.le_succ i)

lemma gaps {t:ℕ}(ht:t∈R.dates)(k:ℕ):
    (∑i∈Finset.range k,R.gap t i)+R.prior t k=R.K:=by
  induction k with
  | zero=>simp [prior]
  | succ k ih=>
    rw [Finset.sum_range_succ,Nat.add_assoc]
    change _+(R.prior t k-(R.word t k).level+(R.word t k).level)=_
    rw [Nat.sub_add_cancel (R.le_prior ht k)];exact ih
end Run
end
end LongTails.Proofs.SeparableLogisticIntervals

import LongTails.Proofs.SeparableLogisticVirtualFace.Capacity
import LongTails.Proofs.SeparableLogisticIntervals.Execution

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiniteFace LongTails.Proofs.SeparableLogisticTrajectory
open scoped Classical
open LongTails.Proofs.SeparableLogisticIntervals
namespace LongTails.Proofs.SeparableLogisticVirtualFace
noncomputable section
variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
variable (R:Run E I) (F:ℝ)
def tag (s t:ℕ):Label:=label R.m (R.dose s t) F
def atDate (t i:ℕ):ℕ:=start (tag R F) R.dates t i

lemma contraction {t:ℕ} (ht:t∈R.dates) {i:ℕ} (act:atDate R F t i<t) (fp:1≤F) :
    32*F*R.dose (atDate R F t (i+1)) t ≤ R.dose (atDate R F t i) t := by
  let A:=path (tag R F) R.dates t i
  let s:=atDate R F t i
  let r:=atDate R F t (i+1)
  have rt:r≤t:=starts_le _ ht _
  have mem:r∈group (tag R F) A t := least_mem ⟨t,inside _ ht (i+1)⟩
  have eq: mark (tag R F) A r=mark (tag R F) A t := (Finset.mem_filter.mp mem).2
  have st:s<t:=act
  have rtme:= (R.member ht).1.le
  have ne:r≠s:=by
    intro bad
    change (if r=s then none else some _)=(if t=s then none else some _) at eq
    rw [ite_eq_left bad,ite_eq_right st.ne'] at eq
    contradiction
  have sr:s<r:=lt_of_le_of_ne (starts_mono _ ht (Nat.le_succ i)) ne.symm
  change (if r=s then none else some _)=(if t=s then none else some _) at eq
  rw [ite_eq_right ne,ite_eq_right st.ne'] at eq
  have e:=width R.mp (R.dose_min sr (rt.trans rtme)) (R.dose_min st rtme) fp (Option.some.inj eq)
  have nn:0≤R.dose r t:=sub_nonneg.mpr (total_mono R.x R.B rt)
  have a:=mul_le_mul_of_nonneg_right (roundFee fp).1 nn
  change 32*(feeOf F:ℝ)*(R.dose s t-R.dose s r) ≤ R.dose s t at e
  change 32*F*R.dose r t≤R.dose s t
  have id:R.dose s t-R.dose s r=R.dose r t:=by dsimp [Run.dose];ring
  rw [id] at e;linarith only [e,a]

lemma depth (u:E) {c:ℝ} (cp:0<c) (un:‖u‖^2≤c) (sep:∀i,1≤⟪u,R.x i⟫)
    {d:ℕ} (dr:0<d) (sq:(d:ℝ)^2≤F) (fp:1≤F)
    (b4:4≤F) (np:4≤(Fintype.card I:ℝ))
    (startCap:c*total R.x R.B R.T≤F)
    (w:∀s<R.T,(Fintype.card I:ℝ)/R.B≤∑i,weight R.x R.B s i)
    (impossible:0≤c-d+1 → (c-d+1)*(3*((Fintype.card I:ℝ)-d+17*(c-d)+19)+2)<(Fintype.card I:ℝ)/2-2)
    {t:ℕ} (ht:t∈R.dates):atDate R F t d=t:=by
  by_contra bad
  let z:=fun j:Fin d=>atDate R F t (j.val+1)
  let M:=fun k=>R.dose (atDate R F t k) t
  have act (i:ℕ)(id:i≤d):atDate R F t i<t:=(starts_mono _ ht id).trans_lt (lt_of_le_of_ne (starts_le _ ht _) bad)
  have anti : Antitone M := fun i j ij=>sub_le_sub_left (total_mono R.x R.B (starts_mono _ ht ij)) _
  have tt:t<R.T:=(R.member ht).1
  have Fp:0<F:=zero_lt_one.trans_le fp
  have upper:M 0≤total R.x R.B R.T:=by
    have g:=total_mono R.x R.B tt.le
    have nn:0≤total R.x R.B (atDate R F t 0):=Finset.sum_nonneg fun i _=>coeff_nonneg ..
    change _ - _ ≤ _;linarith only [g,nn]
  have shr(i:ℕ)(id:i≤d):32*F*M (i+1)≤M i:=contraction R F ht (act i id) fp
  have mpos (j:Fin d):0<M (j.val+1):=R.mp.trans_le (R.dose_min (act _ (by omega)) tt.le)
  have small(j:Fin d):2*c*M (j.val+1)≤1:=by
    have cmp:=anti (Nat.le_add_left 1 j.val)
    have h:= (shr 0 (Nat.zero_le _)).trans upper
    have cc:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cmp Fp.le) cp.le
    have mul:=mul_le_mul_of_nonneg_left h cp.le
    apply (mul_le_mul_iff_right₀ Fp).mp
    nlinarith only [cc,mul,startCap,mul_nonneg (mul_nonneg cp.le Fp.le) (mpos j).le]
  have refine (i j:Fin d)(ij:i<j):2*M (j.val+1)≤1/F*M (i.val+1):=by
    have ii:i.val<j.val:=ij
    have ord:=anti (show i.val+1+1≤j.val+1 by omega)
    have zc:=(mul_le_mul_of_nonneg_left ord (show 0≤32*F by positivity)).trans (shr (i.val+1) (by omega))
    rw [one_div,inv_mul_eq_div,le_div_iff₀ Fp]
    nlinarith only [zc,mul_nonneg Fp.le (mpos j).le]
  have zf(j:Fin d):z j∈R.dates:=sub _ _ _ _ (least_mem ⟨t,inside _ ht _⟩)
  have main:=arcRank R.x u R.bp cp un R.rad sep t z (fun j=>starts_le _ ht _) mpos
    (fun j=>(R.member (zf j)).2) (fun k kt=>R.heat k (kt.trans tt)) (fun k kt=>w k (kt.trans tt))
    small (fun i j ne=>by rcases lt_or_gt_of_ne ne with l|l;exact Or.inl (refine i j l);exact Or.inr (refine j i l))
    (one_div_nonneg.mpr Fp.le) ((div_le_div_iff₀ Fp (by norm_num : (0:ℝ)<4)).mpr (by linarith only [b4]))
    (by simpa only [Fintype.card_fin] using (show 0<(d:ℝ) by exact_mod_cast dr))
    (by rw [Fintype.card_fin,one_div,←div_eq_mul_inv,div_le_one Fp];exact sq) np
  simp only [Fintype.card_fin] at main
  exact not_lt_of_ge main.2 (impossible main.1)

end

end LongTails.Proofs.SeparableLogisticVirtualFace

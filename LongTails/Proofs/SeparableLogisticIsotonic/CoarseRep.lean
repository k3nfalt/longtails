import LongTails.Proofs.SeparableLogisticIsotonic.ThermalEnvelope
namespace LogisticRenewal.Motif
noncomputable section
open LogisticRenewal.Isotonic

def energy (S V b : ℝ) := 64^2*max (max V (b*S)) (S^2/4)

lemma selected {S V a b M Q : ℝ} (bp : 0<b) (ba : b≤a) (as' : a≤S) (vn : 0≤V) (cap : V≤a*S)
    (mn : 0≤M) (mass : M≤8*(S-a)) (_qn : 0≤Q) (radius : Q≤M^2) :
    0<64*S-M ∧ (64:ℝ)^2*V≤energy S V b ∧ 64*S/(energy S V b)≤1/(64*b) ∧
      (64*S)^2/(energy S V b)≤4 ∧ energy S V b+Q ≤ (64*S-M)^2 :=by
  let H:=max V (b*S)
  have sp:=bp.trans_le (ba.trans as')
  have an:=bp.le.trans ba
  have hn : 0≤H:=vn.trans (le_max_left ..)
  have top : H≤a*S:=max_le cap (mul_le_mul_of_nonneg_right ba sp.le)
  have ss:=Real.sq_sqrt hn
  have rt:=Real.sqrt_nonneg H
  have room : S-a ≤ 2*(S-Real.sqrt H):=by
    by_contra! no
    have cmp:=mul_self_lt_mul_self (add_nonneg sp.le an) (show S+a<2*Real.sqrt H by linarith)
    nlinarith only [cmp,top,ss,sq_nonneg (S-a)]
  have big : 0<energy S V b:=by
    have h:=(le_max_right H (S^2/4));dsimp only [energy];dsimp only [H] at h; nlinarith only [h,sq_pos_of_pos sp]
  have d : 64^2*V≤energy S V b:=by
    unfold energy; linarith only [(le_max_left V (b*S)).trans (le_max_left _ (S^2/4))]
  have f : 64*S/(energy S V b)≤1/(64*b):=by
    apply (div_le_div_iff₀ big (by positivity)).mpr
    unfold energy; nlinarith only [(le_max_right V (b*S)).trans (le_max_left _ (S^2/4))]
  have m : (64*S)^2/(energy S V b)≤4:=by
    apply (div_le_iff₀ big).mpr;unfold energy; nlinarith only [le_max_right (max V (b*S)) (S^2/4)]
  have mm : M≤8*S:=by linarith only [mass,an]
  refine ⟨by linarith only [sp,mm],d,f,m,?_⟩
  change 64^2*max H (S^2/4)+Q ≤ _
  rcases le_total (S^2/4) H with h|h
  · rw [max_eq_left h]; have sl : 2*M≤64*(S-Real.sqrt H):=by linarith only [mass,room,as',mn]
    have comp:=sq_le_sq' (show -(64*S-M)≤64*Real.sqrt H+M by linarith only [mn,rt,mm,sp]) (show 64*Real.sqrt H+M≤64*S-M by linarith only [sl])
    nlinarith only [comp,ss,radius,mul_nonneg rt mn]
  · rw [max_eq_right h]; nlinarith only [radius,mul_le_mul_of_nonneg_right mm sp.le,sq_nonneg S]

lemma weighted_bound {I : Type*} [Fintype I] (q: I→ℝ) {S V b t : ℝ} (_sn : 0≤t) (sum : (∑i,q i)=S)
    (sq : (∑i,(q i)^2)=V) : 2*t*(64*S)-t^2*energy S V b≤∑i,contact (q i*(64*t)) :=by
  have n:=mul_le_mul_of_nonneg_left ((le_max_left V (b*S)).trans (le_max_left _ (S^2/4))) (sq_nonneg t)
  have eq i : contact (q i*(64*t))=128*t*q i-(64*t)^2*(q i)^2:=by dsimp [contact];ring
  simp_rw [eq];rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,sum,sq]
  unfold energy; linarith only [n]

lemma collapse {I : Type*} [Fintype I] (q : I→ℝ) (b : ℝ) (bp : 0<b) (cap : ∀i,q i≤b)
    (tp : ∀i,0≤q i) {S : ℝ} (sum : (∑i,q i)=S) {C : ℝ}
    (price : (∑i,contact (q i/b))≤C) : S≤C*b:=by
  have pay i : q i/b≤contact (q i/b):=by
    have lo:=div_nonneg (tp i) bp.le
    have hi:=(div_le_one bp).mpr (cap i)
    dsimp [contact];nlinarith only [mul_nonneg lo (sub_nonneg.mpr hi)]
  have bound:=(Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pay i)).trans price
  rw [←Finset.sum_div,sum] at bound;exact (div_le_iff₀ bp).mp bound
end
end LogisticRenewal.Motif

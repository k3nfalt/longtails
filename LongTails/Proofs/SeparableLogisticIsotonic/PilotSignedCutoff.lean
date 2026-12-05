import LongTails.Proofs.SeparableLogisticIsotonic.FundedInterval
import Mathlib.Tactic

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma cutAtHeight {P E Z b k:ℝ} (bp:0<b) (zp:0<Z) (ku:k≤1) (old:E≤Z*P):
    ∃ x:ℝ,0<x ∧ x≤b ∧ E+k*x^2≤Z*(P+x) ∧
       (x=b ∨ (Z≤x ∧ E+k*x^2=Z*(P+x))):=by
  by_cases fit:E+k*b^2≤Z*(P+b)
  · exact ⟨b,bp,le_rfl,fit,Or.inl rfl⟩
  have high:Z<b:=by
    by_contra! low
    apply fit
    nlinarith only [old,mul_le_mul_of_nonneg_right low bp.le,mul_le_mul_of_nonneg_right ku (sq_nonneg b)]
  let f (x:ℝ):ℝ:=E+k*x^2-Z*(P+x)
  have lo:f Z≤0:=by
    dsimp only [f]
    nlinarith only [old,mul_le_mul_of_nonneg_right ku (sq_nonneg Z)]
  have hi:0≤f b:=by dsimp only [f];linarith only [lt_of_not_ge fit]
  have c:Continuous f:=by dsimp [f];fun_prop
  obtain ⟨x,range,eq⟩:=intermediate_value_Icc high.le c.continuousOn (show (0:ℝ)∈Set.Icc (f Z) (f b) from ⟨lo,hi⟩)
  change E+k*x^2-Z*(P+x)=0 at eq
  exact ⟨x,zp.trans_le range.1,range.2,by linarith only [eq],Or.inr ⟨range.1,by linarith only [eq]⟩⟩

lemma signedMarker {a H b V T y:ℝ} (ap:0<a) (hp:0<H) (ha:H≤a) (bn:0≤b)
    (debit:-(a*(a-H))≤T) (credit:T≤a*(a-H)) (small:4*V≤a*H)
    (vn:0≤V) (amount:b≤a) (fund:(2*a-H)*y=T+H*b):
    a/2≤a+y ∧ a+y≤3*a ∧
      ∃d:ℝ,0<d ∧ d≤1 ∧ ((a+y)*d)^2=a^2+2*a*y-V ∧ H/12≤(a+y)*d^2:=by
  have dn:0<2*a-H:=by linarith only [ap,ha]
  have low:a/2≤a+y:=by
    apply le_of_mul_le_mul_left (a:=2*a-H) _ dn
    nlinarith only [fund,debit,mul_nonneg hp.le bn,mul_pos ap hp]
  have upper:a+y≤3*a:=by
    apply le_of_mul_le_mul_left (a:=2*a-H) _ dn
    nlinarith only [fund,credit,mul_le_mul_of_nonneg_left amount hp.le,mul_le_mul_of_nonneg_left ha ap.le,sq_nonneg a]
  have floor:a*H/2≤a^2+2*a*y:=by
    apply le_of_mul_le_mul_left (a:=2*a-H) _ dn
    nlinarith only [mul_le_mul_of_nonneg_left debit ap.le,congrArg (fun z:ℝ=>a*z) fund,
      mul_nonneg (mul_nonneg ap.le hp.le) bn,mul_nonneg ap.le (sq_nonneg H)]
  let m:=a+y
  let F:=a^2+2*a*y-V
  have mp:0<m:=by dsimp [m];linarith only [low,ap]
  have fp:0<F:=by dsimp [F];nlinarith only [floor,small,mul_pos ap hp]
  let d:=Real.sqrt (F/m^2)
  have dp:0<d:=Real.sqrt_pos.mpr (div_pos fp (sq_pos_of_pos mp))
  have ds:d^2=F/m^2:=Real.sq_sqrt (div_nonneg fp.le (sq_nonneg m))
  have eq:(m*d)^2=F:=by rw [mul_pow,ds,mul_comm (m^2),div_mul_cancel₀ _ (sq_pos_of_pos mp).ne']
  refine ⟨low,upper,d,dp,?_,eq,?_⟩
  · apply le_of_sq_le_sq _ zero_le_one
    rw [ds,one_pow,div_le_iff₀ (sq_pos_of_pos mp)];dsimp [F,m];nlinarith only [sq_nonneg y,vn]
  · apply le_of_mul_le_mul_right (a:=m) _ mp
    change H/12*m≤m*d^2*m
    have sum:m^2*d^2=F:=by simpa only [mul_pow] using eq
    dsimp [F,m] at sum ⊢
    nlinarith only [sum,floor,small,mul_le_mul_of_nonneg_left upper hp.le]

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.PilotFrontier
open Weighted
noncomputable section

lemma lastWithRoom (A:Block) {m d Q:ℝ} (mp:0<m) (dp:0<d) (du:d≤1)
    (can:A.tree.fee≤Q) (rises:A.tree.height≤m*d^2) (room:A.tree.mass+m≤Q*A.tree.height):
    ∃ B:Block,B.tree.word=A.tree.word++[(m,d)] ∧ B.tree.mass=A.tree.mass+m ∧
      B.tree.energy=A.tree.energy+(m*d)^2 ∧ B.tree.fee≤Q:=by
  let Z:=lastBlock m d mp dp du
  have zm:Z.tree.mass=m:=by simp [Z,lastBlock,Recipe.mass]
  have ze:Z.tree.energy=(m*d)^2:=by simp [Z,lastBlock,Recipe.energy]
  have zh:Z.tree.height=m*d^2:=by rw [Z.attained,zm,ze];field_simp
  have rank:A.tree.height≤Z.tree.height:=rises.trans_eq zh.symm
  have pay:Z.tree.fee≤m/A.tree.height:=by
    change (Recipe.mark m d .empty).fee≤_
    simp only [Recipe.fee,zero_add,div_pow,one_pow]
    exact (div_le_div_iff₀ (sq_pos_of_pos dp) A.height_pos).mpr (by linarith only [rises])
  have total:(A.tree.mass+m)/A.tree.height≤Q:=(div_le_iff₀ A.height_pos).mpr room
  have cost:=glue_funded A Z rank (x:=0) (by simpa using can)
    (by rw [zero_add,A.width];rw [add_div] at total;linarith only [pay,total])
    (by simpa only [zero_add,zm] using total)
  exact ⟨glue A Z rank,by simp [glue,Z,lastBlock,Recipe.word],by change _+Z.tree.mass=_;rw [zm],
    by change _+Z.tree.energy=_;rw [ze],by simpa using cost⟩

end
end LogisticRenewal.PilotFrontier

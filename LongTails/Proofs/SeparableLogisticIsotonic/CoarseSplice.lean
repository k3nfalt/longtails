import LongTails.Proofs.SeparableLogisticIsotonic.CoarseInterior
import Mathlib.Analysis.InnerProductSpace.ProdL2
namespace LogisticRenewal.Motif
noncomputable section
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def combine (x:E) (y:F) : WithLp 2 (E×F) := WithLp.toLp 2 (x,y)
def outer (z:E) (D:F) (r : ℝ) : WithLp 2 (E×F) := (1/r) • combine z (-D)
def fine (y:F) : WithLp 2 (E×F) := combine (0:E) y

lemma dot (x z:E) (y v:F): ⟪combine x y,combine z v⟫=⟪x,z⟫+⟪y,v⟫:=by simp [combine]

lemma exact_reset (p z:E) (D:F) {r:ℝ} (rp:0<r):
  combine p D + r • outer z D r=combine (p+z) 0:=by
  rw [outer,smul_smul,mul_one_div_cancel rp.ne',one_smul]
  apply WithLp.ofLp_injective 2;simp [combine]

lemma exact_fine (p:E) (q y:F) (r:ℝ):
  combine p q+r • fine y=combine p (q+r • y):=by
  apply WithLp.ofLp_injective 2;simp [fine,combine]

lemma reset_sep (u z:E) (v D:F) {r S M:ℝ} (rp:0<r)
    (prog:⟪u,z⟫=S) (drain:⟪v,D⟫=M) (split:S-M=r) :
    ⟪combine u v,outer z D r⟫=1:=by
  rw [outer,real_inner_smul_right,dot,inner_neg_right,prog,drain,←sub_eq_add_neg,split,one_div_mul_cancel rp.ne']

lemma fine_sep (u:E) (v y:F) (sep:⟪v,y⟫=1) :
    ⟪combine u v,fine y⟫=1:=by rw [fine,dot,inner_zero_right,zero_add,sep]

lemma reset_support (p z:E) (q D:F) {r:ℝ} (rp:0<r) (outerValid:0≤⟪p,z⟫)
    (dom:⟪q,D⟫≤⟪D,D⟫):
    0≤⟪D,D⟫/r+⟪combine p q,outer z D r⟫:=by
  rw [outer,real_inner_smul_right,dot,inner_neg_right,one_div_mul_eq_div,←add_div]
  apply div_nonneg _ rp.le;linarith

lemma reset_touch (p z:E) (D:F) {r:ℝ} (outerZero:⟪p,z⟫=0) :
    ⟪D,D⟫/r+⟪combine p D,outer z D r⟫=0:=by
  rw [outer,real_inner_smul_right,dot,inner_neg_right,outerZero,zero_add];ring

lemma fine_read (p:E) (q y:F) :
    ⟪combine p q,fine y⟫=⟪q,y⟫:=by rw [fine,dot,inner_zero_right,zero_add]

lemma reset_unit (z:E) (D:F) {r V Q:ℝ} (rp:0<r) (ez:⟪z,z⟫=V) (ed:⟪D,D⟫=Q)
    (room:V+Q≤r^2):
    ⟪outer z D r,outer z D r⟫≤1:=by
  rw [outer,real_inner_smul_left,real_inner_smul_right,dot,inner_neg_right,inner_neg_left,neg_neg,ez,ed]
  rw [one_div_mul_eq_div,one_div_mul_eq_div,div_div,div_le_one (mul_pos rp rp)]
  linarith only [room,show r^2=r*r by ring]

lemma cost (u:E) (v:F) {B c:ℝ} (left:⟪u,u⟫≤B) (right:⟪v,v⟫≤c-B):
    ⟪combine u v,combine u v⟫≤c:=by rw [dot];linarith

lemma terminal_support {p q z:E} {M R:ℝ} (pq:‖p‖≤M) (small:‖q‖≤M) (room:3*M≤R) (endpt:‖z‖=R):
    ⟪q,p+z⟫≤⟪p+z,p+z⟫:=by
  have tr : ‖z‖≤‖p+z‖+‖p‖:=by simpa using norm_sub_le (p+z) p
  have n:=norm_nonneg p
  rw [endpt] at tr
  have top : ‖q‖≤‖p+z‖:=by linarith
  rw [real_inner_self_eq_norm_sq,pow_two]
  exact (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right top (norm_nonneg _))
end
end LogisticRenewal.Motif

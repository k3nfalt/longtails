import LongTails.Proofs.SeparableLogisticTriplePair

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalReturn

open SeparableLogisticTriplePair SeparableLogisticTripleScores SeparableLogisticTrajectory

lemma cancel {p r d : ℝ} (pos : 0<p) (lo : -1≤r) (other : -1≤d) (d1 : d≤1) :
    let v := max 0 (-r)/p
    0≤v ∧ p*v≤1 ∧ 0≤r+v*p ∧ -(1+v)≤d-v ∧ -(1+v)≤1-v*d := by
  intro l
  have e : l*p=max 0 (-r) := div_mul_cancel₀ _ pos.ne'
  have non : 0≤l := div_nonneg (le_max_left ..) pos.le
  have high : max 0 (-r)≤1 := max_le (by norm_num) (by linarith only [lo])
  refine ⟨non,by linarith only [e,high],by linarith only [e,le_max_right 0 (-r)],by linarith only [other],?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left d1 non]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B p τ : ℝ}

lemma drift (z : Rows x g) (e : Fin 3≃ι) {s t : ℕ} (st : s≤t) (gp : 0≤g) (pp : 0<p)
    (corrPair : ⟪z.e (e 0),z.e (e 1)⟫= -p) (feas : 0≤z.score B t (e 1))
    (hit : z.score B t (e 2)≤τ) :
    p*z.score B s (e 2)≤p*τ+max 0 (z.score B s (e 1))+
      (p+1)*(mass z B s t (e 1)+mass z B s t (e 2)) := by
  let r := ⟪z.e (e 0),z.e (e 2)⟫
  let d := ⟪z.e (e 1),z.e (e 2)⟫
  let l := max 0 (-r)/p
  have hr := abs_le.mp (corr z (e 0) (e 2))
  have hd := abs_le.mp (corr z (e 1) (e 2))
  obtain ⟨ln,lu,a,b,c⟩ := cancel (r:=r) (d:=d) pp hr.1 hd.1 hd.2
  let M (i : Fin 3) := mass z B s t (e i)
  have mn (i) : 0≤M i := mul_nonneg (sub_nonneg.mpr (coeff_mono x B _ st)) (gp.trans (z.len (e i)).1)
  have tr := score_change z B s t (e 2)
  have sh := score_change z B s t (e 1)
  rw [sum_three e,real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at tr sh
  rw [corrPair,←real_inner_comm (z.e (e 2)) (z.e (e 1))] at sh
  change z.score B t (e 2)-z.score B s (e 2)=M 0*r+M 1*d+M 2 at tr
  change z.score B t (e 1)-z.score B s (e 1)=M 0*(-p)+M 1+M 2*d at sh
  change 0≤l at ln
  change p*l≤1 at lu
  change 0≤r+l*p at a
  change -(1+l)≤d-l at b
  change -(1+l)≤1-l*d at c
  have drop : z.score B s (e 2)≤τ+l*z.score B s (e 1)+(1+l)*(M 1+M 2) := by
    nlinarith only [tr,congrArg (fun x : ℝ => l*x) sh,hit,mul_nonneg ln feas,mul_nonneg a (mn 0),
      mul_le_mul_of_nonneg_right b (mn 1),mul_le_mul_of_nonneg_right c (mn 2)]
  have start := le_max_right 0 (z.score B s (e 1))
  have scale := mul_le_mul_of_nonneg_left start (mul_nonneg pp.le ln)
  have lim := mul_le_mul_of_nonneg_right lu (le_max_left 0 (z.score B s (e 1)))
  change p*z.score B s (e 2)≤p*τ+max 0 (z.score B s (e 1))+(p+1)*(M 1+M 2)
  nlinarith only [scale,lim,mul_le_mul_of_nonneg_left drop pp.le,mul_le_mul_of_nonneg_right lu (add_nonneg (mn 1) (mn 2))]

end LongTails.Proofs.SeparableLogisticThermalReturn

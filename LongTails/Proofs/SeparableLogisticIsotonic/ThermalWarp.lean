import LongTails.Proofs.SeparableLogisticScalarProjection
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic

def warp (s : ℝ) := s*Real.exp (-8/s)

lemma positive {s : ℝ} (sp : 0<s) : 0<warp s := mul_pos sp (Real.exp_pos _)

lemma strict {s t : ℝ} (sp : 0<s) (st : s<t) : warp s<warp t := by
  have tp:=sp.trans st
  dsimp [warp]
  apply mul_lt_mul_of_pos_right st (Real.exp_pos _) |>.trans_le
  apply mul_le_mul_of_nonneg_left _ tp.le
  apply Real.exp_le_exp.mpr
  rw [div_le_div_iff₀ sp tp];linarith

lemma debit {d : ℝ} (hn : 0≤d) (hu : d≤1) : d/2≤1-Real.exp (-d) := by
  have p:=Real.add_one_le_exp d
  have dp:=Real.exp_pos d
  rw [Real.exp_neg,le_sub_iff_add_le,←le_sub_iff_add_le']
  apply (inv_le_comm₀ dp (show 0<1-d/2 by linarith)).mpr; try positivity
  apply (inv_le_iff_one_le_mul₀ (by linarith only [hu] : 0<1-d/2)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left p (show 0≤1-d/2 by linarith only [hu]),mul_nonneg hn (sub_nonneg.mpr hu)]

lemma monotone_contact {s h : ℝ} (sp : 0<s) (hp : 0<h) :
    contact (warp s/warp h) ≤contact (s/h) := by
  let y:=s/h
  have yp : 0<y:=div_pos sp hp
  have f : warp s/warp h=y*Real.exp (8/h-8/s) := by
    dsimp only [warp,y];rw [show 8/h-8/s=(-8/s)-(-8/h) by ring,Real.exp_sub];ring
  rw [f];unfold contact
  rcases le_total s h with le|le
  · have a : y≤1 := (div_le_one hp).mpr le
    have k : Real.exp (8/h-8/s)≤1 := Real.exp_le_one_iff.mpr (by rw [sub_nonpos,div_le_div_iff₀ hp sp];linarith)
    have v:=mul_le_mul_of_nonneg_left k yp.le
    nlinarith only [mul_nonneg (show 0≤y-y*Real.exp (8/h-8/s) by linarith) (show 0≤2-y-y*Real.exp (8/h-8/s) by linarith)]
  · have a : 1≤y := (one_le_div hp).mpr le
    have k : 1≤Real.exp (8/h-8/s) := Real.one_le_exp_iff.mpr (by rw [sub_nonneg,div_le_div_iff₀ sp hp];linarith)
    have v:=mul_le_mul_of_nonneg_left k yp.le
    nlinarith only [mul_nonneg (show 0≤y*Real.exp (8/h-8/s)-y by linarith) (show 0≤y*Real.exp (8/h-8/s)+y-2 by linarith)]
lemma heat {s h : ℝ} (sl : 8≤s) (hs : 2*s≤h) :
    contact (warp s/warp h)+2*s/h^2*Real.log (h/s)≤contact (s/h) := by
  have sp : 0<s:=by linarith
  have hp : 0<h:=by linarith
  let D:=8/s-8/h
  have du : D≤1 := by dsimp [D];linarith only [(div_le_one sp).mpr sl,div_pos (by norm_num : (0:ℝ)<8) hp]
  have dn : 0≤D := sub_nonneg.mpr ((div_le_div_iff₀ hp sp).mpr (by linarith))
  have de:=debit dn du
  let y:=s/h
  have yp : 0<y:=div_pos sp hp
  have yu : y≤1/2 := (div_le_iff₀ hp).mpr (by linarith)
  let v:=Real.exp (-D)
  have vu : v≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr dn)
  have p:=mul_le_mul_of_nonneg_left de yp.le
  change y*(D/2)≤y*(1-v) at p
  have x:=mul_le_mul_of_nonneg_left vu yp.le
  have xlo : 0≤y-y*v := by linarith only [x]
  have pay:=mul_nonneg xlo (show 0≤1-y-y*v by linarith only [x,yu])
  have gap : y-y*v≤contact y-contact (y*v):=by unfold contact;nlinarith only [pay]
  have eq : warp s/warp h=y*v := by dsimp only [warp,y,v,D];rw [show -(8/s-8/h)=(-8/s)-(-8/h) by ring,Real.exp_sub];ring
  rw [eq]
  have ratio:=Real.log_le_sub_one_of_pos (div_pos hp sp)
  have bound :=mul_le_mul_of_nonneg_left ratio (show 0≤2*s/h^2 by positivity)
  have cash : 2*s/h^2*(h/s-1)≤y*(D/2) := by dsimp only [y,D];field_simp;nlinarith only [hs,sp]
  linarith only [bound,cash,gap,p]

lemma ceiling {r t d : ℝ} (nr : 0≤r) (pt : 0<t) (pd : 0<d) (_bound : r≤t) :
    (t-r)*Real.log (d/t) ≤ t*(1+Real.log (d/t))-r*(1+Real.log (d/r)) := by
  rcases eq_or_lt_of_le nr with h|hr
  · rw [←h];linarith
  rw [Real.log_div pd.ne' pt.ne',Real.log_div pd.ne' hr.ne']
  have log:=Real.log_le_sub_one_of_pos (div_pos pt hr)
  rw [Real.log_div pt.ne' hr.ne'] at log
  have q:=mul_le_mul_of_nonneg_left log hr.le
  have eq : r*(t/r-1)=t-r := by field_simp
  rw [eq] at q
  nlinarith only [q]
end
end LogisticRenewal.Thermal

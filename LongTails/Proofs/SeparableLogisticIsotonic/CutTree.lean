import LongTails.Proofs.SeparableLogisticIsotonic.CutTensor
import LongTails.Proofs.SeparableLogisticIsotonic.CutDyadic

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutTree

open LogisticRenewal.Thermal CutSlide CutDyadic CutTensor CutSplit

noncomputable def W (A C:ℝ):ℝ:=envelope A C

lemma mono {a b c d:ℝ} (ap:0<a) (ab:a≤b) (cn:0≤c) (cd:c≤d) : W a c≤W b d :=
  (Nat.cast_le (α:=ℝ)).mpr ((amplitude_mono ap ab cn).trans (price_mono (ap.trans_le ab) cn cd))

lemma product {x y u v H:ℝ} (x1:1≤x) (y1:1≤y) (u1:1≤u) (v1:1≤v) (uh:u≤H) (vh:v≤H) :
    W x u*W y v≤W (H^2*(x*y)) (u+v+3) := by
  have h1:=u1.trans uh
  have hp:=zero_lt_one.trans_le h1
  have cmp: (1+1/H)^2*u+v≤u+v+3:=by
    have one:1/H≤1:=(one_div_le_one_div_of_le zero_lt_one h1).trans (by norm_num)
    have eq:(1+1/H)^2*u=u+(2+1/H)*(u/H):=by field_simp;ring
    rw [eq];have uq:u/H≤1:=(div_le_one hp).mpr uh
    nlinarith only [mul_le_mul (show 2+1/H≤3 by linarith only [one]) uq (div_nonneg (zero_le_one.trans u1) hp.le) (by norm_num : (0:ℝ)≤3)]
  have orig:=stamp x1 y1 u1 v1 h1
  have bil:envelope x u*envelope y v ≤ envelope (x*(H*v*y)) ((1+1/H)^2*u+v):=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans orig
  change (envelope x u:ℝ)*(envelope y v:ℝ)≤_
  apply le_trans (b:=W (x*(H*v*y)) ((1+1/H)^2*u+v)) (by dsimp [W];exact_mod_cast bil)
  apply mono (by positivity) _ (by positivity) cmp
  have e:=mul_le_mul_of_nonneg_left vh (show 0≤x*H*y by positivity)
  linarith only [e,show x*(H*v*y)=v*(x*H*y) by ring,show H^2*(x*y)=H*(x*H*y) by ring,
    show (x*H*y)*v=v*(x*H*y) by ring,show (x*H*y)*H=H*(x*H*y) by ring]

lemma two_children {x a c C P B E m R D H:ℝ} (x1:1≤x)
    (p0:0≤P) (pc:P≤c) (he:c+5≤H) (xp:0≤B) (m1:1≤m) (r1:1≤R)
    (depth:26+2*D≤c) (dn:0≤D)
    (sep:W a c≤B*(W x (P+5)+1)*(W x (c-P+4)+1)+E)
    (replace:∀u:ℝ,c/2≤u → u≤c+5 → W x u≤R*W (m*x) (u-(D+12)))
    (low:E≤C*W (H^2*m*x^2) (c-D)) :
    W a c≤(4*B*R+C)*W (H^2*m*x^2) (c-D) := by
  let u:=P+5
  let v:=c-P+4
  have u1:1≤u:=by dsimp [u];linarith
  have v1:1≤v:=by dsimp [v];linarith
  have hu:u≤c+5:=by dsimp [u];linarith
  have hv:v≤c+5:=by dsimp [v];linarith
  have sum:u+v=c+9:=by dsimp [u,v];ring
  have b1:1≤W x u:=Nat.one_le_cast.mpr (Balance.one x1 u1)
  have b2:1≤W x v:=Nat.one_le_cast.mpr (Balance.one x1 v1)
  have prep:=mul_le_mul (show W x u+1≤2*W x u by linarith only [b1]) (show W x v+1≤2*W x v by linarith only [b2])
    (by linarith only [b2]) (by linarith only [b1])
  have xbig:1≤m*x:=one_le_mul_of_one_le_of_one_le m1 x1
  have pm:W x u*W x v≤R*W (H^2*m*x^2) (c-D):=by
    by_cases l:c/2≤u
    · have u':1≤u-(D+12):=by linarith only [depth,l]
      have sub:=replace u l hu
      have bound:=product xbig x1 u' v1 (by linarith only [hu,he,dn]) (hv.trans he)
      rw [show H^2*(m*x*x)=H^2*m*x^2 by ring,show (u-(D+12))+v+3=c-D by linarith only [sum]] at bound
      calc
        _ ≤ (R*W (m*x) (u-(D+12)))*W x v := mul_le_mul_of_nonneg_right sub (zero_le_one.trans b2)
        _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left bound (zero_le_one.trans r1)
    · have vbig:c/2+1≤v:=by linarith only [sum,le_of_not_ge l]
      have v':1≤v-(D+12):=by linarith only [vbig,depth]
      have sub:=replace v (by linarith only [vbig]) hv
      have bound:=product x1 xbig u1 v' (hu.trans he) (by linarith only [hv,he,dn])
      rw [show H^2*(x*(m*x))=H^2*m*x^2 by ring,show u+(v-(D+12))+3=c-D by linarith only [sum]] at bound
      calc
        _ ≤ W x u*(R*W (m*x) (v-(D+12))) := mul_le_mul_of_nonneg_left sub (zero_le_one.trans b1)
        _ ≤ _ := by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left bound (zero_le_one.trans r1)
  change W a c≤B*(W x u+1)*(W x v+1)+E at sep
  have sf:=mul_le_mul_of_nonneg_left prep xp
  have tf:=mul_le_mul_of_nonneg_left pm (show 0≤4*B by positivity)
  nlinarith only [sep,sf,tf,low]

end LongTails.Proofs.SeparableLogisticIsotonic.CutTree

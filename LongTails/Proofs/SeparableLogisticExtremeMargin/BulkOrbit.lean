import LongTails.Proofs.SeparableLogisticExtremeMargin.BulkDrive

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

structure Env (I E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] where
  h : ℝ
  P : ℝ
  R : ℝ
  a : ℝ
  p : I→ℝ
  y : I→E
  q : Bool×Bool→ℝ
  hlarge : 1024≤h
  Plarge : 262144*Real.log h≤P
  qpos : ∀ j,0≤q j
  qsum : (∑ j,q j)∈Set.Icc (1:ℝ) (4*h)
  pmin : ∀ i,1/h≤p i
  pn : ∑ i,p i=1
  center : ∑ i,p i • y i=0
  unit : ∀ i,‖y i‖≤1
  Rbox : R∈Set.Icc (1:ℝ) (h^8)
  frame : ∀ w : E,∃ i,‖w‖^2≤R*⟪w,y i⟫^2
  amp : |a|≤h

structure Slice (f : Env I E) where
  A : ℝ
  S : Bool→ℝ
  B : Bool→ℝ
  v : E
  hA : |A|≤f.P/256
  hS : ∀ j,|S j-f.P|≤f.P/32
  hB : ∀ j,|B j|≤f.P/16
  hv : ‖v‖≤1

structure Near {f : Env I E} (X Y : Slice f) (K : ℝ) : Prop where
  hA : |X.A-Y.A|≤K
  hS : ∀ j,|X.S j-Y.S j|≤K
  hB : ∀ j,|X.B j-Y.B j|≤K
  hv : ‖X.v-Y.v‖≤K

noncomputable def advance (f : Env I E) (X : Slice f) (z : E) :=
  regular f.p f.y f.q X.A X.S X.B f.a X.v z

noncomputable def orbit (f : Env I E) (X : ℕ→Slice f) : ℕ→E :=
  Nat.rec (0:E) fun t z => advance f (X t) z

lemma Env.hpos (f : Env I E) : 0<f.h := by linarith only [f.hlarge]
lemma Env.Ppos (f : Env I E) : 0≤f.P :=
  (mul_nonneg (by norm_num : 0≤(262144:ℝ)) (Real.log_nonneg (by linarith only [f.hlarge] : 1≤f.h))).trans f.Plarge

lemma orbit_radius (f : Env I E) (X : ℕ→Slice f) (t : ℕ) : ‖orbit f X t‖≤Real.exp (-(f.P/16)) := by
  induction t with
  | zero => simpa only [orbit,Nat.rec_zero,norm_zero] using (Real.exp_pos (-(f.P/16))).le
  | succ t ih =>
    exact bulk_radius f.p f.y f.q _ _ _ f.a _ _ f.hlarge f.Plarge (X t).hA (X t).hS f.qpos f.qsum
      f.pmin f.pn f.center f.unit f.Rbox f.frame (X t).hB f.amp (X t).hv ih

lemma advance_vary (f : Env I E) (X Y : Slice f) (z w : E) {K : ℝ} (near : Near X Y K)
    (hz : ‖z‖≤Real.exp (-(f.P/16))) (hw : ‖w‖≤Real.exp (-(f.P/16))) :
    ‖advance f X z-advance f Y w‖≤ (1-Real.exp (-(f.P/32))/f.h^12)*‖z-w‖+
      20*f.h*Real.exp (-(f.P/16))*K := by
  have one := Real.exp_le_one_iff.mpr (show -(f.P/16)≤0 by linarith only [f.Ppos])
  have core := cloud_regular f.p f.y f.q X.A X.S z w f.hlarge f.Plarge X.hA X.hS f.qpos f.qsum
    f.pmin f.pn f.unit f.Rbox f.frame (hz.trans one) (hw.trans one)
  have base := mixed_lip f.p f.y f.q X.A Y.A X.S Y.S w near.hA near.hS f.qpos f.qsum.2
    (fun i => (one_div_nonneg.mpr f.hpos.le).trans (f.pmin i)) f.pn f.center f.unit
  have gate := gate_vec X.B Y.B X.S Y.S f.a X.v Y.v f.Ppos X.hB Y.hB X.hS Y.hS near.hB near.hS f.amp X.hv near.hv
  have kin := (norm_nonneg _).trans near.hv
  let U := mixedCloud f.p f.y f.q (cloudBias X.A X.S) z
  let V := mixedCloud f.p f.y f.q (cloudBias X.A X.S) w
  let W := mixedCloud f.p f.y f.q (cloudBias Y.A Y.S) w
  let F := (f.a*gateDiff X.B X.S) • X.v
  let G := (f.a*gateDiff Y.B Y.S) • Y.v
  change ‖(U+F)-(W+G)‖≤_
  rw [show (U+F)-(W+G)=(U-V)+(V-W)+(F-G) by abel]
  have H := (norm_add_le ((U-V)+(V-W)) (F-G)).trans (add_le_add (norm_add_le (U-V) (V-W)) (le_refl _))
  apply H.trans
  change ‖U-V‖≤_ at core
  change ‖V-W‖≤_ at base
  change ‖F-G‖≤_ at gate
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (show 0≤8*f.h by linarith only [f.hpos])) kin
  linarith only [core,base,gate,hm]

lemma orbit_vary (f : Env I E) (X Y : ℕ→Slice f) (T : ℕ) {K : ℝ} (hK : 0≤K) (near : ∀ t<T,Near (X t) (Y t) K) :
    ∀ t≤T,‖orbit f X t-orbit f Y t‖≤5*K/f.h^100 := by
  let rate := Real.exp (-(f.P/32))/f.h^12
  have rp : 0<rate := div_pos (Real.exp_pos _) (pow_pos f.hpos _)
  have rh : rate≤1 := (div_le_one (pow_pos f.hpos _)).mpr
    ((Real.exp_le_one_iff.mpr (show -(f.P/32)≤0 by linarith only [f.Ppos])).trans (one_le_pow₀ (by linarith only [f.hlarge] : 1≤f.h)))
  have h := (reserve f.hlarge f.Plarge).2.2
  change (4*f.h*Real.exp (-(f.P/16)))/rate≤1/f.h^100 at h
  have c := (div_le_iff₀ rp).mp h
  apply propagate (fun t => ‖orbit f X t-orbit f Y t‖) (fun _ => 20*f.h*Real.exp (-(f.P/16))*K) (fun _ => rate) T
  · simp only [orbit,Nat.rec_zero,sub_self,norm_zero]; positivity
  · exact fun _ _ => ⟨rp.le,rh⟩
  · intro t ht
    have cc := mul_le_mul_of_nonneg_right c (show 0≤5*K by linarith)
    convert cc using 1 <;> ring
  · exact fun t ht => advance_vary f (X t) (Y t) _ _ (near t ht) (orbit_radius f X t) (orbit_radius f Y t)

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

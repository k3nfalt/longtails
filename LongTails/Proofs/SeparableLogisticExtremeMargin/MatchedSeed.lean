import LongTails.Proofs.SeparableLogisticExtremeMargin.BoundaryFeedback
import LongTails.Proofs.SeparableLogisticExtremeMargin.ClockBlock
import LongTails.Proofs.SeparableLogisticExtremeMargin.CorePost
import LongTails.Proofs.SeparableLogisticExtremeMargin.UltraLeak

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}

noncomputable def BulkFrame.endCenter (B : BulkFrame I p) (w : Full p) := mixedCloud B.f B.y B.env.q
  (cloudBias (trueMean w.signals p.win.time) (w.S p.win.time)) (w.z p.win.time)

omit [CompleteSpace E] in
lemma Shell.bulk_damping (p : Shell E) : Real.exp (-(P p/16))≤1/p.h^300 := by
  have hh : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h : (300:ℝ)*Real.log p.h≤P p/16 := by linarith only [p.thermal.2.2.2.2,Real.log_nonneg (show 1≤p.h by linarith only [p.toBurnEnv.hp])]
  have u := Real.exp_le_exp.mpr h
  rw [show (300:ℝ)=(300:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hh] at u
  rw [Real.exp_neg,←one_div];exact one_div_le_one_div_of_le (pow_pos hh _) u

lemma BulkFrame.end_small (B : BulkFrame I p) (w : Full p) : ‖B.endCenter w‖≤1 := by
  let z := w.z p.win.time
  let r := cloudBias (trueMean w.signals p.win.time) (w.S p.win.time)
  let q := B.env.q
  have J := impulse B.f B.y r q z B.fpos B.fn B.meanZero B.unit B.env.qpos (show (∑ j,q j)≤4*p.h from B.env.qsum.2)
  have zz : ‖z‖≤1/p.h^300 := (w.z_bound _).trans p.bulk_damping
  have hh : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have sr : (1+4*p.h)*(1/p.h^300)≤1 := by
    rw [mul_one_div,div_le_one (pow_pos hh _)]
    have sq := pow_le_pow_right₀ h1 (show 2≤300 by norm_num)
    nlinarith only [sq,sq_nonneg (p.h-4),p.toBurnEnv.hp]
  exact (norm_add_le z (∑ j,q j • field B.f B.y (r j) z)).trans (by nlinarith only [J,zz,mul_le_mul_of_nonneg_left zz (show 0≤1+4*p.h by linarith only [hh]),sr])

omit [CompleteSpace E] in
lemma mixed_state (p : I→ℝ) (y : I→E) (q r : Bool×Bool→ℝ) (z u : E) {h : ℝ}
    (pn : ∑ i,p i=1) (p₀ : ∀ i,0≤p i) (unit : ∀ i,‖y i‖≤1) (q₀ : ∀ j,0≤q j) (qs : ∑ j,q j≤4*h) :
    ‖mixedCloud p y q r z-mixedCloud p y q r u‖≤(1+4*h)*‖z-u‖ := by
  rw [show mixedCloud p y q r z-mixedCloud p y q r u=(z-u)+∑ j,q j • (field p y (r j) z-field p y (r j) u) by
    unfold mixedCloud;simp_rw [smul_sub,Finset.sum_sub_distrib];abel]
  apply (norm_add_le ..).trans (add_le_add (le_refl _) (norm_sum_le ..)) |>.trans
  have S := Finset.sum_le_sum (s:=Finset.univ) fun j _ => (mul_le_mul_of_nonneg_left (field_state p y (r j) z u p₀ pn unit) (q₀ j))
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (q₀ _)]
  rw [←Finset.sum_mul] at S
  nlinarith only [S,mul_le_mul_of_nonneg_right qs (norm_nonneg (z-u))]

lemma BulkFrame.end_gain (B : BulkFrame I p) (w v : Full p) :
    ‖B.endCenter w-B.endCenter v‖≤(1+4*p.h)*dist (w 0) (v 0)+dist w v/p.h^200 := by
  let T := p.win.time
  let K := dist w v
  let z := w.z T
  let u := v.z T
  have hh : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have kp : 0≤K := dist_nonneg
  have m := (signal_distance w v T (by dsimp only [T];omega)).1
  have sc := (p.win.unit_bounds.1 T (by dsimp only [T];omega)).1
  have ax : |trueMean w.signals T-trueMean v.signals T|≤2*p.h*K := by
    apply m.trans
    have s := mul_le_mul (dist_le_pi_dist w v 2) (by linarith only [sc,p.win.cap,hh] : axisScale p.h p.g T≤p.h) (p.scale_pos T) kp
    have b := div_le_self (show 0≤8*dist w v by linarith only [kp]) (one_le_pow₀ h1 (n:=3900))
    nlinarith only [s,b,mul_le_mul_of_nonneg_right p.toBurnEnv.hp kp,kp]
  have su (j) : |w.S T j-v.S T j|≤2*p.h*K := by
    rw [show w.S T j-v.S T j=(w.sl T (j,true)-v.sl T (j,true))+(w.sl T (j,false)-v.sl T (j,false)) by unfold Full.S;ring]
    apply (abs_add_le ..).trans
    nlinarith only [((coordinates w v T).2.2.1 (j,true)).trans (dist_le_pi_dist w v 3),((coordinates w v T).2.2.1 (j,false)).trans (dist_le_pi_dist w v 3),mul_le_mul_of_nonneg_right h1 kp]
  have q₁ : ∑ j,B.env.q j≤4*p.h := B.env.qsum.2
  let X := mixedCloud B.f B.y B.env.q (cloudBias (trueMean w.signals T) (w.S T)) u
  have a := mixed_state B.f B.y B.env.q (cloudBias (trueMean w.signals T) (w.S T)) z u B.fn B.fpos B.unit B.env.qpos q₁
  have raw := mixed_lip B.f B.y B.env.q _ _ (w.S T) (v.S T) u ax su B.env.qpos q₁ B.fpos B.fn B.meanZero B.unit
  have zz : ‖u‖≤1/p.h^300 := (v.z_bound T).trans p.bulk_damping
  have bound : 8*p.h*‖u‖*(2*p.h*K)≤K/p.h^200 := by
    have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left zz (show 0≤8*p.h by linarith only [hh])) (show 0≤2*p.h*K by positivity)
    apply a.trans;rw [show p.h^300=p.h^200*p.h^100 by ring];field_simp
    have e := pow_le_pow_right₀ h1 (show 1≤98 by norm_num);rw [pow_one] at e
    nlinarith only [mul_le_mul_of_nonneg_right (p.toBurnEnv.hp.trans e) kp,kp]
  have zΔ : ‖z-u‖≤dist (w 0) (v 0) := (coordinates w v T).2.2.2.2
  exact (norm_sub_le_norm_sub_add_norm_sub (B.endCenter w) X (B.endCenter v)).trans (add_le_add (a.trans (mul_le_mul_of_nonneg_left zΔ (by linarith only [hh]))) (raw.trans bound))

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}

structure Anchor (p : Shell E) where
  center : E
  room : 32768≤p.h*p.κ
  bound : ‖center‖≤p.h*p.κ/4096

noncomputable def flux (R : Read) := (∑ b,R.2 true b)-(∑ b,R.2 false b)
noncomputable def Cloud.cross (C : Cloud I p) (w : Full p) := (p.h*C.ρ*(p.win.νG/2))*flux (C.read w p.win.time)
noncomputable def Anchor.shift (a : Anchor p) (w : Full p) := a.center+(sample w.core.1.out 0).1.2
noncomputable def BulkFrame.vector (B : BulkFrame I p) (a : Anchor p) (w : Full p) :=
  tilt (a.shift w) (B.endCenter w) (0:E) (B.cross w)

lemma flux_lip {R S : Read} {e : ℝ} (close : LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.close R S e) : |flux R-flux S|≤4*e := by
  unfold flux
  rw [show (∑ b,R.2 true b)-(∑ b,R.2 false b)-((∑ b,S.2 true b)-(∑ b,S.2 false b))=
    ((∑ b,R.2 true b)-(∑ b,S.2 true b))-((∑ b,R.2 false b)-(∑ b,S.2 false b)) by ring]
  apply (abs_sub ..).trans
  linarith only [LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.sum_pair (fun b => (close true b).2),LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.sum_pair (fun b => (close false b).2)]

omit [CompleteSpace E] in
lemma flux_ideal (p : Shell E) : flux (proxy (live p p.win.time))=1 := by
  norm_num [flux,proxy,live,mode,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.ideal,Fintype.sum_bool]

lemma Cloud.cross_bounds (C : Cloud I p) (w : Full p) : p.h/512≤C.cross w := by
  have a := flux_lip (C.close w p.win.time le_rfl)
  rw [flux_ideal] at a
  have fl : (1/2:ℝ)≤flux (C.read w p.win.time) := by linarith only [(abs_le.mp a).1]
  have h0 : 0≤p.h := by linarith only [p.toBurnEnv.hp]
  have ρ0 : 0≤C.ρ := by linarith only [C.ratio.1]
  have c := mul_le_mul C.ratio.1 p.win.νbox.1 (by norm_num) ρ0
  have g := mul_le_mul (mul_le_mul_of_nonneg_left c h0) fl (by norm_num : (0:ℝ)≤1/2) (mul_nonneg h0 (mul_nonneg ρ0 (by linarith only [p.win.νbox.1])))
  unfold Cloud.cross;nlinarith only [g]

lemma Cloud.cross_lip (C : Cloud I p) (w v : Full p) : |C.cross w-C.cross v|≤4*p.h*(dist w v/p.h^300) := by
  let g := p.h*C.ρ*(p.win.νG/2)
  have h0 : 0≤p.h := by linarith only [p.toBurnEnv.hp]
  have ρ0 : 0≤C.ρ := by linarith only [C.ratio.1]
  have ν : 0≤p.win.νG := by linarith only [p.win.νbox.1]
  have pos : 0≤g := mul_nonneg (mul_nonneg h0 ρ0) (by positivity)
  have gcap : g≤p.h := (mul_le_of_le_one_right (mul_nonneg h0 ρ0) (by linarith only [p.win.νbox.2])).trans (mul_le_of_le_one_right h0 C.ratio.2)
  have F := flux_lip (w.read_distance v C.ρ C.f C.y C.ratio.1 C.size C.fpos C.fn C.unit p.win.time le_rfl)
  unfold Cloud.cross;rw [←mul_sub,abs_mul,abs_of_nonneg pos]
  have s := mul_le_mul gcap F (abs_nonneg _) h0
  exact s.trans_eq (by ring)

lemma Anchor.shift_lip (a : Anchor p) (w v : Full p) : ‖a.shift w-a.shift v‖≤dist (w 0) (v 0) := by
  unfold Anchor.shift;rw [add_sub_add_left_eq_sub]
  have H := (norm_snd_le (sample w.core.1.out 0-sample v.core.1.out 0).1).trans ((norm_fst_le _).trans (sample_gap ..))
  exact H.trans (w.coreDistance v)

lemma BulkFrame.vector_box (B : BulkFrame I p) (a : Anchor p) (w : Full p) : ‖B.vector a w‖≤p.κ := by
  have hp : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have rr := B.cross_bounds w
  have rp : 0<B.cross w := by linarith only [rr,hp]
  have h0 := norm_snd_le (sample w.core.1.out 0).1
  have hc : ‖w.core.1.out‖≤1/p.h^100 := by simpa only [Shell.top,disk,Metric.mem_closedBall,dist_zero_right] using w.core.1.spec
  have cap := (h0.trans ((norm_fst_le _).trans (sample_norm w.core.1.out 0))).trans hc
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have u : ‖(sample w.core.1.out 0).1.2‖≤1 := cap.trans ((div_le_one (pow_pos hp _)).mpr (one_le_pow₀ h1))
  have h := (norm_add_le a.center (sample w.core.1.out 0).1.2).trans (add_le_add a.bound u)
  unfold BulkFrame.vector tilt;rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos rp,inv_mul_eq_div,div_le_iff₀ rp]
  apply (norm_sub_le ..).trans
  change ‖a.shift w‖≤p.h*p.κ/4096+1 at h
  nlinarith only [h,B.end_small w,a.room,mul_le_mul_of_nonneg_right rr p.κpos]

lemma BulkFrame.vector_gain (B : BulkFrame I p) (a : Anchor p) (w v : Full p) :
    ‖B.vector a w-B.vector a v‖≤p.h^8*dist (w 0) (v 0)+dist w v/p.h^60 := by
  let D := dist (w 0) (v 0)
  let K := dist w v
  have dp : 0≤D := dist_nonneg
  have kp : 0≤K := dist_nonneg
  have hp : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have g := vector_response (a.shift w) (a.shift v) (B.endCenter w) (B.endCenter v) (0:E) 0 (h:=p.h/2) (b:=B.cross w) (by positivity)
    (by linarith only [B.cross_bounds w]) (b':=B.cross v) (by linarith only [B.cross_bounds v,hp] : 0<B.cross v).ne' ((B.vector_box a v).trans B.size)
  simp only [sub_self,norm_zero,add_zero,mul_one] at g
  have cross := B.cross_lip w v
  have e := B.end_gain w v
  have fac : 256/(p.h/2)≤1 := (div_le_one (by positivity)).mpr (by linarith only [p.toBurnEnv.hp])
  have n0 : 0≤‖a.shift w-a.shift v‖+‖B.endCenter w-B.endCenter v‖+|B.cross w-B.cross v| := by positivity
  have gg := g.trans (mul_le_of_le_one_left n0 fac)
  change ‖B.vector a w-B.vector a v‖≤_ at gg
  have coeff : 2+4*p.h≤p.h^8 := by
    have q := pow_le_pow_right₀ h1 (show 2≤8 by norm_num)
    nlinarith only [q,sq_nonneg (p.h-4),p.toBurnEnv.hp]
  have tick : 4*p.h*(K/p.h^300)≤K/p.h^200 := by
    rw [show p.h^300=p.h^200*p.h^100 by ring];field_simp
    have a := pow_le_pow_right₀ h1 (show 1≤99 by norm_num);rw [pow_one] at a
    nlinarith only [mul_le_mul_of_nonneg_right (p.toBurnEnv.hp.trans a) kp,kp]
  have fade := absorb p kp (show 60<200 by norm_num)
  have n : 0≤K/p.h^200 := div_nonneg kp (pow_nonneg hp.le _)
  apply gg.trans
  nlinarith only [a.shift_lip w v,e,cross,tick,fade,n,mul_le_mul_of_nonneg_right coeff dp]

noncomputable def BulkFrame.gateBlock (B : BulkFrame I p) (a : Anchor p) (w : Full p) : GateBox p :=
  ⟨⟨B.pitch w,(B.pitch_box w).1⟩,⟨B.vector a w,by simpa only [Shell.gate,disk,Metric.mem_closedBall,dist_zero_right] using B.vector_box a w⟩⟩

lemma BulkFrame.gate_gain (B : BulkFrame I p) (a : Anchor p) (w v : Full p) :
    dist (B.gateBlock a w) (B.gateBlock a v)≤p.h^8*dist (w 0) (v 0)+dist w v/p.h^60 := by
  apply max_le (B.pitch_gain w v)
  change dist (B.vector a w) (B.vector a v)≤_
  rw [dist_eq_norm];exact B.vector_gain a w v

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
variable {k : ℕ} {F : Model k} {I : Type} [Fintype I]
variable {p : Shell (centerSpace F)} {B : BulkFrame I p}

noncomputable def MainData.coreBlock (D : MainData F B) (w : Full p) : CoreBox p :=
  ⟨⟨D.apply w,by simpa only [Shell.top,disk,Metric.mem_closedBall,dist_zero_right] using D.inside w⟩,B.bulkBlock w⟩

noncomputable def MainData.replay (D : MainData F B) (a : Anchor p) (w : Full p) : Full p :=
  Fin.cases (D.coreBlock w) (Fin.cases (B.gateBlock a w)
    (Fin.cases (B.axisBlock w) (Fin.cases (B.fastBlock w) (Fin.cases (B.entryBlock w) (fun i => Fin.elim0 i)))))

lemma MainData.mixed (D : MainData F B) (a : Anchor p) : ∃ z : Full p,∀ i,z i=D.replay a z i := by
  apply LongTails.Proofs.SeparableLogisticExtremeMargin.Boundary.solve (E:=Blocks p) (h:=p.h)
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by norm_num : 100≤16384)).trans p.hlarge) (fun i w => D.replay a w i)
  intro i w v A ha early
  have hh : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have pos := mul_nonneg (pow_nonneg hh.le 8) ha
  have smaller := div_le_div_of_nonneg_left (dist_nonneg : 0≤dist w v) (pow_pos hh 60) (pow_le_pow_right₀ h1 (show 60≤70 by norm_num))
  fin_cases i
  · change dist (D.coreBlock w) (D.coreBlock v)≤_
    apply max_le
    · change dist (D.apply w) (D.apply v)≤_
      rw [dist_eq_norm]
      exact (D.apply_lip w v).trans (smaller.trans (le_add_of_nonneg_left pos))
    · exact (B.bulk_gain w v).trans (le_add_of_nonneg_left pos)
  · change dist (B.gateBlock a w) (B.gateBlock a v)≤_
    exact (B.gate_gain a w v).trans (add_le_add_left (mul_le_mul_of_nonneg_left (early 0 (by decide)) (pow_nonneg hh.le _)) _)
  · exact B.axis_gain w v ha (early 1 (by decide))
  · exact B.fast_gain w v ha (early 0 (by decide)) (early 2 (by decide))
  · exact B.entry_gain w v ha (early 2 (by decide)) (early 3 (by decide))

structure Matched (D : MainData F B) (a : Anchor p) (z : Full p) : Prop where
  post : z.core.1.out=D.apply z
  bulk : ∀ t,z.z t=(B.bulkBlock z (clamp p.win.time t)).out
  pitch : z.gate.1.out=B.pitch z
  vector : z.gate.2.out=B.vector a z
  axes : z.axes=B.axisBlock z
  slots : z.fast=B.fastBlock z
  entry : z.entry=B.entryBlock z

lemma MainData.matching (D : MainData F B) (a : Anchor p) : ∃ z : Full p,Matched D a z := by
  obtain ⟨z,hz⟩ := D.mixed a
  have K : z.core=D.coreBlock z := hz 0
  have G : z.gate=B.gateBlock a z := hz 1
  refine ⟨z,⟨?_,?_,?_,?_,hz 2,hz 3,hz 4⟩⟩
  · exact congrArg (fun q : CoreBox p => q.1.out) K
  · intro t;exact congrArg (fun q : CoreBox p => (q.2 (clamp p.win.time t)).out) K
  · exact congrArg (fun q : GateBox p => q.1.out) G
  · exact congrArg (fun q : GateBox p => q.2.out) G

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
variable {k : ℕ} {F : Model k} {I : Type} [Fintype I]
variable {p : Shell (centerSpace F)} {B : BulkFrame I p} {D : MainData F B} {a : Anchor p} {w : Full p}

noncomputable def Cmean (B : BulkFrame I p) (w : Full p) (t : ℕ) :=
  B.axisValue w t+(p.g₀/8)*massSum w.signals t
noncomputable def Cslow (B : BulkFrame I p) (w : Full p) (t : ℕ) (j : Bool) :=
  B.slotValue w j t+slotCoeff p.toBurnEnv w.signals j*(p.g*massSum w.signals t)+4*(16*p.g)^2*w.S t j
noncomputable def Cseed (w : Full p) (t : ℕ) := p.h*p.ν/8+massSum w.signals t/4

lemma Matched.axes_match (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) :
    w.signals.A t=B.axisValue w t ∧ (∀ j,w.signals.U t j=B.slotValue w j t) := by
  let l := clamp p.win.time t
  have T : l.val=t := clamp_val ht
  have pos := LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration.scale_pos (show 0<p.h by linarith only [p.toBurnEnv.hp]) p.gp t
  constructor
  · change axisScale p.h p.g t*(w.axes.1 l).out=_
    rw [z.axes];change axisScale p.h p.g t*(B.axisValue w l/axisScale p.h p.g l)=_
    rw [T];field_simp
  · intro j;change axisScale p.h p.g t*(w.axes.2 l j).out=_
    rw [z.axes];change axisScale p.h p.g t*(B.slotValue w j l/axisScale p.h p.g l)=_
    rw [T];field_simp

lemma Matched.burn_read (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) :
    Cmean B w t=trueMean w.signals t ∧ ∀ j,Cslow B w t j=trueSlow w.signals j t+4*(16*p.g)^2*w.S t j := by
  obtain ⟨am,um⟩ := z.axes_match t ht
  constructor
  · rw [(formula w.signals false t).1,am];rfl
  · intro j;unfold Cslow trueSlow;rw [um]

lemma Cloud.axis_succ (C : Cloud I p) (u : Full p) (t : ℕ) :
    C.axisValue u (t+1)=C.axisValue u t + p.h*p.g₀^2*(N p.win.μ (C.read u t).1+u.gate.1.out*N p.win.νG (C.read u t).2) := by
  unfold Cloud.axisValue integral;rw [Finset.sum_range_succ];unfold meanDrive liftFactor
  field_simp [p.gp.ne'];ring

lemma Cloud.slot_succ (C : Cloud I p) (u : Full p) (t : ℕ) (j : Bool) :
    C.slotValue u j (t+1)=C.slotValue u j t-2048*p.h*p.g^2*LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.F p.win.μ p.win.νG (C.read u t) j := by
  unfold Cloud.slotValue integral;rw [Finset.sum_range_succ];ring

lemma Cmean_succ (B : BulkFrame I p) (u : Full p) (t : ℕ) :
    Cmean B u (t+1)=Cmean B u t+p.h*p.g₀^2*(N p.win.μ (B.read u t).1+u.gate.1.out*N p.win.νG (B.read u t).2)+
      (p.g₀/8)*(p.h*p.ν*massNow u.signals t) := by
  unfold Cmean;rw [B.axis_succ,(mass_rec u.signals t).2.1];ring

lemma Matched.slow_exit (z : Matched D a w) (j : Bool) :
    Cslow B w (p.win.time+1) j=(w.entry.2.1 j).out ∧ p.g*Cseed w (p.win.time+1)=w.entry.2.2.out := by
  have u := (z.axes_match _ le_rfl).2 j
  rw [z.entry]
  constructor
  · change Cslow B w (p.win.time+1) j=B.slowFinal w j
    unfold Cslow Cloud.slowFinal;rw [B.slot_succ,←u];ring
  · rfl

lemma Matched.mean_exit (z : Matched D a w) :
    Cmean B w (p.win.time+1)=p.win.target+(sample w.core.1.out 0).1.1 := by
  let t := p.win.time
  let ell := w.gate.1.out
  let μ := p.win.μ
  let ν := p.win.νG
  let C := fun i => N μ (B.read w i).1
  let G := fun i => N ν (B.read w i).2
  have scale : p.g^2*liftFactor p=p.g₀^2 := by unfold liftFactor;field_simp [p.gp.ne']
  have mass : B.axisValue w (t+1)=p.win.seedStart+p.h*p.g₀^2*(countMass μ C (C t) t+ell*countMass ν G (G t) t) := by
    unfold Cloud.axisValue integral initialMean countMass
    simp_rw [meanDrive,Finset.sum_range_succ,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
    dsimp only [μ,ν,C,G,ell,Window.seedStart];rw [←scale]
    ring
  have H := (B.pitch_box w).2.2
  rw [←z.pitch] at H
  change (p.win.target-p.win.seedStart+(sample w.core.1.out 0).1.1-(p.g₀/8)*massSum w.signals (t+1))/p.den =
    countMass μ C (C t) t/((t:ℝ)+3/2)+ell*(countMass ν G (G t) t/((t:ℝ)+3/2)) at H
  have den : p.den≠0 := by linarith only [p.den_floor]
  have τ : (t:ℝ)+3/2≠0 := ne_of_gt (by positivity)
  rw [show countMass μ C (C t) t/((t:ℝ)+3/2)+ell*(countMass ν G (G t) t/((t:ℝ)+3/2))=
     (countMass μ C (C t) t+ell*countMass ν G (G t) t)/((t:ℝ)+3/2) by ring] at H
  have E := (div_eq_iff den).mp H
  change Cmean B w (t+1)=_
  unfold Cmean;rw [mass]
  dsimp only [Shell.den] at E
  field_simp [τ] at E
  have pos : 0<(t:ℝ)+3/2 := by positivity
  apply (mul_right_cancel₀ τ)
  nlinarith only [E]

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
variable {k : ℕ} {F : Model k} {I : Type} [Fintype I]
variable {p : Shell (centerSpace F)} {B : BulkFrame I p} {D : MainData F B} {a : Anchor p} {w : Full p}

noncomputable def Ccenter (a : Anchor p) (w : Full p) (t : ℕ) := if t≤p.win.time then w.z t else a.shift w
lemma Matched.center_orbit (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) :
    w.z t=orbit B.env (B.slice w) t := by
  rw [z.bulk];change orbit B.env (B.slice w) (clamp p.win.time t).val=_
  rw [clamp_val ht]

lemma Matched.center_initial (z : Matched D a w) : Ccenter a w 0=0 := by
  simp only [Ccenter,Nat.zero_le,ite_true,z.center_orbit 0 (Nat.zero_le _)]
  rfl

lemma Matched.center_succ (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) :
    Ccenter a w (t+1)=regular B.f B.y B.env.q (trueMean w.signals t) (w.S t) (w.G B.ρ t)
      (p.h*B.ρ*(p.win.νG/2)) w.gate.2.out (w.z t) := by
  by_cases H : t<p.win.time
  · rw [Ccenter,ite_eq_left (show t+1≤p.win.time by omega),z.center_orbit _ (by omega)]
    change advance B.env (B.slice w t) (orbit B.env (B.slice w) t)=_
    rw [←z.center_orbit t ht]
    have C : clampOrd p t=t := min_eq_left (by omega)
    change regular B.f B.y B.env.q (trueMean w.signals (clampOrd p t)) (w.S (clampOrd p t)) (w.G B.ρ (clampOrd p t)) _ _ _=_
    rw [C];rfl
  · obtain rfl : t=p.win.time := by omega
    rw [Ccenter,ite_eq_right (by omega)]
    have h := vector_exact (a.shift w) (B.endCenter w) (0:centerSpace F) (b:=B.cross w)
      (show B.cross w≠0 by have p₀:=p.toBurnEnv.hp;linarith only [B.cross_bounds w,p₀])
    rw [add_zero] at h
    change a.shift w=B.endCenter w+B.cross w • w.gate.2.out
    rw [z.vector];exact h.symm

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
variable {k : ℕ} {F : Model k} {I : Type} [Fintype I]
variable {p : Shell (centerSpace F)} {B : BulkFrame I p} {D : MainData F B} {a : Anchor p} {w : Full p}

noncomputable def physicalSeed (p : Shell (centerSpace F)) (M : ℝ) (U : Bool→ℝ) (X : Bool×Bool→ℝ)
    (θ : Bool×Bool→ℝ) (ξ : ℝ) := ξ+M/(8*p.g₀)+(∑ j,U j)/(128*p.g)+2*∑ i,θ i*X i

lemma Matched.seed_read (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) :
    massNow w.signals t=Real.sigmoid (-(physicalSeed p (Cmean B w t) (Cslow B w t) (w.sl t) w.shape (Cseed w t))) := by
  rw [(mass_rec w.signals t).2.2]
  congr 2
  have h₀ := (p.gp.trans_le p.frame.1).ne'
  have m := (z.axes_match t ht).1
  have u := (z.axes_match t ht).2
  unfold physicalSeed Cmean Cslow Cseed
  simp_rw [←m,←u]
  unfold Bias slopeVal seedBase seedSlope slotCoeff Full.S
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  change _=_
  field_simp [h₀,p.gp.ne']
  dsimp only [Full.signals]
  ring

lemma seed_succ (w : Full p) (t : ℕ) : Cseed w (t+1)=Cseed w t+p.h*p.ν*massNow w.signals t/4 := by
  unfold Cseed;rw [(mass_rec w.signals t).2.1];ring

lemma Matched.initial (z : Matched D a w) :
    Cmean B w 0=p.h*(p.ν*p.g₀/16+p.g₀^2*(p.win.μ+w.gate.1.out*p.win.νG)) ∧
    (∀ j,Cslow B w 0 j=p.h*(p.g*p.ν+(16*p.g)^2*(4*B.mover))) ∧
    Cseed w 0=p.h*p.ν/8 ∧
    ∀ j b,w.sl 0 (j,b)=p.h*(B.mover/2+p.ν*w.shape (j,b)/4) := by
  have m := (mass_rec w.signals 0).1
  refine ⟨?_,?_,?_,?_⟩
  · simp [Cmean,m,Cloud.axisValue,integral,initialMean]
  · intro j;simp [Cslow,m,Cloud.slotValue,integral,initialSlot,Full.S]
  · simp [Cseed,m]
  · intro j b
    have h : w.shape (j,b)=B.feature w j b := by unfold Full.shape;rw [z.entry];rfl
    rw [h];exact (B.feature_box w j b).2.symm

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

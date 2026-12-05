import LongTails.Proofs.SeparableLogisticExtremeMargin.BoundaryFeedback
import LongTails.Proofs.SeparableLogisticExtremeMargin.BurnPhase
import LongTails.Proofs.SeparableLogisticExtremeMargin.BurnSources
import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdShapeEntry

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

structure Region (E : Type*) [MetricSpace E] where
  domain : Set E
  closed : IsClosed domain
  existsPt : domain.Nonempty

def Sample {E : Type*} [MetricSpace E] (b : Region E) := ↥b.domain
instance {E : Type*} [MetricSpace E] (b : Region E) : MetricSpace (Sample b) := inferInstanceAs (MetricSpace b.domain)
instance {E : Type*} [MetricSpace E] (b : Region E) [CompleteSpace E] : CompleteSpace (Sample b) := b.closed.completeSpace_coe
instance {E : Type*} [MetricSpace E] (b : Region E) : Nonempty (Sample b) := Set.Nonempty.to_subtype b.existsPt

noncomputable def interval (a b : ℝ) (hab : a≤b) : Region ℝ := ⟨Set.Icc a b,isClosed_Icc,⟨a,le_rfl,hab⟩⟩
noncomputable def disk (E : Type*) [NormedAddCommGroup E] (r : ℝ) (hr : 0≤r) : Region E :=
  ⟨Metric.closedBall 0 r,Metric.isClosed_closedBall,⟨0,by simpa only [Metric.mem_closedBall,dist_self]⟩⟩

inductive Mode where | regular | cold | entry
noncomputable def clockRegion (h B : ℝ) (m : Mode) (hp : 1024≤h) (hb : B∈Set.Icc (1/2048:ℝ) (1/512)) : Region (Bool→ℝ) := by
  let P := h*B
  have ph : 0≤h := by linarith only [hp]
  have pp : 0≤P := mul_nonneg ph (by linarith only [hb.1])
  let cap : Set (Bool→ℝ) := {x|∀ b,|x b|≤h/256}
  have hc : IsClosed cap := by simpa only [cap,Set.ofPred_forall] using isClosed_iInter (f:=fun b : Bool => {x : Bool→ℝ| |x b|≤h/256}) (fun b => isClosed_le ((continuous_apply b).abs) continuous_const)
  cases m
  case regular =>
    let s : Set (Bool→ℝ) := {x| |x true+x false-P|≤P/32}
    have hs : IsClosed s := isClosed_le (((continuous_apply true).add (continuous_apply false)).sub continuous_const).abs continuous_const
    refine ⟨cap∩s,hc.inter hs,⟨fun _ => P/2,?_,?_⟩⟩
    · intro b
      rw [abs_of_nonneg (by positivity : 0≤P/2)]
      dsimp only [P];nlinarith only [mul_le_mul_of_nonneg_left hb.2 ph,ph]
    · change |P/2+P/2-P|≤P/32
      rw [show P/2+P/2-P=0 by ring,abs_zero];positivity
  case cold =>
    let r : Set (Bool→ℝ) := {x|∀ b,|x b|≤1}
    have hr : IsClosed r := by simpa only [r,Set.ofPred_forall] using isClosed_iInter (f:=fun b : Bool => {x : Bool→ℝ| |x b|≤1}) (fun b => isClosed_le ((continuous_apply b).abs) continuous_const)
    exact ⟨r,hr,⟨0,fun _ => by simp⟩⟩
  case entry =>
    let r : Set (Bool→ℝ) := {x|∀ b,|x b|≤1/4}
    have hr : IsClosed r := by simpa only [r,Set.ofPred_forall] using isClosed_iInter (f:=fun b : Bool => {x : Bool→ℝ| |x b|≤1/4}) (fun b => isClosed_le ((continuous_apply b).abs) continuous_const)
    exact ⟨r,hr,⟨0,fun _ => by simp⟩⟩

noncomputable def stage (T t : ℕ) (j : Bool) := if t≤T then if t=T ∧ j=false then Mode.cold else .regular else .entry

structure Shell (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] extends BurnEnv where
  win : Window toBurnEnv
  Tm : ℕ
  B : ℝ
  κ : ℝ
  κpos : 0≤κ
  Bbox : B∈Set.Icc (1/2048:ℝ) (1/512)
  entryRoom : win.Q+33≤h/2^20

noncomputable def Shell.top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Shell E) :=
  disk (Fin (p.Tm+1)→Channel E) (1/p.h^100) (by positivity [show 0<p.h by linarith only [p.toBurnEnv.hp]])
noncomputable def Shell.bulk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Shell E) :=
  disk E (Real.exp (-(p.h*p.B/16))) (Real.exp_pos _).le
noncomputable def Shell.gate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Shell E) := disk E p.κ p.κpos
noncomputable def Shell.slots {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Shell E) (j : Bool) (t : Fin (p.win.time+2)) :=
  clockRegion p.h p.B (stage p.win.time t.val j) p.toBurnEnv.hp p.Bbox

abbrev CoreBox (p : Shell E) := Sample p.top × (Fin (p.win.time+1)→Sample p.bulk)
abbrev GateBox (p : Shell E) := Sample (interval 2 4 (by norm_num)) × Sample p.gate
abbrev AxisBox (p : Shell E) := (Fin (p.win.time+1)→Sample (interval (1/256) 3 (by norm_num))) ×
  (Fin (p.win.time+1)→Bool→Sample (interval (1/128) 8 (by norm_num)))
abbrev FastBox (p : Shell E) := ∀ j : Bool,∀ t : Fin (p.win.time+2),Sample (p.slots j t)
abbrev EntryBox (p : Shell E) := (Bool→Bool→Sample (interval (-(1/6)) (1/6) (by norm_num))) ×
  (Bool→Sample (interval (p.win.Q+33) (p.h/2^20) p.entryRoom)) × Sample (interval 0 1 (by norm_num))

structure Layer where
  carrier : Type
  metric : MetricSpace carrier
  complete : @CompleteSpace carrier metric.toUniformSpace
  inhabited : Nonempty carrier

def layer (X : Type) [m : MetricSpace X] [c : CompleteSpace X] [n : Nonempty X] : Layer := ⟨X,m,c,n⟩
noncomputable def Shell.layers (p : Shell E) : Fin 5→Layer := ![layer (CoreBox p),layer (GateBox p),layer (AxisBox p),layer (FastBox p),layer (EntryBox p)]
abbrev Blocks (p : Shell E) (i : Fin 5) := (p.layers i).carrier
noncomputable instance (p : Shell E) (i : Fin 5) : MetricSpace (Blocks p i) := (p.layers i).metric
instance (p : Shell E) (i : Fin 5) : CompleteSpace (Blocks p i) := (p.layers i).complete
instance (p : Shell E) (i : Fin 5) : Nonempty (Blocks p i) := (p.layers i).inhabited

abbrev Full (p : Shell E) := ∀ i,Blocks p i

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration

def Sample.out {X : Type*} [MetricSpace X] {s : Region X} (v : Sample s) : X := (show s.domain from v).val
lemma Sample.spec {X : Type*} [MetricSpace X] {s : Region X} (v : Sample s) : v.out∈s.domain := (show s.domain from v).property
lemma Sample.distance {X : Type*} [MetricSpace X] {s : Region X} (a b : Sample s) : dist a.out b.out=dist a b := rfl

def clamp (u t : ℕ) : Fin (u+1) := ⟨min t u,by omega⟩
lemma clamp_val {u t : ℕ} (h : t≤u) : (clamp u t).val=t := min_eq_left h

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : Shell E}

noncomputable def Full.core (w : Full p) : CoreBox p := w 0
noncomputable def Full.gate (w : Full p) : GateBox p := w 1
noncomputable def Full.axes (w : Full p) : AxisBox p := w 2
noncomputable def Full.fast (w : Full p) : FastBox p := w 3
noncomputable def Full.entry (w : Full p) : EntryBox p := w 4
noncomputable def Full.sl (w : Full p) (t : ℕ) (i : Bool×Bool) := (w.fast i.1 (clamp (p.win.time+1) t)).out i.2
noncomputable def Full.z (w : Full p) (t : ℕ) := (w.core.2 (clamp p.win.time t)).out
noncomputable def Full.shape (w : Full p) (i : Bool×Bool) := (w.entry.1 i.1 i.2).out

lemma clock_cap {h B : ℝ} {m : Mode} {hp : 1024≤h} {hb : B∈Set.Icc (1/2048:ℝ) (1/512)}
    (s : Sample (clockRegion h B m hp hb)) (b : Bool) : |s.out b|≤h/256 := by
  have v := s.spec
  cases m
  case regular => exact v.1 b
  case cold =>
    have q : |s.out b|≤1 := v b
    linarith only [q,hp]
  case entry =>
    have q : |s.out b|≤1/4 := v b
    linarith only [q,hp]

omit [CompleteSpace E] in
lemma Shell.scale_pos (p : Shell E) (t : ℕ) : 0≤axisScale p.h p.g t := by
  unfold axisScale
  positivity [p.gp,show 0<p.h by linarith only [p.toBurnEnv.hp]]

noncomputable def Full.signals (w : Full p) : BurnSignal p.toBurnEnv where
  A t := axisScale p.h p.g t*(w.axes.1 (clamp p.win.time t)).out
  U t j := axisScale p.h p.g t*(w.axes.2 (clamp p.win.time t) j).out
  X := w.sl
  v := w.shape
  Apos t := by
    have h : 1/256≤(w.axes.1 (clamp p.win.time t)).out := (w.axes.1 (clamp p.win.time t)).spec.1
    nlinarith only [mul_le_mul_of_nonneg_left h (p.scale_pos t)]
  Upos t j := by
    have h : 1/128≤(w.axes.2 (clamp p.win.time t) j).out := (w.axes.2 (clamp p.win.time t) j).spec.1
    exact mul_nonneg (p.scale_pos t) (by linarith only [h])
  Xcap t j := clock_cap _ _
  vcap j := abs_le.mpr (w.entry.1 j.1 j.2).spec

lemma Full.signalBounds (w : Full p) (t : ℕ) : w.signals.A t≤3*axisScale p.h p.g t ∧
    ∀ j,w.signals.U t j∈Set.Icc (axisScale p.h p.g t/128) (8*axisScale p.h p.g t) := by
  have a : (w.axes.1 (clamp p.win.time t)).out≤3 := (w.axes.1 (clamp p.win.time t)).spec.2
  constructor
  · change _*(w.axes.1 (clamp p.win.time t)).out≤_
    simpa only [mul_comm (axisScale ..)] using mul_le_mul_of_nonneg_left a (p.scale_pos t)
  · intro j
    have u : (w.axes.2 (clamp p.win.time t) j).out∈Set.Icc (1/128:ℝ) 8 := (w.axes.2 (clamp p.win.time t) j).spec
    change (axisScale p.h p.g t*(w.axes.2 (clamp p.win.time t) j).out)∈_
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left u.1 (p.scale_pos t),mul_le_mul_of_nonneg_left u.2 (p.scale_pos t)]

lemma Full.z_bound (w : Full p) (t : ℕ) : ‖w.z t‖≤Real.exp (-(p.h*p.B/16)) := by
  have z := (w.core.2 (clamp p.win.time t)).spec
  simpa only [Full.z,Shell.bulk,disk,Metric.mem_closedBall,dist_zero_right] using z

lemma Full.slot_sum (w : Full p) (t : ℕ) (ht : t≤p.win.time) (j : Bool) :
    (t=p.win.time ∧ j=false → |w.sl t (j,true)+w.sl t (j,false)|≤2) ∧
    (¬(t=p.win.time ∧ j=false) → |w.sl t (j,true)+w.sl t (j,false)-p.h*p.B|≤p.h*p.B/32) := by
  let s := w.fast j (clamp (p.win.time+1) t)
  have h := s.spec
  have v : (clamp (p.win.time+1) t).val=t := clamp_val (by omega)
  change s.out∈(clockRegion p.h p.B (stage p.win.time (clamp (p.win.time+1) t).val j) _ _).domain at h
  simp only [stage,v,ht,ite_true] at h
  constructor
  · intro cold
    simp only [cold] at h
    exact (abs_add_le ..).trans (add_le_add (h true) (h false)) |>.trans (by norm_num)
  · intro hot
    simp only [hot,ite_false] at h
    exact h.2

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : Shell E}

noncomputable def liftFactor (p : Shell E) := (p.g₀/p.g)^2
noncomputable def initialMean (p : Shell E) (l : ℝ) := p.h*(p.ν*p.g₀/16+p.g₀^2*(p.win.μ+l*p.win.νG))
noncomputable def initialSlot (p : Shell E) (P x y : ℝ) := p.h*(p.g*p.ν+(16*p.g)^2*(4*P))-4*(16*p.g)^2*(x+y)
noncomputable def meanDrive (p : Shell E) (l : ℝ) (r : Read) := liftFactor p*(N p.win.μ r.1+l*N p.win.νG r.2)

omit [CompleteSpace E] in
lemma Shell.factor (p : Shell E) : liftFactor p∈Set.Icc (1:ℝ) 4 := by
  have a : 1≤p.g₀/p.g := (one_le_div p.gp).mpr p.frame.1
  have b : p.g₀/p.g≤2 := (div_le_iff₀ p.gp).mpr p.frame.2
  exact ⟨by unfold liftFactor;nlinarith only [a,sq_nonneg (p.g₀/p.g-1)],(pow_le_pow_left₀ (by linarith only [a]) b 2).trans (by norm_num)⟩

lemma mass_cap (f : Bool→Bool→ℝ) (μ : ℝ) (hμ : 0≤μ) (cap : ∀ j b,f j b≤1) : N μ f≤2*μ := by
  unfold N
  simp only [Fintype.sum_bool]
  nlinarith only [mul_le_mul_of_nonneg_left (cap true true) hμ,mul_le_mul_of_nonneg_left (cap true false) hμ,
    mul_le_mul_of_nonneg_left (cap false true) hμ,mul_le_mul_of_nonneg_left (cap false false) hμ]

omit [CompleteSpace E] in
lemma drive_box (p : Shell E) (ell : ℝ) (r : Read) (j : Bool→Bool) (hl : ell∈Set.Icc (2:ℝ) 4)
    (near : close r (proxy j) (1/8192)) (present : j true=true)
    (ac : ∀ a b,r.1 a b≤1) (ga : ∀ a b,r.2 a b≤1) : meanDrive p ell r∈Set.Icc (1/256:ℝ) 3 := by
  have a := (integral_bounds r j p.win.μbox p.win.νbox hl near present).1.1
  have m := mass_cap r.1 p.win.μ (by linarith only [p.win.μbox.1]) ac
  have v := mass_cap r.2 p.win.νG (by linarith only [p.win.νbox.1]) ga
  have g : ell*N p.win.νG r.2≤1/4 := by
    have u := mul_le_mul_of_nonneg_left (v.trans (by linarith only [p.win.νbox.2] : 2*p.win.νG≤1/16)) (by linarith only [hl.1] : 0≤ell)
    nlinarith only [u,hl.2]
  have sum : N p.win.μ r.1+ell*N p.win.νG r.2≤3/4 := by linarith only [g,m,p.win.μbox.2]
  unfold meanDrive
  exact ⟨(show (1/256:ℝ)≤1*(1/128) by norm_num).trans (mul_le_mul p.factor.1 a (by norm_num) (by linarith only [p.factor.1])),
    (mul_le_mul p.factor.2 sum (by linarith only [a]) (by norm_num)).trans (by norm_num)⟩

omit [CompleteSpace E] in
lemma mean_initial (p : Shell E) (l : ℝ) (hl : l∈Set.Icc (2:ℝ) 4) :
    initialMean p l∈Set.Icc ((1/256)*(p.h*p.g)) (3*(p.h*p.g)) := by
  have h0 : 0≤p.h := by linarith only [p.toBurnEnv.hp]
  have g0 := p.gp.trans_le p.frame.1
  have nu : 0≤p.ν := by linarith only [p.νbox.1]
  have cap : 0≤p.win.μ+l*p.win.νG := by positivity [show 0≤l by linarith only [hl.1],show 0≤p.win.μ by linarith only [p.win.μbox.1],show 0≤p.win.νG by linarith only [p.win.νbox.1]]
  have u : p.win.μ+l*p.win.νG≤1 := by nlinarith only [p.win.μbox.2,mul_le_mul hl.2 p.win.νbox.2 (by linarith only [p.win.νbox.1] : 0≤p.win.νG) (by norm_num : (0:ℝ)≤4)]
  have aa := mul_le_mul p.νbox.1 p.frame.1 p.gp.le nu
  have bb := mul_le_mul p.νbox.2 p.frame.2 g0.le (by norm_num)
  have cc := mul_le_mul_of_nonneg_left u (sq_nonneg p.g₀)
  have gg := pow_le_pow_left₀ g0.le p.frame.2 2
  have gm := mul_le_mul_of_nonneg_right p.gmax p.gp.le
  have lo : (1/256)*p.g≤p.ν*p.g₀/16+p.g₀^2*(p.win.μ+l*p.win.νG) := by nlinarith only [aa,p.gp,mul_nonneg (sq_nonneg p.g₀) cap]
  have hi : p.ν*p.g₀/16+p.g₀^2*(p.win.μ+l*p.win.νG)≤3*p.g := by nlinarith only [bb,cc,gg,gm,p.gp]
  constructor <;> unfold initialMean <;> nlinarith only [mul_le_mul_of_nonneg_left lo h0,mul_le_mul_of_nonneg_left hi h0]

omit [CompleteSpace E] in
lemma slot_initial (p : Shell E) {P x y : ℝ} (hp : P∈Set.Icc (0:ℝ) (1/16)) (xcap : |x|≤p.h/256) (ycap : |y|≤p.h/256) :
    initialSlot p P x y∈Set.Icc ((1/128)*(p.h*p.g)) (8*(p.h*p.g)) := by
  have h0 : 0≤p.h := by linarith only [p.toBurnEnv.hp]
  have g0 := p.gp.le
  have hg := mul_nonneg h0 g0
  have g2 := sq_nonneg p.g
  have dx := abs_le.mp xcap
  have dy := abs_le.mp ycap
  have lo : -(p.h/128)≤x+y := by linarith only [dx.1,dy.1]
  have hi : x+y≤p.h/128 := by linarith only [dx.2,dy.2]
  have gsmall := mul_le_mul_of_nonneg_right (tiny_env p.toBurnEnv).2.2 hg
  have u := mul_le_mul_of_nonneg_left hp.2 (mul_nonneg h0 g2)
  have n := mul_le_mul_of_nonneg_left p.νbox.2 hg
  have l := mul_le_mul_of_nonneg_left p.νbox.1 hg
  constructor <;> unfold initialSlot <;> nlinarith only [gsmall,u,n,l,mul_le_mul_of_nonneg_left lo g2,
    mul_le_mul_of_nonneg_left hi g2,mul_nonneg (mul_nonneg h0 g2) hp.1,hg]

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : Shell E}

lemma coordinates (w v : Full p) (t : ℕ) :
    (|w.signals.A t-v.signals.A t|≤dist (w 2) (v 2)*axisScale p.h p.g t) ∧
    (∀ j,|w.signals.U t j-v.signals.U t j|≤dist (w 2) (v 2)*axisScale p.h p.g t) ∧
    (∀ i,|w.sl t i-v.sl t i|≤dist (w 3) (v 3)) ∧ (∀ i,|w.shape i-v.shape i|≤dist (w 4) (v 4)) ∧
    ‖w.z t-v.z t‖≤dist (w 0) (v 0) := by
  let j := clamp p.win.time t
  let m := clamp (p.win.time+1) t
  have af : dist w.axes.1 v.axes.1≤dist (w 2) (v 2) := le_max_left ..
  have uf : dist w.axes.2 v.axes.2≤dist (w 2) (v 2) := le_max_right ..
  have sf : dist w.entry.1 v.entry.1≤dist (w 4) (v 4) := le_max_left ..
  have zf : dist w.core.2 v.core.2≤dist (w 0) (v 0) := le_max_right ..
  have ad := (dist_le_pi_dist w.axes.1 v.axes.1 j).trans af
  have ud (i) := (dist_le_pi_dist (w.axes.2 j) (v.axes.2 j) i).trans ((dist_le_pi_dist w.axes.2 v.axes.2 j).trans uf)
  have xd (a b) := (dist_le_pi_dist (w.fast a m).out (v.fast a m).out b).trans ((dist_le_pi_dist (w.fast a) (v.fast a) m).trans (dist_le_pi_dist w.fast v.fast a))
  have sd (a b) := (dist_le_pi_dist (w.entry.1 a) (v.entry.1 a) b).trans ((dist_le_pi_dist w.entry.1 v.entry.1 a).trans sf)
  have zd := (dist_le_pi_dist w.core.2 v.core.2 j).trans zf
  have one (x y : ℝ) {K : ℝ} (b : dist x y≤K) : |axisScale p.h p.g t*x-axisScale p.h p.g t*y|≤K*axisScale p.h p.g t := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (p.scale_pos t),mul_comm K]
    exact mul_le_mul_of_nonneg_left b (p.scale_pos t)
  refine ⟨one _ _ ad,fun i => one _ _ (ud i),fun i => xd i.1 i.2,fun i => sd i.1 i.2,?_⟩
  rw [←dist_eq_norm]
  exact zd

lemma signal_distance (w v : Full p) (t : ℕ) (ht : t≤p.win.time+1) :
    |trueMean w.signals t-trueMean v.signals t|≤dist (w 2) (v 2)*axisScale p.h p.g t+8*dist w v/p.h^3900 ∧
    ∀ j,|trueSlow w.signals j t-trueSlow v.signals j t|≤dist (w 2) (v 2)*axisScale p.h p.g t+8*dist w v/p.h^3900 := by
  let K := dist w v
  have b (s : ℕ) := coordinates w v s
  have ax (s : ℕ) := mul_le_mul_of_nonneg_right (dist_le_pi_dist w v 2) (p.scale_pos s)
  obtain ⟨A,U⟩ := compare_signals w.signals v.signals t dist_nonneg (p.win.unit_bounds.1 t ht).2
    (fun j _ => (b j).1.trans (ax j)) (fun j _ i => ((b j).2.1 i).trans (ax j))
    (fun j _ i => ((b j).2.2.1 i).trans (dist_le_pi_dist w v 3)) (fun i => ((b t).2.2.2.1 i).trans (dist_le_pi_dist w v 4))
  exact ⟨A.trans (add_le_add_left (b t).1 _),fun j => (U j).trans (add_le_add_left ((b t).2.1 j) _)⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : Shell E}

noncomputable def live (p : Shell E) (t : ℕ) (j : Bool) := decide (t≠p.win.time ∨ j=true)
noncomputable def P (p : Shell E) := p.h*p.B
noncomputable def Full.S (w : Full p) (t : ℕ) (j : Bool) := w.sl t (j,true)+w.sl t (j,false)
noncomputable def Full.G (w : Full p) (ρ : ℝ) (t : ℕ) :=
  gateBase w.gate.1.out ρ (trueMean w.signals t) w.gate.2.out (w.z t)

omit [CompleteSpace E] in
lemma Shell.thermal (p : Shell E) : p.h/2048≤P p ∧ P p≤p.h ∧ 256≤P p ∧ p.win.Q≤P p/256 ∧
    262144*Real.log p.h≤P p := by
  have h0 : 0≤p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have lo := mul_le_mul_of_nonneg_left p.Bbox.1 h0
  have hi := mul_le_mul_of_nonneg_left p.Bbox.2 h0
  have big : (2:ℝ)^30≤p.h := (pow_le_pow_right₀ (by norm_num) (by norm_num : 30≤16384)).trans p.hlarge
  have q₀ := p.win.positive.1
  have q₁ := p.win.reserve
  have q₂ := p.win.cap
  have log := LongTails.Proofs.SeparableLogisticExtremeMargin.SeedAxes.log_room p.hlarge
  unfold P
  constructor <;> try linarith only [lo]
  refine ⟨by linarith only [hi,h0],by linarith only [lo,big],by linarith only [lo,q₀,q₁,q₂],?_⟩
  linarith only [lo,log,Real.log_nonneg h1]

lemma Full.burnRange (w : Full p) (t : ℕ) (ht : t≤p.win.time+1) :
    trueMean w.signals t∈Set.Icc (0:ℝ) (P p/256) ∧
    (∀ j,trueSlow w.signals j t∈Set.Icc (p.h*(16*p.g)^2) (p.h/2^22)) ∧
    (p.win.time≤t → p.win.Q+35≤trueMean w.signals t ∧ ∀ j,p.win.Q+35≤trueSlow w.signals j t) :=
  LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration.BurnSignal.range p.win w.signals t ht p.thermal.1 (w.signalBounds t).1 (w.signalBounds t).2

lemma Full.z_small (w : Full p) (t : ℕ) : ‖w.z t‖≤1 := (w.z_bound t).trans <| Real.exp_le_one_iff.mpr (by
  change -(P p/16)≤0
  linarith only [p.thermal.2.2.1])
lemma Full.gateSize (w : Full p) (small : p.κ≤1) : ‖w.gate.2.out‖≤1 := by
  have h := w.gate.2.spec
  exact (show ‖w.gate.2.out‖≤p.κ by simpa only [Shell.gate,disk,Metric.mem_closedBall,dist_zero_right] using h).trans small

noncomputable def Full.phase (w : Full p) (ρ : ℝ) (ratio : 1/2≤ρ) (small : p.κ≤1) (t : ℕ) (ht : t≤p.win.time) :
    Phase (P p) p.win.Q (live p t) := by
  let A := trueMean w.signals t
  obtain ⟨ar,_,lo⟩ := w.burnRange t (by omega)
  have aabs : |A|≤P p/256 := by dsimp only [A];rw [abs_of_nonneg ar.1];exact ar.2
  have ell : w.gate.1.out∈Set.Icc (2:ℝ) 4 := w.gate.1.spec
  have gate (j) := gate_base w.gate.1.out ρ A w.gate.2.out (w.z t) ell ratio (w.z_small t) (w.gateSize small) p.thermal.2.2.1 aabs j
  refine ⟨A,w.S t,w.G ρ t,aabs,fun j => (gate j).1,?_,?_⟩
  · intro j hot
    apply (w.slot_sum t ht j).2
    rintro ⟨atEnd,atFalse⟩
    simp [live,atEnd,atFalse] at hot
  · intro j cold
    have a : t=p.win.time ∧ j=false := by
      cases j <;> simp_all [live]
    have low := (lo a.1.ge).1
    have g := (gate j).2 ar.1
    exact ⟨(w.slot_sum t ht j).1 a,by linarith only [low],by dsimp only [Full.G];linarith only [g,low,p.win.positive.1]⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}

noncomputable def Full.vals (w : Full p) (ρ : ℝ) (f : I→ℝ) (y : I→E) (t : ℕ) :=
  reads f y (trueMean w.signals t) (w.S t) (w.G ρ t) (w.z t)

omit [CompleteSpace E] in
lemma Shell.cold_gain (p : Shell E) : Real.exp (-p.win.Q)≤1/p.h^2000 := by
  have hp : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have u := Real.exp_le_exp.mpr p.win.cold
  rw [show (2000:ℝ)=(2000:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hp] at u
  rw [Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (pow_pos hp _) u

lemma Full.ideal (w : Full p) (ρ : ℝ) (f : I→ℝ) (y : I→E) (ratio : 1/2≤ρ) (cap : p.κ≤1)
    (hp : ∀ i,0≤f i) (hs : ∑ i,f i=1) (unit : ∀ i,‖y i‖≤1) (t : ℕ) (ht : t≤p.win.time) :
    close (w.vals ρ f y t) (proxy (live p t)) (1/p.h^2000) := by
  let q := w.phase ρ ratio cap t ht
  have r := readings q f y (w.z t) p.thermal.2.2.1 p.thermal.2.2.2.1 (w.z_small t) unit hp hs
  intro j b
  exact ⟨((r j b).1.trans p.cold_gain),((r j b).2.trans p.cold_gain)⟩

lemma Full.read_distance (w v : Full p) (ρ : ℝ) (f : I→ℝ) (y : I→E) (ratio : 1/2≤ρ) (cap : p.κ≤1)
    (fn : ∀ i,0≤f i) (fs : ∑ i,f i=1) (unit : ∀ i,‖y i‖≤1) (t : ℕ) (ht : t≤p.win.time) :
    close (w.vals ρ f y t) (v.vals ρ f y t) (dist w v/p.h^300) := by
  let k := dist w v
  have hk : 0≤k := dist_nonneg
  have ph : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have a := (signal_distance w v t (by omega)).1
  have g := coordinates w v t
  have atmost := (p.win.unit_bounds.1 t (by omega)).1
  have sc : axisScale p.h p.g t≤p.h := by linarith only [atmost,p.win.cap,p.toBurnEnv.hp]
  have ax : |trueMean w.signals t-trueMean v.signals t|≤2*p.h*k := by
    apply a.trans
    have b := mul_le_mul (dist_le_pi_dist w v 2) sc (p.scale_pos t) hk
    have c := div_le_self (show 0≤8*dist w v by positivity) (one_le_pow₀ h1 (n:=3900))
    nlinarith only [b,c,mul_le_mul_of_nonneg_right p.toBurnEnv.hp hk,hk]
  have sk : k≤2*p.h*k := by nlinarith only [mul_le_mul_of_nonneg_right p.toBurnEnv.hp hk,hk]
  have z : ‖w.z t-v.z t‖≤k := g.2.2.2.2.trans (dist_le_pi_dist w v 0)
  have su (j) : |w.S t j-v.S t j|≤2*p.h*k := by
    rw [show w.S t j-v.S t j=(w.sl t (j,true)-v.sl t (j,true))+(w.sl t (j,false)-v.sl t (j,false)) by unfold Full.S;ring]
    apply (abs_add_le ..).trans
    have a := (g.2.2.1 (j,true)).trans (dist_le_pi_dist w v 3)
    have b := (g.2.2.1 (j,false)).trans (dist_le_pi_dist w v 3)
    nlinarith only [a,b,mul_le_mul_of_nonneg_right p.toBurnEnv.hp hk,hk]
  have ell : w.gate.1.out∈Set.Icc (2:ℝ) 4 := w.gate.1.spec
  have dl : dist w.gate.1.out v.gate.1.out≤dist (w 1) (v 1) := le_max_left ..
  have dv : dist w.gate.2.out v.gate.2.out≤dist (w 1) (v 1) := le_max_right ..
  have dvt : ‖w.gate.2.out-v.gate.2.out‖≤2*p.h*k := by rw [←dist_eq_norm];exact (dv.trans (dist_le_pi_dist w v 1)).trans sk
  have am := (v.burnRange t (by omega)).1
  have ar : |trueMean v.signals t|≤p.h := by rw [abs_of_nonneg am.1];linarith only [am.2,p.thermal.2.1,ph]
  have dgate (j) := gate_base_lip w.gate.2.out v.gate.2.out (w.z t) (v.z t) (abs_le.mpr ⟨by linarith only [ell.1],ell.2⟩)
    ratio ar (w.gateSize cap) (v.z_small t) dvt (z.trans sk) ax ((dl.trans (dist_le_pi_dist w v 1)).trans sk) j
  let K := (8+p.h)*(2*p.h*k)
  have Kp : 2*p.h*k≤K := (le_mul_of_one_le_left (by positivity) (by linarith only [ph]))
  have r := readings_lip (w.phase ρ ratio cap t ht) (v.phase ρ ratio cap t ht) f y (w.z t) (v.z t)
    p.thermal.2.2.1 p.thermal.2.2.2.1 (w.z_small t) (v.z_small t) unit fn fs (ax.trans Kp)
    (fun j => (su j).trans Kp) dgate (z.trans (sk.trans Kp))
  have Kpos : 0≤K := (mul_nonneg (by linarith only [ph]) (by positivity))
  have small : 3*Real.exp (-p.win.Q)*K≤k/p.h^300 := by
    have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.cold_gain (by norm_num : (0:ℝ)≤3)) Kpos
    apply a.trans;unfold K
    rw [show p.h^2000=p.h^300*p.h^1697*p.h^3 by ring];field_simp
    have m := one_le_pow₀ h1 (n:=1697)
    have q : 6*(8+p.h)≤p.h^2 := by nlinarith only [sq_nonneg (p.h-8),p.toBurnEnv.hp]
    nlinarith only [mul_le_mul_of_nonneg_right q hk,mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num : 2≤1699)) hk]
  intro j b
  exact ⟨((r j b).1.trans small),((r j b).2.trans small)⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

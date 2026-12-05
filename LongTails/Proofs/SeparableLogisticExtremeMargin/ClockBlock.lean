import LongTails.Proofs.SeparableLogisticExtremeMargin.BoxFields
import LongTails.Proofs.SeparableLogisticExtremeMargin.BulkOrbit
import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdShapeEntry
import LongTails.Proofs.SeparableLogisticExtremeMargin.StaggerForward

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}
structure Cloud (I : Type) [Fintype I] (p : Shell E) where
  f : I→ℝ
  y : I→E
  ρ : ℝ
  mover : ℝ
  fpos : ∀ i,0≤f i
  fn : ∑ i,f i=1
  unit : ∀ i,‖y i‖≤1
  ratio : ρ∈Set.Icc (1/2:ℝ) 1
  mbox : mover∈Set.Icc (1/64:ℝ) (1/60)
  size : p.κ≤1
  baseline : p.B=B p.win.μ p.win.νG

noncomputable def Cloud.read (C : Cloud I p) (w : Full p) := w.vals C.ρ C.f C.y
noncomputable def Cloud.axisValue (C : Cloud I p) (w : Full p) :=
  integral p.h p.g (initialMean p w.gate.1.out) (fun t => meanDrive p w.gate.1.out (C.read w t))
noncomputable def Cloud.slotValue (C : Cloud I p) (w : Full p) (j : Bool) :=
  integral p.h p.g (initialSlot p C.mover (w.sl 0 (j,true)) (w.sl 0 (j,false))) (fun t => -2048*F p.win.μ p.win.νG (C.read w t) j)

lemma Cloud.cap (C : Cloud I p) (w : Full p) (t : ℕ) (j b : Bool) :
    (C.read w t).1 j b≤1 ∧ (C.read w t).2 j b≤1 := by
  refine ⟨?_,Real.sigmoid_le_one _⟩
  calc _ ≤ ∑ i,C.f i*1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.sigmoid_le_one _) (C.fpos i)
       _ = 1 := by simp [C.fn]

lemma close_le {r s : Read} {u v : ℝ} (h : close r s u) (b : u≤v) : close r s v :=
  fun j i => ⟨((h j i).1.trans b),((h j i).2.trans b)⟩

lemma Cloud.close (C : Cloud I p) (w : Full p) (t : ℕ) (ht : t≤p.win.time) :
    LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.close (C.read w t) (proxy (live p t)) (1/8192) := by
  have a := w.ideal C.ρ C.f C.y C.ratio.1 C.size C.fpos C.fn C.unit t ht
  have hp : (8192:ℝ)≤p.h := (show (8192:ℝ)=2^13 by norm_num).le.trans <| (pow_le_pow_right₀ (by norm_num) (by norm_num : 13≤16384)).trans p.hlarge
  have hi := pow_le_pow_right₀ (by linarith only [hp] : 1≤p.h) (show 1≤2000 by norm_num)
  exact close_le a (one_div_le_one_div_of_le (by norm_num) (hp.trans (by simpa only [pow_one] using hi)))

lemma Cloud.axis_inside (C : Cloud I p) (w : Full p) (t : ℕ) (ht : t≤p.win.time) :
    C.axisValue w t∈Set.Icc ((1/256)*axisScale p.h p.g t) (3*axisScale p.h p.g t) ∧
    ∀ j,C.slotValue w j t∈Set.Icc ((1/128)*axisScale p.h p.g t) (8*axisScale p.h p.g t) := by
  have H : 0≤p.h := by linarith only [p.toBurnEnv.hp]
  have ell := w.gate.1.spec
  have Pbox : C.mover∈Set.Icc (0:ℝ) (1/16) := ⟨by linarith only [C.mbox.1],by linarith only [C.mbox.2]⟩
  constructor
  · apply prefix_box H p.gp.le (by norm_num) (mean_initial p w.gate.1.out ell)
    intro i hi
    exact drive_box p _ _ (live p i) ell (C.close w i (by omega)) (by simp [live]) (fun j b => (C.cap w i j b).1) (fun j b => (C.cap w i j b).2)
  · intro j
    apply prefix_box H p.gp.le (by norm_num) (slot_initial p Pbox (w.signals.Xcap 0 (j,true)) (w.signals.Xcap 0 (j,false)))
    intro i hi
    have r := (integral_bounds (C.read w i) (live p i) p.win.μbox p.win.νbox ell (C.close w i (by omega)) (by simp [live])).2 j (by simp [live,show i≠p.win.time by omega])
    exact ⟨by linarith only [r.1],by linarith only [r.2]⟩

noncomputable def Cloud.axisBlock (C : Cloud I p) (w : Full p) : AxisBox p := by
  refine ⟨fun t => ⟨C.axisValue w t/axisScale p.h p.g t,?_⟩,fun t j => ⟨C.slotValue w j t/axisScale p.h p.g t,?_⟩⟩
  · have o := (C.axis_inside w t (by omega)).1
    have h := LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration.scale_pos (show 0<p.h by linarith only [p.toBurnEnv.hp]) p.gp t
    exact ⟨(le_div_iff₀ h).mpr o.1,(div_le_iff₀ h).mpr o.2⟩
  · have o := (C.axis_inside w t (by omega)).2 j
    have h := LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration.scale_pos (show 0<p.h by linarith only [p.toBurnEnv.hp]) p.gp t
    exact ⟨(le_div_iff₀ h).mpr o.1,(div_le_iff₀ h).mpr o.2⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}

omit [CompleteSpace E] in
lemma absorb (p : Shell E) {x : ℝ} (hx : 0≤x) {a b : ℕ} (ab : a<b) :
    2048*(x/p.h^b)≤x/p.h^a := by
  have hp : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have big : 2048≤p.h := (show (2048:ℝ)=2^11 by norm_num).le.trans <| (pow_le_pow_right₀ (by norm_num) (by norm_num : 11≤16384)).trans p.hlarge
  have diff := p.hlarge
  have e := (pow_le_pow_right₀ h1 (show 1≤b-a by omega))
  rw [pow_one] at e
  rw [show b=a+(b-a) by omega,pow_add];field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (big.trans e) hx]

lemma Cloud.initial_response (C : Cloud I p) (w v : Full p) :
    |initialMean p w.gate.1.out-initialMean p v.gate.1.out|≤dist (w 1) (v 1)*(p.h*p.g) ∧
    ∀ j,|initialSlot p C.mover (w.sl 0 (j,true)) (w.sl 0 (j,false))-initialSlot p C.mover (v.sl 0 (j,true)) (v.sl 0 (j,false))|≤
      (dist w v/p.h^200)*(p.h*p.g) := by
  have h0 : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have nu : 0≤p.win.νG := by linarith only [p.win.νbox.1]
  have dg : |w.gate.1.out-v.gate.1.out|≤dist (w 1) (v 1) := le_max_left ..
  have sq : p.g₀^2≤p.g := by nlinarith only [pow_le_pow_left₀ (p.gp.le.trans p.frame.1) p.frame.2 2,mul_le_mul_of_nonneg_right p.gmax p.gp.le,p.gp]
  constructor
  · rw [show initialMean p w.gate.1.out-initialMean p v.gate.1.out=(w.gate.1.out-v.gate.1.out)*(p.h*(p.g₀^2*p.win.νG)) by unfold initialMean;ring,
      abs_mul,abs_of_nonneg (mul_nonneg h0.le (mul_nonneg (sq_nonneg _) nu))]
    apply mul_le_mul dg _ (by positivity) dist_nonneg
    apply mul_le_mul_of_nonneg_left _ h0.le
    exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith only [p.win.νbox.2])).trans sq
  · intro j
    have a := coordinates w v 0
    have x := (a.2.2.1 (j,true)).trans (dist_le_pi_dist w v 3)
    have y := (a.2.2.1 (j,false)).trans (dist_le_pi_dist w v 3)
    have su := (abs_add_le ..).trans (add_le_add x y)
    rw [show initialSlot p C.mover (w.sl 0 (j,true)) (w.sl 0 (j,false))-initialSlot p C.mover (v.sl 0 (j,true)) (v.sl 0 (j,false))=
      -(1024*p.g^2)*((w.sl 0 (j,true)-v.sl 0 (j,true))+(w.sl 0 (j,false)-v.sl 0 (j,false))) by unfold initialSlot;ring,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤1024*p.g^2)]
    apply (mul_le_mul_of_nonneg_left su (by positivity)).trans
    have g := mul_le_mul_of_nonneg_right (tiny_env p.toBurnEnv).1 (dist_nonneg : 0≤dist w v)
    have p₀ := absorb p (x:=dist w v) dist_nonneg (show 200<4096 by norm_num)
    have hge := le_mul_of_one_le_left (div_nonneg (dist_nonneg : 0≤dist w v) (pow_nonneg h0.le 200)) h1
    have sm : 2048*(p.g*dist w v)≤p.h*(dist w v/p.h^200) := by
      rw [show (1/p.h^4096)*(dist w v)=(dist w v)/p.h^4096 by ring] at g
      exact (mul_le_mul_of_nonneg_left g (by norm_num)).trans (p₀.trans hge)
    nlinarith only [mul_le_mul_of_nonneg_left sm p.gp.le]

lemma Cloud.drift_response (C : Cloud I p) (w v : Full p) (t : ℕ) (ht : t≤p.win.time) :
    |meanDrive p w.gate.1.out (C.read w t)-meanDrive p v.gate.1.out (C.read v t)|≤
      4*dist (w 1) (v 1)+dist w v/p.h^200 ∧
    ∀ j,|-2048*F p.win.μ p.win.νG (C.read w t) j- -2048*F p.win.μ p.win.νG (C.read v t) j|≤dist w v/p.h^200 := by
  have raw := w.read_distance v C.ρ C.f C.y C.ratio.1 C.size C.fpos C.fn C.unit t ht
  obtain ⟨dc,dg,df⟩ := controls raw (show p.win.μ∈Set.Icc (0:ℝ) 1 by exact ⟨by linarith only [p.win.μbox.1],by linarith only [p.win.μbox.2]⟩)
    (show p.win.νG∈Set.Icc (0:ℝ) 1 by exact ⟨by linarith only [p.win.νbox.1],by linarith only [p.win.νbox.2]⟩)
  have nu : 0≤p.win.νG := by linarith only [p.win.νbox.1]
  have gcap := mass_cap (C.read v t).2 p.win.νG nu (fun j b => (C.cap v t j b).2)
  have nn : 0≤N p.win.νG (C.read v t).2 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sigmoid_nonneg _)
  have angle : |w.gate.1.out-v.gate.1.out|≤dist (w 1) (v 1) := le_max_left ..
  have hb := w.gate.1.spec
  have ell : |w.gate.1.out|≤4 := abs_le.mpr ⟨by linarith only [show (2:ℝ)≤w.gate.1.out from hb.1],hb.2⟩
  have term := mul_le_mul angle (show N p.win.νG (C.read v t).2≤1 by linarith only [gcap,p.win.νbox.2]) nn dist_nonneg
  have Δ := mul_le_mul ell dg (abs_nonneg _) (by norm_num)
  have sm := absorb p (x:=dist w v) dist_nonneg (show 200<300 by norm_num)
  have n0 : 0≤dist w v/p.h^300 := div_nonneg dist_nonneg (pow_nonneg (by linarith only [p.toBurnEnv.hp]) _)
  constructor
  · rw [show meanDrive p w.gate.1.out (C.read w t)-meanDrive p v.gate.1.out (C.read v t)=liftFactor p*((N p.win.μ (C.read w t).1-N p.win.μ (C.read v t).1)+
      w.gate.1.out*(N p.win.νG (C.read w t).2-N p.win.νG (C.read v t).2)+(w.gate.1.out-v.gate.1.out)*N p.win.νG (C.read v t).2) by unfold meanDrive;ring,abs_mul,abs_of_nonneg (by linarith only [p.factor.1])]
    apply (mul_le_mul_of_nonneg_right p.factor.2 (abs_nonneg _)).trans
    let X := N p.win.μ (C.read w t).1-N p.win.μ (C.read v t).1
    let Y := w.gate.1.out*(N p.win.νG (C.read w t).2-N p.win.νG (C.read v t).2)
    let Z := (w.gate.1.out-v.gate.1.out)*N p.win.νG (C.read v t).2
    have h := (abs_add_le (X+Y) Z).trans (add_le_add (abs_add_le X Y) (le_refl _))
    dsimp only [X,Y,Z] at h
    rw [abs_mul,abs_mul,abs_of_nonneg nn] at h
    simp only [Cloud.read] at h term ⊢
    nlinarith only [h,dc,Δ,term,sm,n0]
  · intro j
    rw [show -2048*F p.win.μ p.win.νG (C.read w t) j- -2048*F p.win.μ p.win.νG (C.read v t) j=
      -(2048:ℝ)*(F p.win.μ p.win.νG (C.read w t) j-F p.win.μ p.win.νG (C.read v t) j) by ring,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2048)]
    exact (mul_le_mul_of_nonneg_left (df j) (by norm_num)).trans sm

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}
lemma Cloud.axis_gain (C : Cloud I p) (w v : Full p) {A : ℝ} (ha : 0≤A) (gate : dist (w 1) (v 1)≤A) :
    dist (C.axisBlock w) (C.axisBlock v)≤p.h^8*A+dist w v/p.h^60 := by
  have hp : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  let δ := dist w v/p.h^200
  have dp : 0≤δ := div_nonneg dist_nonneg (pow_nonneg hp.le _)
  have m := C.initial_response w v
  have d (t) (ht : t≤p.win.time) := C.drift_response w v t ht
  have room := absorb p (x:=dist w v) dist_nonneg (show 60<200 by norm_num)
  have coef : (5:ℝ)≤p.h^8 := (by linarith only [p.toBurnEnv.hp] : (5:ℝ)≤p.h).trans <| by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1≤8 by norm_num)
  have bound : 5*A+2*δ≤p.h^8*A+dist w v/p.h^60 := by nlinarith only [room,dp,mul_le_mul_of_nonneg_right coef ha]
  have pos : 0≤p.h^8*A+dist w v/p.h^60 := add_nonneg (mul_nonneg (pow_nonneg hp.le _) ha) (div_nonneg dist_nonneg (pow_nonneg hp.le _))
  have pg : 0≤p.h*p.g := mul_nonneg hp.le p.gp.le
  have D (t : Fin (p.win.time+1)) := LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration.scale_pos hp p.gp t
  have hA (t : Fin (p.win.time+1)) :
      |C.axisValue w t-C.axisValue v t|≤(5*A+2*δ)*axisScale p.h p.g t := by
    have V := prefix_lip hp.le p.gp.le ha (show 0≤4*A+δ by linarith only [ha,dp])
      (m.1.trans (mul_le_mul_of_nonneg_right gate pg)) _ _ t.val
      (fun i hi => ((d i (by omega)).1).trans (by linarith only [gate]))
    exact V.trans (mul_le_mul_of_nonneg_right (by linarith only [dp] : A+(4*A+δ)≤5*A+2*δ) (D t).le)
  have hU (t : Fin (p.win.time+1)) (j : Bool) :
      |C.slotValue w j t-C.slotValue v j t|≤(5*A+2*δ)*axisScale p.h p.g t := by
    have V := prefix_lip hp.le p.gp.le dp dp (m.2 j) _ _ t.val (fun i hi => (d i (by omega)).2 j)
    exact V.trans (mul_le_mul_of_nonneg_right (by linarith only [ha] : δ+δ≤5*A+2*δ) (D t).le)
  have div (a b : ℝ) (t : Fin (p.win.time+1)) (hh : |a-b|≤(5*A+2*δ)*axisScale p.h p.g t) :
      dist (a/axisScale p.h p.g t) (b/axisScale p.h p.g t)≤p.h^8*A+dist w v/p.h^60 := by
    rw [Real.dist_eq,←sub_div,abs_div,abs_of_pos (D t),div_le_iff₀ (D t)]
    exact hh.trans (mul_le_mul_of_nonneg_right bound (D t).le)
  apply max_le
  · exact (dist_pi_le_iff pos).mpr (fun t => div _ _ t (hA t))
  · exact (dist_pi_le_iff pos).mpr (fun t => (dist_pi_le_iff pos).mpr fun j => div _ _ t (hU t j))
end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
open scoped RealInnerProductSpace
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}

structure BulkFrame (I : Type) [Fintype I] (p : Shell E) extends Cloud I p where
  R : ℝ
  range : R∈Set.Icc (1:ℝ) (p.h^8)
  hasFrame : ∀ v : E,∃ i,‖v‖^2≤R*⟪v,y i⟫^2
  meanZero : ∑ i,f i • y i=0
  floor : ∀ i,1/p.h≤f i

noncomputable def BulkFrame.env (B : BulkFrame I p) : Env I E := by
  let q : Bool×Bool→ℝ := fun _ => p.h*B.ρ^2*(p.win.μ/2)
  let a := p.h*B.ρ*(p.win.νG/2)
  have hp : 0≤p.h := by linarith only [p.toBurnEnv.hp]
  have hρ := B.ratio
  have hρ0 : 0≤B.ρ := by linarith only [hρ.1]
  have μ : 0≤p.win.μ := by linarith only [p.win.μbox.1]
  have ν : 0≤p.win.νG := by linarith only [p.win.νbox.1]
  have q₀ := mul_nonneg (mul_nonneg hp (sq_nonneg B.ρ)) μ
  refine ⟨p.h,P p,B.R,a,B.f,B.y,q,p.toBurnEnv.hp,p.thermal.2.2.2.2,fun _ => by dsimp [q];positivity,
    ?_,B.floor,B.fn,B.meanZero,B.unit,B.range,B.hasFrame,?_⟩
  · simp only [q,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    have r0 : (1/4:ℝ)≤B.ρ^2 := by nlinarith only [hρ.1,sq_nonneg (B.ρ-1/2)]
    have r1 : B.ρ^2≤1 := (pow_le_pow_left₀ hρ0 hρ.2 2).trans (by norm_num)
    have lo := mul_le_mul (mul_le_mul p.toBurnEnv.hp r0 (by norm_num : (0:ℝ)≤1/4) hp) p.win.μbox.1 (by norm_num : (0:ℝ)≤1/128) (mul_nonneg hp (sq_nonneg _))
    have hi := mul_le_mul (mul_le_mul_of_nonneg_left r1 hp) p.win.μbox.2 μ (by positivity : 0≤p.h*1)
    constructor <;> nlinarith only [lo,hi,hp]
  · unfold a
    rw [abs_of_nonneg (by positivity : 0≤p.h*B.ρ*(p.win.νG/2))]
    nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_left hρ.2 hp) p.win.νbox.2 ν (by positivity : 0≤p.h*1),hp]

noncomputable def clampOrd (p : Shell E) (t : ℕ) := min t (p.win.time-1)
omit [CompleteSpace E] in
lemma clampOrd_lt (p : Shell E) (t : ℕ) : clampOrd p t<p.win.time := by
  have h := p.win.duration.1
  have z : 1≤p.win.time := by exact_mod_cast (show (1:ℝ)≤(p.win.time:ℝ) by linarith only [h])
  have l := min_le_right t (p.win.time-1)
  unfold clampOrd;omega

noncomputable def BulkFrame.slice (B : BulkFrame I p) (w : Full p) (t : ℕ) : Slice B.env := by
  let u := clampOrd p t
  have t₀ : u<p.win.time := clampOrd_lt p t
  let m := w.phase B.ρ B.ratio.1 B.size u t₀.le
  refine ⟨m.A,m.S,m.D,w.gate.2.out,m.size,fun j => m.hot j (by simp [live,t₀.ne]),m.gate,w.gateSize B.size⟩

noncomputable def BulkFrame.bulkBlock (B : BulkFrame I p) (w : Full p) (t : Fin (p.win.time+1)) : Sample p.bulk :=
  ⟨orbit B.env (B.slice w) t,by
    have a := orbit_radius B.env (B.slice w) t
    change ‖orbit B.env (B.slice w) t‖≤Real.exp (-(p.h*p.B/16)) at a
    simpa only [Shell.bulk,disk,Metric.mem_closedBall,dist_zero_right] using a⟩

lemma BulkFrame.bulk_gain (B : BulkFrame I p) (w v : Full p) :
    dist (B.bulkBlock w) (B.bulkBlock v)≤dist w v/p.h^60 := by
  let k := dist w v
  have kp : 0≤k := dist_nonneg
  have hh : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have capA (t : ℕ) (ht:t≤p.win.time) : |trueMean w.signals t-trueMean v.signals t|≤2*p.h*k := by
    have a := (signal_distance w v t (by omega)).1
    have sb := (p.win.unit_bounds.1 t (by omega)).1
    have s := mul_le_mul (dist_le_pi_dist w v 2) (by linarith only [sb,p.win.cap,hh] : axisScale p.h p.g t≤p.h) (p.scale_pos t) kp
    have b := div_le_self (show 0≤8*k by linarith only [kp]) (one_le_pow₀ h1 (n:=3900))
    apply a.trans
    nlinarith only [s,b,mul_le_mul_of_nonneg_right p.toBurnEnv.hp kp,kp]
  let K := (8+p.h)*(2*p.h*k)
  have positive : 0≤K := mul_nonneg (by linarith only [hh]) (mul_nonneg (by positivity) kp)
  have lo : 2*p.h*k≤K := le_mul_of_one_le_left (by positivity) (by linarith only [hh])
  have lk : k≤2*p.h*k := by nlinarith only [mul_le_mul_of_nonneg_right h1 kp,kp]
  have dl : dist w.gate.1.out v.gate.1.out≤dist (w 1) (v 1) := le_max_left ..
  have dv : dist w.gate.2.out v.gate.2.out≤dist (w 1) (v 1) := le_max_right ..
  have dvt : ‖w.gate.2.out-v.gate.2.out‖≤k := by rw [←dist_eq_norm];exact dv.trans (dist_le_pi_dist w v 1)
  have ell : w.gate.1.out∈Set.Icc (2:ℝ) 4 := w.gate.1.spec
  have near (t : ℕ) : Near (B.slice w t) (B.slice v t) K := by
    let u := clampOrd p t
    have ht := (clampOrd_lt p t).le
    have su (j) : |w.S u j-v.S u j|≤K := by
      rw [show w.S u j-v.S u j=(w.sl u (j,true)-v.sl u (j,true))+(w.sl u (j,false)-v.sl u (j,false)) by unfold Full.S;ring]
      apply (abs_add_le ..).trans
      have j₀ := ((coordinates w v u).2.2.1 (j,true)).trans (dist_le_pi_dist w v 3)
      have j₁ := ((coordinates w v u).2.2.1 (j,false)).trans (dist_le_pi_dist w v 3)
      apply le_trans _ lo
      nlinarith only [j₀,j₁,mul_le_mul_of_nonneg_right h1 kp]
    have d := ((coordinates w v u).2.2.2.2).trans (dist_le_pi_dist w v 0)
    have m := (v.burnRange u (by dsimp only [u];omega)).1
    have ar : |trueMean v.signals u|≤p.h := by rw [abs_of_nonneg m.1];linarith only [m.2,p.thermal.2.1,hh]
    exact ⟨(capA u ht).trans lo,su,gate_base_lip _ _ _ _ (abs_le.mpr ⟨by linarith only [ell.1],ell.2⟩) B.ratio.1 ar
      (w.gateSize B.size) (v.z_small u) (dvt.trans lk) (d.trans lk) (capA u ht) ((dl.trans (dist_le_pi_dist w v 1)).trans lk),dvt.trans (lk.trans lo)⟩
  have act := orbit_vary B.env (B.slice w) (B.slice v) p.win.time positive (fun t _ => near t)
  have small : 5*K/p.h^100≤k/p.h^60 := by
    dsimp only [K];rw [show p.h^100=p.h^60*p.h^40 by ring];field_simp
    have q : 10*(8+p.h)≤p.h^2 := by nlinarith only [sq_nonneg (p.h-10),p.toBurnEnv.hp]
    nlinarith only [mul_le_mul_of_nonneg_right q kp,mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num : 2≤39)) kp]
  apply (dist_pi_le_iff (div_nonneg kp (pow_nonneg hh.le _))).mpr
  intro t
  change dist (orbit B.env (B.slice w) t) (orbit B.env (B.slice v) t)≤_
  rw [dist_eq_norm];exact (act t (by omega)).trans small

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.ClockTrack LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
open LongTails.Proofs.SeparableLogisticExtremeMargin.PairedClock LongTails.Proofs.SeparableLogisticExtremeMargin.ColdBridge
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}

noncomputable def Cloud.machine (C : Cloud I p) : Machine := by
  have hp : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have ht : (65536:ℝ)≤p.h := (show (65536:ℝ)=2^16 by norm_num).le.trans <| (pow_le_pow_right₀ (by norm_num) (by norm_num : 16≤16384)).trans p.hlarge
  have g1 := (tiny_env p.toBurnEnv).1.trans (one_div_le_one_div_of_le hp (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1≤4096 by norm_num)))
  have gcap : p.g≤1/65536 := g1.trans (one_div_le_one_div_of_le (by norm_num) ht)
  refine ⟨p.h,C.mover,p.B,(16*p.g)^2,(pow_le_pow_right₀ (by norm_num) (by norm_num : 52≤16384)).trans p.hlarge,
    ⟨C.mbox.1,C.mbox.2.trans (by norm_num)⟩,p.Bbox,⟨sq_nonneg _,?_⟩,?_⟩
  · have a := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤16) p.gp.le) (mul_le_mul_of_nonneg_left gcap (show (0:ℝ)≤16 by norm_num)) 2
    exact a.trans (by norm_num)
  · have h : p.h*C.mover≤p.h := by linarith only [mul_le_mul_of_nonneg_left C.mbox.2 hp.le,hp]
    simpa only [neg_div] using (mul_le_mul_of_nonneg_right h (Real.exp_pos (-(p.h/4096))).le).trans (p.toBurnEnv.thermal.2.trans (by norm_num : (1/3:ℝ)≤1/2))

noncomputable def Cloud.kick (C : Cloud I p) (w : Full p) (t : ℕ) (j b : Bool) :=
  biasKick p.toBurnEnv (C.read w t) p.win.μ p.win.νG w.signals (live p t j) j b t

lemma Cloud.kick_cap (C : Cloud I p) (w : Full p) (t : ℕ) (ht : t≤p.win.time) (j b : Bool) : |C.kick w t j b|≤1/4 := by
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have q := w.ideal C.ρ C.f C.y C.ratio.1 C.size C.fpos C.fn C.unit t ht
  have r := close_le q (one_div_le_one_div_of_le (pow_pos (by linarith only [h1] : 0<p.h) 1000) (pow_le_pow_right₀ h1 (show 1000≤2000 by norm_num)))
  exact kick_small _ _ _ _ _ _ _ _ _ r (p.win.unit_bounds.1 t (by omega)).2 ⟨by linarith only [p.win.μbox.1],by linarith only [p.win.μbox.2]⟩ ⟨by linarith only [p.win.νbox.1],by linarith only [p.win.νbox.2]⟩

noncomputable def Cloud.datum (C : Cloud I p) (w : Full p) (j : Bool) (t : ℕ) : ClockDatum C.machine := by
  let u := min t p.win.time
  have ht : u≤p.win.time := min_le_right ..
  refine ⟨trueSlow w.signals j u,C.kick w u j,(w.burnRange u (by omega)).2.1 j,fun b => (C.kick_cap w u ht j b).trans (by norm_num)⟩

noncomputable def Full.terminal (w : Full p) (j : Bool) (_ : Bool) := 32*(sample w.core.1.out 0).2 j

lemma Full.terminal_cap (w : Full p) (j b : Bool) : |w.terminal j b|≤1/4 := by
  have h := (norm_le_pi_norm (sample w.core.1.out 0).2 j).trans ((norm_snd_le _).trans (sample_norm w.core.1.out 0))
  have hc : ‖w.core.1.out‖≤1/p.h^100 := by simpa only [Shell.top,disk,Metric.mem_closedBall,dist_zero_right] using w.core.1.spec
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have hi := (one_div_le_one_div_of_le (show (0:ℝ)<1024 by norm_num) (p.toBurnEnv.hp.trans (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1≤100 by norm_num))))
  unfold Full.terminal;rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<32)]
  change |(sample w.core.1.out 0).2 j|≤_ at h
  linarith only [h,hc,hi]

noncomputable def Cloud.interface (C : Cloud I p) (w : Full p) : Interface C.machine := by
  let T := p.win.time
  have hT := (w.burnRange T (by dsimp [T];omega)).2.2 le_rfl
  have H := C.machine.sbox.2
  have hh : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  refine ⟨p.win.Q,trueSlow w.signals false T,w.terminal,C.kick w T false,w.terminal_cap,fun b => C.kick_cap w T le_rfl false b,?_,?_⟩
  · linarith only [hT.2 false,H]
  · have mu : p.h*C.mover≤p.h := by linarith only [mul_le_mul_of_nonneg_left C.mbox.2 hh.le,hh]
    have p0 : 0≤C.machine.h*C.machine.P := mul_nonneg hh.le (by linarith only [C.mbox.1] : 0≤C.mover)
    have s := mul_le_mul mu p.cold_gain (Real.exp_pos _).le hh.le
    have sm : p.h*(1/p.h^2000)≤1/1024 := by
      rw [show p.h^2000=p.h*p.h^1999 by ring];field_simp
      exact p.toBurnEnv.hp.trans (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1≤1999 by norm_num))
    have m := s.trans sm
    have a : 1+8*C.machine.s≤2 := by linarith only [H]
    exact (mul_le_mul m a (by linarith only [C.machine.sbox.1]) (by norm_num)).trans (by norm_num)

noncomputable def Cloud.fastBlock (C : Cloud I p) (w : Full p) : FastBox p := by
  let f := C.machine
  let J := C.interface w
  let D := C.datum w
  let T := p.win.time
  intro j t
  let X := fast f J D T j t
  refine ⟨X,?_⟩
  change X∈(clockRegion p.h p.B (stage T t j) _ _).domain
  by_cases ht : t.val≤T
  · by_cases hc : t.val=T ∧ j=false
    · rw [show stage T t j=Mode.cold by simp [stage,hc.1,hc.2]]
      intro b
      change |fast f J D T j t b|≤1
      rw [hc.1,hc.2,middle]
      exact (coldStart_spec f J).1 b
    · simp only [stage,ht,hc,ite_true,ite_false]
      refine ⟨fun b => fast_cap f J D T t j b,?_⟩
      apply (regular_step f J D T t j ?_).2.1
      by_cases he : t.val=T
      · exact Or.inr ⟨by cases j <;> simp_all,he⟩
      · exact Or.inl (by omega)
  · have val : t.val=T+1 := by have h := t.isLt;dsimp only [T] at *;omega
    simp only [stage,ht,ite_false]
    intro b
    change |fast f J D T j t b|≤1/4
    rw [val,fast_end]
    exact J.target j b

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

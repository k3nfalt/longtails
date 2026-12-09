import LongTails.Proofs.SeparableLogisticTimerDynamics
import LongTails.Proofs.SeparableLogisticTimerDataset
import LongTails.Proofs.SeparableLogisticTimerVariations
import LongTails.Proofs.SeparableLogisticTrajectoryPerturbation

namespace LongTails.Proofs.SeparableLogisticTimerOutcome

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticTimerCharges
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerHelper
open LongTails.Proofs.SeparableLogisticTimerRow
open LongTails.Proofs.SeparableLogisticTimerStep
open LongTails.Proofs.SeparableLogisticGroupedData
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticStable
open LongTails.Proofs.SeparableLogisticExecution

variable {k : ℕ}

noncomputable def rows (G : Frame k) (s : E k) : Group k → E k := Sum.elim (row G) (fun _ => helper G s)
noncomputable def weight (G : Frame k) : Group k → ℝ := Sum.elim (freq G) (fun _ => G.ν)
noncomputable def separator (G : Frame k) : E k := join (axis G.F) 0 0 0
noncomputable def risk (G : Frame k) (s v : E k) := ∑ j,weight G j*term ⟪v,rows G s j⟫
noncomputable def next (G : Frame k) (s : E k) := forward (row G) (fun i => G.clock.h*freq G i) (G.clock.h*G.ν) (helper G) s

lemma nonneg (G : Frame k) (j : Group k) : 0 ≤ weight G j := by
  cases j with
  | inl i => exact freq_nonneg G i
  | inr i => change 0 ≤ G.ν; linarith only [G.hν.1]

lemma axis_read (G : Frame k) (w : E k) : ⟪separator G,w⟫=axial G w := by
  rw [dot]; simp [separator,axial,real_inner_comm]

lemma normal (G : Frame k) : ‖separator G‖=1 := by
  have h := norm_sq (separator G)
  have hh : ‖separator G‖^2=1 := by
    rw [h]; simp [separator,(projected G.F G.prob).1]
  nlinarith only [hh,norm_nonneg (separator G)]

lemma pair (G : Frame k) (s : E k) :
    (2:ℝ)⁻¹ • (rows G s (.inl (.inr (true,true)))+rows G s (.inl (.inr (true,false))))=G.g • separator G := by

  apply SeparableLogisticTimerSpace.eq <;> simp [rows,row,separator,sign,smul_add,smul_smul,← add_smul] <;> ring

lemma geometry (G : Frame k) (s : E k) (hh : ‖helper G s‖ ≤ 1) (hs : G.g ≤ axial G (helper G s)) (hg : G.g ≤ 1/2) :
    (∀ j,‖rows G s j‖ ≤ 1) ∧ ∀ j,G.m ≤ ⟪separator G,rows G s j⟫ := by
  constructor
  · rintro ((⟨i,b⟩|⟨j,b⟩)|⟨⟩)
    · exact (row_norm G i b).le
    · exact mover_norm G hg j b
    · exact hh
  · intro j; rw [axis_read]
    rcases j with (⟨i,b⟩|⟨j,b⟩)|⟨⟩
    · change G.m ≤ ⟪G.ρ • SeparableLogisticActiveLift.rowVec G.F i,axis G.F⟫
      rw [real_inner_smul_left,real_inner_comm,(projected G.F G.prob).2,G.axial]
    · change G.m ≤ ⟪G.g • axis G.F,axis G.F⟫; rw [real_inner_smul_left,axis_unit,mul_one]; exact G.margin_le
    · exact G.margin_le.trans hs

lemma replica_mean (G : Frame k) (s : E k) :
    (∑ j : SeparableLogisticPriority.Site k × Bool,
      (G.F.π j.1.1/2) • rows G s (.inl (.inl j)))=G.m • separator G := by
  rw [Fintype.sum_prod_type]
  have pairs (i : SeparableLogisticPriority.Site k) : (∑ b : Bool,
      (G.F.π i.1/2) • rows G s (.inl (.inl (i,b))))=
      G.F.π i.1 • join (G.ρ • SeparableLogisticActiveLift.rowVec G.F i) 0 0 0 := by
    rw [Fintype.sum_bool]
    apply SeparableLogisticTimerSpace.eq <;> simp [rows,row,sign,smul_smul,← add_smul]; ring
  simp only [pairs]
  apply SeparableLogisticTimerSpace.eq
  · change block (∑ i,_) = _
    rw [map_sum]; simp only [map_smul,block_apply,core_join,core_smul,separator]
    simp_rw [smul_comm (G.F.π _) G.ρ]; rw [← Finset.smul_sum,mean G.F G.prob,smul_smul,G.axial]
  all_goals
    let proj (j : Fin 3) : E k →ₗ[ℝ] ℝ := {
      toFun := fun v => coord v j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    change proj _ (∑ i : SeparableLogisticPriority.Site k,G.F.π i.1 • join (G.ρ • SeparableLogisticActiveLift.rowVec G.F i) 0 0 0) = proj _ (G.m • separator G)
    rw [map_sum,map_smul]
    have proj_apply (j : Fin 3) (v : E k) : proj j v=coord v j := rfl
    simp [proj_apply,separator]


lemma realize {p : Params} (G : Frame k) (η : ℝ) (T : ℕ) (v : ℕ → E k) (hR : 0 < p.R) (hγ : p.R*G.m=p.γ)
    (hη : G.clock.h=η*p.R^2) (he : p.ε < Real.log 2) (hg : G.g ≤ 1/2)
    (hc : ∀ i,0 < count k p.n i) (hc' : (∑ i,count k p.n i)=(p.n:ℕ))
    (hweights : ∀ i,(count k p.n i:ℝ)/p.n=weight G i)
    (hh : ‖helper G (v T)‖ ≤ 1) (hs : G.g ≤ axial G (helper G (v T))) (hfirst : coord (v T) 2=G.clock.h*G.ν/4)
    (hrec : ∀ t < T,next G (v T) (v (t+1))=v t) (hfail : ∀ t < T,p.ε < risk G (v T) (v (t+1))) :
    ∃ I : Instance p,∀ t ≤ T,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let s := v T
  let c := count k (p.n:ℕ)
  let e := SeparableLogisticGroupedData.index c (p := p) hc'
  let S := Submodule.span ℝ (Set.range (rows G s))
  have huS : separator G ∈ S := by
    have hrow (j : Group k) : rows G s j ∈ S := Submodule.subset_span (Set.mem_range_self j)
    have h := S.smul_mem ((2:ℝ)⁻¹) (S.add_mem (hrow (.inl (.inr (true,true)))) (hrow (.inl (.inr (true,false)))))
    rw [pair] at h
    simpa [smul_smul,G.hg.ne'] using S.smul_mem G.g⁻¹ h
  obtain ⟨I,hu,hnorm,hdot⟩ := SeparableLogisticRowSpan.compress p (rows G s) (separator G) (normal G) huS c hc hc'
  let D := data p c e I (rows G s)
  let j := fun v : SeparableLogisticPriority.Site k × Bool => (Sum.inl (Sum.inl v) : Group k)
  let idx := fun i : Group k => e ⟨i,⟨0,hc i⟩⟩
  have geom := geometry G s hh hs hg
  have sep : margin D=p.γ := by
    rw [← hγ]; apply margin_of_barycenter D (I (separator G)) (fun b => idx (j b)) (fun b => G.F.π b.1.1/2)
      (mul_nonneg hR.le G.hm.le) hu
    · intro i; rw [signed_at,real_inner_smul_right,hdot]
      exact mul_le_mul_of_nonneg_left (geom.2 _) hR.le
    · intro i; positivity [G.F.hp i.1.1]
    · rw [Fintype.sum_prod_type]
      simpa only [Fintype.sum_bool,add_halves] using G.prob
    · have ha := congrArg (fun u => p.R • I u) (replica_mean G s)
      simp only [idx,D,signed_at,Equiv.symm_apply_apply,j]
      simpa only [map_sum,map_smul,Finset.smul_sum,smul_smul,mul_comm,mul_left_comm,mul_assoc] using ha
  have rad : radius D=p.R := by
    let r : Group k := .inl (.inl ((0,true),true))
    apply radius_of_witness D _ (idx r) _
    · intro i; change ‖p.R • I (rows G s _)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,hnorm]
      simpa using mul_le_mul_of_nonneg_left (geom.1 _) hR.le
    · change p.R ≤ ‖p.R • I (rows G s (e.symm (e ⟨r,⟨0,hc r⟩⟩)).1)‖
      rw [Equiv.symm_apply_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hR,hnorm]; change p.R ≤ p.R*‖row G (.inl ((0,true),true))‖; rw [row_norm,mul_one]
  have hwts (i : Group k) : (c i:ℝ)/p.n=weight G i := hweights i
  have hmap (w : E k) : step D η (p.R⁻¹ • I w)=p.R⁻¹ • I (next G s w) := by
    rw [SeparableLogisticGroupedData.update c e I _ hdot hR η G.clock.h hη]
    congr 2
    rw [show (∑ i : Group k,(G.clock.h*((c i:ℝ)/p.n)*Real.sigmoid (-⟪w,rows G s i⟫)) • rows G s i)=∑ i : Group k,(G.clock.h*weight G i*Real.sigmoid (-⟪w,rows G s i⟫)) • rows G s i by simp only [hwts]]
    rw [Fintype.sum_sum_type]
    simp only [rows,weight,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,next,forward,kick,SeparableLogisticTimerRow.q,smul_smul]
    abel
  have risk' (w : E k) : loss D (p.R⁻¹ • I w)=risk G s w := by
    rw [SeparableLogisticGroupedData.risk c e I _ hdot hR]; simp only [risk,hwts]
  have path (j : ℕ) (hj : j ≤ T) : (step D η)^[j+1] 0=p.R⁻¹ • I (v (T-j)) := by
    induction j with
    | zero =>
      have hm := hmap 0
      change step D η 0=p.R⁻¹ • I s
      simpa only [map_zero,smul_zero,next,SeparableLogisticTimerHelper.first G s hfirst,Nat.sub_zero,
        Function.iterate_one] using hm
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (by omega),hmap,show T-j=T-(j+1)+1 by omega,hrec _ (by omega)]
  have miss (j : ℕ) (hj : j≤T) : p.ε < loss D ((step D η)^[j] 0) := by
    cases j with
    | zero => simpa only [Function.iterate_zero_apply,loss_zero] using he
    | succ i =>
      rw [path i (by omega),risk',show T-i=T-(i+1)+1 by omega]
      exact hfail _ (by omega)
  refine ⟨⟨D,sep,rad⟩,fun t ht => ?_⟩
  change p.ε < loss D ((stoppedStep D η)^[t] 0)
  rw [stopped_of_miss D η t (fun j hj => miss j (by omega))]; exact miss t ht

end LongTails.Proofs.SeparableLogisticTimerOutcome

namespace LongTails.Proofs.SeparableLogisticTimerLoss

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticTimerOutcome
open LongTails.Proofs.SeparableLogisticTimerStates
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticStable
open LongTails.Proofs.SeparableLogisticTraceMoments

variable {k : ℕ}

lemma main (G : Frame k) (x : ℕ → Node G.F) (t : ℕ) (hm : Move G.F (x t) (x (t+1))) (s v : E k) (z : ℝ)
    (hv : ‖v-corePt G (x (t+1)) z‖ ≤ 1/8) : G.F.b*G.F.M/(32*G.clock.h) ≤ risk G s v := by
  let i := active x t
  let j : Fixed k := .inl (i,true)
  let r := row G j
  let a := -⟪v,r⟫
  let b := -score G.F (x (t+1)) i
  have he : |a-b| ≤ 1/8 := by
    dsimp only [a,b]; rw [← core_read G (x (t+1)) z i true]
    change |(-⟪v,r⟫)-(-⟪corePt G (x (t+1)) z,r⟫)| ≤ _
    rw [neg_sub_neg,abs_sub_comm,← inner_sub_left]
    apply (abs_real_inner_le_norm ..).trans
    rw [show ‖r‖=1 from row_norm G i true,mul_one]; exact hv
  have hratio := (SeparableLogisticSecants.relative (Real.sigmoid_pos a) (Real.sigmoid_pos b)
    ((SeparableLogisticSecants.log_change a b).2.trans he)).1
  have h₁ := SeparableLogisticLevelOccupancy.raw_pos G.F x t hm
  change G.F.b*G.F.w i.1/8 ≤ G.F.m i*Real.sigmoid b at h₁
  have hmin : G.F.M ≤ G.F.w i.1 := G.F.env.base i.1
  have h₂ := (mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ Real.exp (- (1/8:ℝ)) by linarith [Real.add_one_le_exp (-(1/8:ℝ))])
    (Real.sigmoid_nonneg b)).trans hratio
  have hmass : G.F.b*G.F.M/16 ≤ G.F.m i*Real.sigmoid a := by
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ (G.F.positive i).le,mul_le_mul_of_nonneg_left hmin G.F.hb.le]
  have hu : G.F.m i ≤ 2*G.clock.h*freq G j := by
    rw [G.eff]; change G.clock.h*G.μ*G.F.π i.1*G.ρ^2 ≤ 2*G.clock.h*(G.μ*G.F.π i.1/2)
    have hρ : G.ρ^2 ≤ 1 := by nlinarith only [G.unit,sq_nonneg G.a]
    nlinarith only [mul_le_mul_of_nonneg_left hρ (mul_nonneg (mul_nonneg (by linarith only [G.clock.huge] : 0 ≤ G.clock.h)
      (by linarith only [G.hμ.1] : 0 ≤ G.μ)) (G.F.hp i.1).le)]
  have hbound := Finset.single_le_sum (s := Finset.univ) (f := fun l : Group k => weight G l*term ⟪v,rows G s l⟫)
    (fun l _ => mul_nonneg (nonneg G l) (term_pos _).le) (Finset.mem_univ (.inl j))
  have hw : freq G j*Real.sigmoid a ≤ risk G s v := (mul_le_mul_of_nonneg_left (weight_le_term ⟪v,r⟫) (freq_nonneg G j)).trans hbound
  have hp : 0 < G.clock.h := by linarith only [G.clock.huge]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hmass,mul_le_mul_of_nonneg_right hu (Real.sigmoid_nonneg a),mul_le_mul_of_nonneg_left hw hp.le]

lemma burn (G : Frame k) (s v o : E k) (hv : ‖v-o‖ ≤ 1/8)
    (hot : ∀ i : Site k,⟪o,row G (.inl (i,false))⟫ ≤ -1) : G.μ/4 ≤ risk G s v := by
  let f := fun j : Group k => weight G j*term ⟪v,rows G s j⟫
  have hn (j) : 0 ≤ f j := mul_nonneg (nonneg G j) (term_pos _).le
  have hi (i : Site k) : G.μ*G.F.π i.1/4 ≤ f (.inl (.inl (i,false))) := by
    let r := row G (.inl (i,false))
    have hd := abs_real_inner_le_norm (v-o) r
    rw [show ‖r‖=1 from row_norm ..,mul_one,inner_sub_left] at hd
    have hvr : ⟪v,r⟫ ≤ 0 := by have hh := hot i; change ⟪o,r⟫ ≤ -1 at hh; linarith only [(abs_le.mp (hd.trans hv)).2,hh]
    have hs := Real.sigmoid_strictMono.monotone (neg_nonneg.mpr hvr)
    rw [Real.sigmoid_zero] at hs
    change _ ≤ G.μ*G.F.π i.1/2*term ⟪v,r⟫
    have h := mul_le_mul_of_nonneg_left (hs.trans (weight_le_term ⟪v,r⟫))
      (mul_nonneg (by linarith only [G.hμ.1] : 0 ≤ G.μ) (G.F.hp i.1).le)
    nlinarith only [h]
  have hsubset : (∑ i : Site k,f (.inl (.inl (i,false)))) ≤ ∑ j,f j := by
    apply Finset.sum_le_sum_of_injOn (fun i : Site k => (Sum.inl (Sum.inl (i,false)) : Group k))
      (by intro i _ j _ h; simpa using h) (Finset.subset_univ _) (fun _ _ => le_rfl) (fun j _ _ => hn j)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.sum_div,← Finset.mul_sum,G.prob,mul_one] at hh
  exact hh.trans hsubset

end LongTails.Proofs.SeparableLogisticTimerLoss

namespace LongTails.Proofs.SeparableLogisticTimerSchedule

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerStates
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticTimerCharges
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerHelper
open LongTails.Proofs.SeparableLogisticTimerWholeGain
open LongTails.Proofs.SeparableLogisticTimerMainGain
open LongTails.Proofs.SeparableLogisticTimerBurnPrefix
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticClockRun
open LongTails.Proofs.SeparableLogisticClockSlice

variable {k : ℕ}

structure Schedule (G : Frame k) where
  T : ℕ
  U : ℕ
  x : ℕ → Node G.F
  b : ℕ → State G.clock
  coreMove : ∀ i < T,SeparableLogisticControlledTrace.Move G.F (x i) (x (i+1))
  clockMove : ∀ i < U,SeparableLogisticClockRun.Move G.clock (b i) (b (i+1))
  mean : (b 0).A=G.ratio*massMean G.F (SeparableLogisticActiveLift.score G.F (x T))
  resetHi : (b 0).high=0
  resetLo : (b 0).low=0
  start : G.clock.h*G.g/128 ≤ (b U).A
  duration : (U:ℝ)*(G.clock.h*G.clock.s/256) ≤ G.clock.h

variable {G : Frame k}

noncomputable def depth (G : Frame k) := G.clock.h*G.ν/4
noncomputable def W (S : Schedule G) := centeredAt G (corePt G (S.x S.T) (depth G))
noncomputable def o (S : Schedule G) (i : ℕ) :=
  if i ≤ S.T then corePt G (S.x i) (depth G) else clockPt G (W S) (S.b (i-S.T)) (orient (i-S.T)) (depth G)
noncomputable def liveP (S : Schedule G) (i : ℕ) :=
  let a := (S.b (i+1)).A
  let z := response G.clock a (S.b i).high
  burn (k := k) (orient (i+1)) (Real.sigmoid z) (Real.sigmoid (-2*a-z))
noncomputable def prob (S : Schedule G) (i : ℕ) :=
  if i < S.T then main (primary G (S.x (i+1))) else liveP S (i-S.T)
noncomputable def d (S : Schedule G) := profile G S.x S.b S.T
noncomputable def seed (S : Schedule G) := o S (S.T+S.U)

lemma core_state (S : Schedule G) (i : ℕ) (hi : i ≤ S.T) : o S i=corePt G (S.x i) (depth G) := ite_eq_left hi

lemma clock_state (S : Schedule G) (i : ℕ) :
    o S (S.T+i)=clockPt G (W S) (S.b i) (orient i) (depth G) := by
  cases i with
  | zero =>
    rw [Nat.add_zero,core_state _ _ le_rfl]; apply (splice G _ _ _ _ _ S.resetHi S.resetLo).symm
    rw [core_mean,S.mean]
  | succ i =>
    rw [o,ite_eq_right (by omega),Nat.add_sub_cancel_left]

lemma height (S : Schedule G) (i : ℕ) : coord (o S i) 2=depth G := by
  unfold o; split <;> rfl

lemma nominal (S : Schedule G) (i : ℕ) (hi : i<S.T+S.U) :
    o S i=o S (i+1)+charge G (prob S i) := by
  by_cases h : i<S.T
  · rw [core_state _ _ h.le,core_state _ _ h,prob,ite_eq_left h]
    exact core_step G S.x S.T S.coreMove i h _
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show S.T ≤ i by omega)
    subst i; rw [clock_state,Nat.add_assoc,clock_state,prob,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    exact clock_step G _ _ _ (S.clockMove j (by omega)) (orient j) _

end LongTails.Proofs.SeparableLogisticTimerSchedule

namespace LongTails.Proofs.SeparableLogisticTimerCalibrationRoom

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerHelper
open LongTails.Proofs.SeparableLogisticTimerRealise

variable {k : ℕ}

lemma seed (G : Frame k) (s : E k) (hg : G.g ≤ 1/1024) (himb : |G.clock.P-G.clock.N| ≤ 1/32)
    (hA : axial G s ∈ Set.Icc (G.clock.h/32) (G.clock.h/16))
    (hc : ∀ j,|clockPos s j| ≤ G.clock.h/128) (hcenter : ‖centeredAt G s‖ ≤ G.clock.h/128) :
    axial G (helper G s) ∈ Set.Icc (1/32:ℝ) (4/13) ∧ (∀ j,|clockPos (helper G s) j| ≤ 3/26) ∧
    ‖centeredAt G (helper G s)‖ ≤ 1/16 ∧ ‖helper G s‖ ≤ 3/4 := by
  have hp : 0 < G.clock.h := by linarith only [G.clock.huge]
  have hn : 0 < G.ν := by linarith only [G.hν.1]
  obtain ⟨ha,ht,hx,hz⟩ := coordinate G s
  have aa : axial G (helper G s) ∈ Set.Icc (1/32:ℝ) (4/13) := by
    rw [ha]; constructor
    · rw [le_div_iff₀ hn]; have hh : 1/16 ≤ 2*axial G s/G.clock.h := (le_div_iff₀ hp).mpr (by linarith only [hA.1])
      linarith only [hh,hg,G.hν.2,G.axialMass_range.2]
    · rw [div_le_iff₀ hn]; have hh : 2*axial G s/G.clock.h ≤ 1/8 := (div_le_iff₀ hp).mpr (by linarith only [hA.2])
      linarith only [hh,G.hν.1,G.axialMass_range.1]
  have cc (j : Bool) : |clockPos (helper G s) j| ≤ 3/26 := by
    rw [hx,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    have h := abs_sub (2*clockPos s j/G.clock.h) (G.clock.P-G.clock.N)
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
    have hh : 2*|clockPos s j|/G.clock.h ≤ 1/64 := (div_le_iff₀ hp).mpr (by linarith only [hc j])
    linarith only [hh,h,himb,G.hν.1]
  have hpp : 0 < 2/(G.clock.h*G.ν) := by positivity
  have tt : ‖centeredAt G (helper G s)‖ ≤ 1/16 := by
    rw [ht,norm_smul,Real.norm_eq_abs,abs_of_pos hpp,div_mul_eq_mul_div,div_le_iff₀ (mul_pos hp hn)]
    nlinarith only [hcenter,hp.le,mul_le_mul_of_nonneg_left G.hν.1 hp.le]
  refine ⟨aa,cc,tt,?_⟩
  have h := euclidean G (helper G s) (helper G s)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hz] at h
  have hs (j : Bool) : clockPos (helper G s) j^2 ≤ (3/26:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cc j) 2
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  nlinarith only [h,hs true,hs false,pow_le_pow_left₀ (show 0 ≤ axial G (helper G s) by linarith only [aa.1]) aa.2 2,
    pow_le_pow_left₀ (norm_nonneg _) tt 2]

lemma margin (G : Frame k) (s w : E k) (hs : 0 ≤ axial G (helper G s)) (hw : 0 ≤ axial G w)
    (hc : ∀ j,|clockPos (helper G s) j| ≤ 3/26) (hk : ∀ j,|clockPos w j| ≤ G.clock.h/128)
    (ht : ‖centeredAt G (helper G s)‖*‖centeredAt G w‖ ≤ G.clock.h/128)
    (hz : coord w 2=G.clock.h*G.ν/4) : G.clock.h/64 ≤ ⟪w,helper G s⟫ := by
  have ph : 0 ≤ G.clock.h := by linarith only [G.clock.huge]
  have htop := (abs_le.mp ((abs_real_inner_le_norm (centeredAt G (helper G s)) (centeredAt G w)).trans ht)).1
  have clock (j : Bool) : -(3/26*(G.clock.h/128)) ≤ clockPos (helper G s) j*clockPos w j := by
    apply (abs_le.mp _).1; rw [abs_mul]; exact mul_le_mul (hc j) (hk j) (abs_nonneg _) (by norm_num)
  rw [real_inner_comm,euclidean,(coordinate G s).2.2.2,hz]
  have hν : G.clock.h*(13/32) ≤ G.clock.h*G.ν := mul_le_mul_of_nonneg_left G.hν.1 ph
  have hh := add_le_add (add_le_add (add_le_add (add_le_add (mul_nonneg hs hw) htop)
    (mul_le_mul_of_nonneg_left (clock true) (by norm_num : (0:ℝ)≤4))) (mul_le_mul_of_nonneg_left (clock false) (by norm_num : (0:ℝ)≤4)))
    (mul_le_mul_of_nonneg_left hν (by norm_num : (0:ℝ)≤1/8))
  ring_nf at hh ⊢
  exact le_trans (by linarith only [ph]) hh

end LongTails.Proofs.SeparableLogisticTimerCalibrationRoom

namespace LongTails.Proofs.SeparableLogisticTimerShadow

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticTimerCharges
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerHelper
open LongTails.Proofs.SeparableLogisticTimerWholeGain
open LongTails.Proofs.SeparableLogisticTimerSchedule
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerTrajectory
open LongTails.Proofs.SeparableLogisticTimerLinearSolve
open LongTails.Proofs.SeparableLogisticTimerOutcome
open LongTails.Proofs.SeparableLogisticExecution

variable {k : ℕ} {G : Frame k}

lemma witness {p : Params} (S : Schedule G) {η L A : ℝ}
    (hg : G.g ≤ 1/2^200) (hbig : 2^18 ≤ G.F.b*G.F.M) (hL : 32 ≤ L) (hhL : G.clock.h ≤ L)
    (hcap : 64*Real.exp (2^182)*((S.T:ℝ)+S.U+1) ≤ L*G.g)
    (hnorm : ∀ i ≤ S.T+S.U,‖o S i‖ ≤ L) (hhelper : ‖helper G (seed S)‖ ≤ 3/4)
    (hsep : 1/32 ≤ axial G (helper G (seed S)))
    (hmargin : ∀ i < S.T+S.U,A+1 ≤ ⟪o S (i+1),helper G (seed S)⟫)
    (hs : Real.exp (-A) ≤ 1/(2^16*L^4))
    (hq : ∀ i < S.T+S.U,∀ j,|SeparableLogisticTimerRow.q (row G j) (o S (i+1))-prob S i j| ≤ Real.exp (-A))
    (hd : ∀ i < S.T+S.U,∀ j,|SeparableLogisticSecants.slope (-⟪o S (i+1),row G j⟫)-d S i j| ≤ Real.exp (-A))
    (hfail : ∀ s w i,i < S.T+S.U → ‖w-o S (i+1)‖ ≤ 1/8 → p.ε < risk G s w)
    (hR : 0 < p.R) (hγ : p.R*G.m=p.γ) (hη : G.clock.h=η*p.R^2) (he : p.ε < Real.log 2)
    (hc : ∀ i,0 < count k p.n i) (hc' : (∑ i,count k p.n i)=(p.n:ℕ))
    (hweights : ∀ i,(count k p.n i:ℝ)/p.n=weight G i) :
    ∃ I : Instance p,∀ t ≤ S.T+S.U,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let T := S.T+S.U
  let V : Path (E k) T := fun i => o S i.val
  let m := fun j => G.clock.h*freq G j
  let β := G.clock.h*G.ν
  have hp : 0 < G.clock.h := by linarith only [G.clock.huge]
  have hn : 0 ≤ G.ν := by linarith only [G.hν.1]
  have msum : (∑ j,m j) ≤ G.clock.h := by dsimp only [m]; rw [← Finset.mul_sum,freq_sum]; nlinarith only [mul_nonneg hp.le hn]
  have ha (i : Fixed k) : ‖row G i‖ ≤ 1 := by
    rcases i with ⟨i,b⟩|⟨j,b⟩
    · exact (row_norm G i b).le
    · exact mover_norm G (by linarith only [hg]) j b
  have hnom (i : Fin T) : V i.castSucc=V i.succ+∑ j,m j • (prob S i.val j • row G j) := by
    simp only [V,m,Fin.val_castSucc,Fin.val_succ,smul_smul]; exact nominal S i.val i.isLt
  obtain ⟨u,hu,hmix,hrec⟩ := SeparableLogisticTimerShooting.perturb (row G) m β (helper G) V mix
    (fun i => d S i.val) (fun i => prob S i.val) hp.le hL hhL (fun i => mul_nonneg hp.le (freq_nonneg G i)) msum
    ⟨mul_nonneg hp.le hn,mul_le_of_le_one_right hp.le G.hν.2⟩ ha hhelper (lip G) (fun i => hnorm i.val (Nat.le_of_lt_succ i.isLt))
    (fun i => hmargin i.val i.isLt) hs hnom (fun i j => (hq i.val i.isLt j).trans hs)
    (fun i j => (hd i.val i.isLt j).trans hs)
    (SeparableLogisticTimerLinearSolve.inject G S.x S.b S.T S.U S.coreMove S.clockMove hg hbig S.start S.duration hcap)
  let y := fun i => o S i+u (index T i)
  have last : index T T=Fin.last T := Fin.ext (min_self _)
  have ex (i : ℕ) : ‖y i-o S i‖ ≤ 1/(64*L^2) := by
    simp only [y,add_sub_cancel_left]; exact (norm_le_pi_norm u _).trans hu
  have hsmall : 1/(64*L^2) ≤ 1/1024 := (div_le_iff₀ (by positivity [show 0 < L by linarith])).mpr
    (by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤32) hL 2])
  have hdiff : ‖helper G (y T)-helper G (seed S)‖ ≤ 1/128 := by
    have hlip := lip G (y T) (seed S); change ‖helper G (y T)-helper G (seed S)‖ ≤ 8*‖y T-o S T‖ at hlip
    linarith only [hlip,(ex T).trans hsmall]
  have hnorm' : ‖helper G (y T)‖ ≤ 1 := by
    linarith only [hhelper,hdiff,norm_sub_norm_le (helper G (y T)) (helper G (seed S))]
  have hsep' : G.g ≤ axial G (helper G (y T)) := by
    have h := (chord G (helper G (y T)-helper G (seed S))).1.trans hdiff
    simp only [axial,core_sub,inner_sub_left] at h
    change |axial G (helper G (y T))-axial G (helper G (seed S))| ≤ _ at h
    linarith only [hg,(abs_le.mp h).1,hsep]
  have hheight : coord (y T) 2=G.clock.h*G.ν/4 := by
    have hz := congrArg (fun z : E k => coord z 2) hmix
    change coord (u (Fin.last T)) 2=0 at hz
    simp only [y,coord_add,height,last,hz,add_zero]; rfl
  apply realize G η T y hR hγ hη he (by linarith only [hg]) hc hc' hweights hnorm' hsep' hheight
  · intro i hi; let j : Fin T := ⟨i,hi⟩
    have h₁ : index T i=j.castSucc := Fin.ext (min_eq_left hi.le)
    have h₂ : index T (i+1)=j.succ := Fin.ext (min_eq_left hi)
    simp only [y,last,h₁,h₂]; exact hrec j
  · intro i hi; exact hfail _ _ i hi ((ex _).trans (hsmall.trans (by norm_num)))

end LongTails.Proofs.SeparableLogisticTimerShadow

import LongTails.Proofs.SeparableLogisticTimerDynamics
import LongTails.Proofs.SeparableLogisticClockStability

namespace LongTails.Proofs.SeparableLogisticTimerBurnPrefix

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerCharges
open LongTails.Proofs.SeparableLogisticTimerHelper
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerJacobian
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticClockRun
open LongTails.Proofs.SeparableLogisticClockSlice
open LongTails.Proofs.SeparableLogisticClockGain
open LongTails.Proofs.SeparableLogisticTimerBurnGain

variable {k : ℕ}

def orient : ℕ → Bool
  | 0 => true
  | n+1 => !(orient n)

noncomputable def deriv (G : Frame k) (x : ℕ → State G.clock) (t : ℕ) :=
  let A := (x (t+1)).A
  let z := response G.clock A (x t).high
  live (k := k) (orient (t+1)) (SeparableLogisticSecants.slope z) (SeparableLogisticSecants.slope (-2*A-z))

lemma subtract (G : Frame k) (v w : E k) :
    meanAt G (v-w)=meanAt G v-meanAt G w ∧ centeredAt G (v-w)=centeredAt G v-centeredAt G w := by
  simp only [meanAt,centeredAt,core_sub,inner_sub_left,mul_sub,sub_smul]; exact ⟨trivial,by abel⟩

lemma grow (f : ℕ → ℝ) (T : ℕ) {e : ℝ} (h : ∀ i<T,f (i+1) ≤ f i+e) (t : ℕ) (ht : t ≤ T) :
    f t ≤ f 0+t*e := by
  induction t with
  | zero => simp
  | succ t ih => have hh := ih (by omega); push_cast; linarith only [hh,h t (by omega)]

lemma stable (G : Frame k) (x : ℕ → State G.clock) (T : ℕ) (hm : ∀ t < T,Move G.clock (x t) (x (t+1)))
    (v : ℕ → E k) {e m : ℝ} (he : 0 ≤ e) (hm₀ : 0 ≤ m) (hg : G.g ≤ 1/2^200)
    (hstart : G.clock.h*G.g/128 ≤ (x T).A) (hT : (T:ℝ)*(G.clock.h*G.clock.s/256) ≤ G.clock.h)
    (hinit : ‖core (v 0)‖ ≤ m ∧ ∀ j,|clockPos (v 0) j| ≤ m)
    (hres : ∀ t < T,‖massD G (deriv G x t) (v (t+1))-v t‖ ≤ e) (t : ℕ) (ht : t ≤ T) :
    ‖centeredAt G (v t)‖ ≤ m+T*e ∧ |meanAt G (v t)| ≤ Real.exp (2^182)*(m+T*e) ∧
    ∀ j,|clockPos (v t) j| ≤ 2*(Real.exp (2^182)*(m+T*e)) := by
  let D := fun t => massD G (deriv G x t) (v (t+1))
  let f := fun t => D t-v t
  let z := fun t => response G.clock (x (t+1)).A (x t).high
  let Y := fun t => SeparableLogisticSecants.slope (-2*(x (t+1)).A-z t)
  let p := fun t => SeparableLogisticSecants.slope (z t)
  let a := fun t => meanAt G (v t)
  let b := fun t => clockPos (v t) (orient t)
  let c := fun t => clockPos (v t) (!(orient t))
  have hburn (t : ℕ) := burn_blocks G (orient (t+1)) (p t) (Y t) (v (t+1))
  have hg' : G.g ≤ 1 := by linarith only [hg]
  have hlow (t : ℕ) (ht : t ≤ T) : (x T).A ≤ (x t).A := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le ht
    have aux : ∀ j,t+j ≤ T → (x (t+j)).A ≤ (x t).A := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        intro h
        have hh := (hm (t+j) (by omega)).gap
        have hj := ih (by omega)
        have pos : 0 ≤ G.clock.h*G.clock.s := mul_nonneg (by linarith only [G.clock.huge]) G.clock.sep.le
        change (x (t+j+1)).A ≤ (x t).A; linarith only [hh,hj,pos]
    simpa only [← hn] using aux n (by omega)
  have sf (i : ℕ) (hi : i < T) :
      size (a (i+1)) (b (i+1)) (c (i+1)) ≤ (1+fee G.clock ((x (i+1)).A-1))*(size (a i) (b i) (c i)+e) := by
    have hz := (response_spec G.clock (x (i+1)).axial (x i).highRange).1
    have hm := hburn i
    have ha : |meanAt G (D i)-a i| ≤ e := by
      rw [show a i=meanAt G (v i) by rfl,← (subtract G _ _).1]
      change |G.g*axial G (f i)| ≤ _
      rw [abs_mul,abs_of_pos G.hg]
      exact (mul_le_of_le_one_left (abs_nonneg _) hg').trans ((chord G (f i)).1.trans (hres i hi))
    have hc (j : Bool) : |clockPos (D i) j-clockPos (v i) j| ≤ 2*e := by
      change |clockL j _-clockL j _| ≤ _; rw [← map_sub]
      have h := ((estimates (f i)).2.1 (key j)).trans (hres i hi)
      change |coord (f i) (key j)/2| ≤ _; rw [abs_div]; norm_num; linarith only [h,he]
    have hflip : (!orient (i+1))=orient i := by simp [orient]
    apply single G.clock G.hg hg G.s (A := (x (i+1)).A) (z := z i) (by
      nlinarith only [hlow (i+1) hi,hstart,mul_nonneg (show 0 ≤ G.clock.h by linarith only [G.clock.huge]) G.hg.le]) hz he
    · dsimp only
      change |meanAt G (massD G (live (orient (i+1)) (p i) (Y i)) (v (i+1)))-a i| ≤ e at ha
      rw [hm.1] at ha; exact ha
    · have hh := hc (!(orient (i+1)))
      change |clockPos (massD G (live (orient (i+1)) (p i) (Y i)) (v (i+1))) _-_| ≤ _ at hh
      rw [hm.2.1,hflip] at hh
      change |(G.clock.h*G.clock.N*Y i-G.clock.h*G.clock.P*p i)*a (i+1)+
        (1-G.clock.h*G.clock.P*p i-G.clock.h*G.clock.N*Y i)*clockPos (v (i+1)) (!(orient (i+1)))-b i| ≤ 2*e
      rw [hflip]; exact hh
    · have hh := hc (orient (i+1))
      change |clockPos (massD G (live (orient (i+1)) (p i) (Y i)) (v (i+1))) _-_| ≤ _ at hh
      rw [hm.2.2.1] at hh; exact hh
  have hb := size_bounds (a 0) (b 0) (c 0)
  have hpos := (abs_nonneg _).trans hb.1
  have hfee (i : ℕ) : 0 ≤ fee G.clock ((x (i+1)).A-1) := by
    dsimp only [fee,SeparableLogisticClockSensitivity.tail]; positivity [G.clock.sep,G.clock.huge]
  have hsum := fees G.clock x T G.hg hg' G.s hstart hT hm
  have hmax := propagate (fun t => size (a t) (b t) (c t)) _ T he hfee hpos hsum sf t ht
  have hinit' : size (a 0) (b 0) (c 0) ≤ m := by
    have h₀ := abs_real_inner_le_norm (core (v 0)) (SeparableLogisticTimerRealise.axis G.F)
    rw [(SeparableLogisticTimerRealise.projected G.F G.prob).1,mul_one] at h₀
    have hq : |a 0| ≤ m := by change |G.g*axial G (v 0)| ≤ m; rw [abs_mul,abs_of_pos G.hg]; exact (mul_le_of_le_one_left (abs_nonneg _) hg').trans (h₀.trans hinit.1)
    exact max_le hq (max_le (by dsimp only [b]; linarith only [hinit.2 (orient 0),hm₀]) (by dsimp only [c]; linarith only [hinit.2 (!(orient 0)),hm₀]))
  have hmax := hmax.trans (mul_le_mul_of_nonneg_left (add_le_add_left hinit' _) (Real.exp_pos _).le)
  have htop (i : ℕ) (hi : i<T) : ‖centeredAt G (v (i+1))‖ ≤ ‖centeredAt G (v i)‖+e := by
    have hd : centeredAt G (D i)=centeredAt G (v (i+1)) := (hburn i).2.2.2.1
    have hh := (chord G (f i)).2.trans (hres i hi)
    change ‖centeredAt G (D i-v i)‖ ≤ e at hh
    rw [(subtract G _ _).2,hd] at hh
    linarith only [hh,norm_sub_norm_le (centeredAt G (v (i+1))) (centeredAt G (v i))]
  have htop₀ : ‖centeredAt G (v 0)‖ ≤ m := by
    have hc := SeparableLogisticTimerHelper.projection G (v 0)
    have hu := SeparableLogisticTimerHelper.axis_unit G
    apply le_trans _ hinit.1
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,centeredAt,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,inner_sub_right,real_inner_smul_right,hu,real_inner_comm (SeparableLogisticTimerRealise.axis G.F) (core (v 0)),real_inner_self_eq_norm_sq]
    nlinarith only [sq_nonneg ⟪core (v 0),SeparableLogisticTimerRealise.axis G.F⟫]
  have H := (size_bounds (a t) (b t) (c t))
  refine ⟨(grow (fun j => ‖centeredAt G (v j)‖) T htop t ht).trans (add_le_add htop₀ (mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ T by exact_mod_cast ht) he)),H.1.trans hmax,?_⟩
  intro j; by_cases hj : j=orient t
  · subst j; exact H.2.1.trans (mul_le_mul_of_nonneg_left hmax (by norm_num))
  · have h : j= !(orient t) := by cases j <;> cases h' : orient t <;> simp_all
    rw [h]; exact H.2.2.trans (mul_le_mul_of_nonneg_left hmax (by norm_num))

end LongTails.Proofs.SeparableLogisticTimerBurnPrefix

namespace LongTails.Proofs.SeparableLogisticTimerMainGain

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerCharges
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerJacobian
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticTraceMoments

variable {k : ℕ}

noncomputable def slopes (G : Frame k) (x : Node G.F) (i : Site k) := SeparableLogisticSecants.slope (-score G.F x i)

lemma gain (G : Frame k) (x : ℕ → Node G.F) (t : ℕ) (hm : Move G.F (x t) (x (t+1))) (hbig : 2^18 ≤ G.F.b*G.F.M) :
    1 ≤ axialCoeff G (slopes G (x (t+1))) := by
  let i := active x t
  let d := slopes G (x (t+1))
  let q := Real.sigmoid (-score G.F (x (t+1)) i)
  have hr := SeparableLogisticLevelOccupancy.raw_pos G.F x t hm
  change G.F.b*G.F.w i.1/8 ≤ G.F.m i*q at hr
  have hbase := mul_le_mul_of_nonneg_left (G.F.env.base i.1) G.F.hb.le
  change G.F.b*G.F.M ≤ G.F.b*G.F.w i.1 at hbase
  have hlow : 2^15 ≤ G.F.m i*q := by nlinarith only [hbig,hr,hbase]
  have hqp : q ≤ 1/2 := by
    have he := Real.sigmoid_strictMono.monotone (neg_nonpos.mpr (SeparableLogisticHaltRange.nonnegative G.F _ _ hm i))
    simpa only [q,Real.sigmoid_zero,one_div] using he
  have hd : 2^14 ≤ G.F.m i*d i := by
    change _ ≤ G.F.m i*(q*(1-q)); nlinarith only [mul_le_mul hlow (show (1:ℝ)/2 ≤ 1-q by linarith) (by norm_num) (mul_nonneg (G.F.positive i).le (Real.sigmoid_nonneg _))]
  let C := G.clock.h*G.μ
  have hC : 0 ≤ C := mul_nonneg (by linarith only [G.clock.huge]) (by linarith only [G.hμ.1])
  have dpos (j : Site k) : 0 ≤ d j := (SeparableLogisticSecants.positive _).le
  have he := Finset.single_le_sum (s := Finset.univ) (fun j _ => mul_nonneg (G.F.hp j.1).le (dpos j)) (Finset.mem_univ i)
  have hsmall : G.ρ^2 ≤ 1 := by nlinarith only [G.unit,sq_nonneg G.a]
  have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/80) G.ha.1 2
  have h₁ : 2^14 ≤ C*(∑ j : Site k,G.F.π j.1*d j) := by
    rw [G.eff] at hd
    have hh := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hC (mul_nonneg (G.F.hp i.1).le (dpos i)))
    dsimp only [C] at hh hC ⊢
    nlinarith only [hd,hh,mul_le_mul_of_nonneg_left he hC]
  have h₂ := mul_le_mul ha h₁ (by norm_num) (sq_nonneg G.a)
  change 1 ≤ C*G.a^2*∑ i : Site k,G.F.π i.1*d i
  nlinarith only [h₂]

lemma coordinates {u v u' v' e Q : ℝ} (hq : 1 ≤ Q) (h₁ : |u'-Q*(u'+v')-u| ≤ e)
    (h₂ : |v'-Q*(u'+v')-v| ≤ e) :
    |u'+v'| ≤ |u+v|+2*e ∧ |u'-v'| ≤ |u-v|+2*e := by
  let a := u'-Q*(u'+v')-u
  let b := v'-Q*(u'+v')-v
  have he₁ : u+v+a+b=(1-2*Q)*(u'+v') := by dsimp only [a,b]; ring
  have he₂ : u-v+a-b=u'-v' := by dsimp only [a,b]; ring
  have h := abs_add_le (u+v+a) b
  rw [he₁,abs_mul,abs_of_nonpos (show 1-2*Q ≤ 0 by linarith)] at h
  have h' := abs_sub (u-v+a) b; rw [he₂] at h'
  change |a| ≤ e at h₁
  change |b| ≤ e at h₂
  refine ⟨?_,by linarith only [h',abs_add_le (u-v) a,h₁,h₂]⟩
  nlinarith only [h,abs_add_le (u+v) a,h₁,h₂,mul_le_mul_of_nonneg_right hq (abs_nonneg (u'+v'))]

lemma stable (G : Frame k) (x : ℕ → Node G.F) (T : ℕ) (hm : ∀ t < T,Move G.F (x t) (x (t+1))) (v : ℕ → E k)
    {e : ℝ} (he : 0 ≤ e) (h₀ : ‖core (v 0)‖ ≤ e) (hclock : ∀ j,|clockPos (v 0) j| ≤ e)
    (hres : ∀ t < T,‖massD G (main (slopes G (x (t+1)))) (v (t+1))-v t‖ ≤ e)
    (hbig : 2^18 ≤ G.F.b*G.F.M) (t : ℕ) (ht : t ≤ T) :
    ‖core (v t)‖ ≤ 4*((T:ℝ)+1)*e ∧ ∀ j,|clockPos (v t) j| ≤ 2*((T:ℝ)+1)*e := by
  let err := fun t => massD G (main (slopes G (x (t+1)))) (v (t+1))-v t
  have hc (t : ℕ) := main_blocks G (slopes G (x (t+1))) (v (t+1))
  have herror (t : ℕ) (ht : t<T) := (estimates (err t)).1.trans (hres t ht)
  have heq (t : ℕ) : core (v t)+core (err t)=core (v (t+1))-∑ i : Site k,
      (curvature (rowVec G.F) G.F.m (SeparableLogisticTimerLift.w G.F (x (t+1))) i*⟪core (v (t+1)),rowVec G.F i⟫) • rowVec G.F i := by
    dsimp only [err]; rw [core_sub,add_sub_cancel,(hc t).1]; simp only [curvature,slopes,SeparableLogisticTimerLift.scores]
  have hh := SeparableLogisticCoreDifferential.stable G.F x T _ (fun i => core (v i)) (fun i => core (err i)) hm
    (fun i _ j => SeparableLogisticTimerLift.scores G.F (x i) j) (fun i _ => heq i) t ht
  have hsum := Finset.sum_le_sum (s := Finset.range T) (fun i hi => herror i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  refine ⟨by nlinarith only [hh,hsum,h₀],?_⟩
  let a := fun t => clockPos (v t) true
  let b := fun t => clockPos (v t) false
  have recur (t : ℕ) (ht : t < T) : |a (t+1)+b (t+1)| ≤ |a t+b t|+2*e ∧
      |a (t+1)-b (t+1)| ≤ |a t-b t|+2*e := by
    have hcl (j : Bool) : |clockPos (v (t+1)) j-axialCoeff G (slopes G (x (t+1)))*(a (t+1)+b (t+1))-clockPos (v t) j| ≤ e := by
      rw [← (hc t).2.1 j]
      change |clockL j _-clockL j _| ≤ e
      rw [← map_sub]
      have h := ((estimates (err t)).2.1 (key j)).trans (hres t ht)
      change |coord (err t) (key j)/2| ≤ e; rw [abs_div]; norm_num; linarith only [h,he]
    exact coordinates (gain G x t (hm t ht) hbig) (hcl true) (hcl false)
  have aux : ∀ i ≤ T, |a i+b i| ≤ 2*((i:ℝ)+1)*e ∧ |a i-b i| ≤ 2*((i:ℝ)+1)*e := by
    intro i; induction i with
    | zero =>
      intro _; constructor <;> norm_num <;> linarith only [abs_add_le (a 0) (b 0),abs_sub (a 0) (b 0),hclock true,hclock false,show a 0=clockPos (v 0) true from rfl,show b 0=clockPos (v 0) false from rfl]
    | succ i ih =>
      intro hi; obtain ⟨h₁,h₂⟩ := ih (by omega); obtain ⟨h₃,h₄⟩ := recur i (by omega)
      push_cast; constructor <;> nlinarith only [h₁,h₂,h₃,h₄]
  obtain ⟨h₁,h₂⟩ := aux t ht
  have hT := mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ T by exact_mod_cast ht) he
  intro j; cases j
  · change |b t| ≤ _; apply abs_le.mpr
    constructor <;> nlinarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,hT]
  · change |a t| ≤ _; apply abs_le.mpr
    constructor <;> nlinarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,hT]

end LongTails.Proofs.SeparableLogisticTimerMainGain

namespace LongTails.Proofs.SeparableLogisticTimerWholeGain

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerCharges
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerHelper
open LongTails.Proofs.SeparableLogisticTimerTrajectory
open LongTails.Proofs.SeparableLogisticTimerMainGain
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticClockRun

variable {k : ℕ}

noncomputable def mix {T : ℕ} : Path (E k) T →ₗ[ℝ] E k where
  toFun v := join (core (v 0)) (coord (v 0) 0) (coord (v 0) 1) (coord (v (Fin.last T)) 2)
  map_add' v w := by apply SeparableLogisticTimerSpace.eq <;> simp [Pi.add_apply]
  map_smul' a v := by apply SeparableLogisticTimerSpace.eq <;> simp [Pi.smul_apply]

noncomputable def profile (G : Frame k) (x : ℕ → Node G.F) (b : ℕ → State G.clock) (T t : ℕ) :=
  if t<T then main (slopes G (x (t+1))) else SeparableLogisticTimerBurnPrefix.deriv G b (t-T)

lemma private_eq (G : Frame k) (d : SeparableLogisticTimerGroups.Fixed k → ℝ) (v : E k) :
    coord (massD G d v) 2=coord v 2 := by simp [massD,private_zero]

lemma size (G : Frame k) (v : E k) (hg : G.g ≤ 1) {A N : ℝ} (hA : 1 ≤ A) (hN : 0 ≤ N)
    (hc : ‖centeredAt G v‖ ≤ 4*N) (hm : |meanAt G v| ≤ 4*A*N) (hp : ∀ j,|clockPos v j| ≤ 8*A*N)
    (hz : |coord v 2| ≤ N) : ‖v‖*G.g ≤ 64*A*N := by
  have top : core v=centeredAt G v+axial G v • axis G.F := by rw [centeredAt,axial,sub_add_cancel]
  have ht := norm_add_le (centeredAt G v) (axial G v • axis G.F)
  rw [← top,norm_smul,Real.norm_eq_abs,(projected G.F G.prob).1,mul_one] at ht
  have hcore : ‖core v‖*G.g ≤ 8*A*N := by
    change |G.g*axial G v| ≤ _ at hm; rw [abs_mul,abs_of_pos G.hg] at hm
    have hn := mul_le_mul hc hg G.hg.le (by positivity)
    nlinarith only [hm,hn,mul_le_mul_of_nonneg_right ht G.hg.le,mul_le_mul_of_nonneg_right hA hN]
  have htrue := hp true; change |coord v 0/2| ≤ _ at htrue; rw [abs_div] at htrue
  have hfalse := hp false; change |coord v 1/2| ≤ _ at hfalse; rw [abs_div] at hfalse
  norm_num at htrue hfalse
  have hx := mul_le_mul_of_nonneg_right (estimates v).2.2 G.hg.le
  have h₀ := mul_le_of_le_one_right (abs_nonneg (coord v 0)) hg
  have h₁ := mul_le_of_le_one_right (abs_nonneg (coord v 1)) hg
  have h₂ := mul_le_of_le_one_right (abs_nonneg (coord v 2)) hg
  nlinarith only [hx,hcore,h₀,h₁,h₂,htrue,hfalse,hz,mul_le_mul_of_nonneg_right hA hN,hN]

lemma estimate (G : Frame k) (x : ℕ → Node G.F) (b : ℕ → State G.clock) (T U : ℕ) (v : ℕ → E k)
    (hx : ∀ i < T,SeparableLogisticControlledTrace.Move G.F (x i) (x (i+1)))
    (hb : ∀ i < U,SeparableLogisticClockRun.Move G.clock (b i) (b (i+1)))
    (hg : G.g ≤ 1/2^200) (hbig : 2^18 ≤ G.F.b*G.F.M)
    (hstart : G.clock.h*G.g/128 ≤ (b U).A) (hU : (U:ℝ)*(G.clock.h*G.clock.s/256) ≤ G.clock.h)
    {e : ℝ} (he : 0 ≤ e) (hinit : ‖core (v 0)‖ ≤ e ∧ ∀ j,|clockPos (v 0) j| ≤ e) (hz : |coord (v (T+U)) 2| ≤ e)
    (hres : ∀ i < T+U,‖massD G (profile G x b T i) (v (i+1))-v i‖ ≤ e) (t : ℕ) (ht : t ≤ T+U) :
    ‖v t‖*G.g ≤ 64*Real.exp (2^182)*((T:ℝ)+U+1)*e := by
  let A := Real.exp (2^182)
  let N := ((T:ℝ)+U+1)*e
  have hA : 1 ≤ A := Real.one_le_exp (by positivity)
  have hn : 0 ≤ N := by dsimp only [N]; positivity
  have hg' : G.g ≤ 1 := by linarith only [hg]
  let m := 4*((T:ℝ)+1)*e
  have hmain (t : ℕ) (ht : t ≤ T) := SeparableLogisticTimerMainGain.stable G x T hx v he hinit.1 hinit.2
    (fun i hi => by simpa only [profile,ite_eq_left hi] using hres i (by omega)) hbig t ht
  have hz' (i : ℕ) (hi : i < T+U) : |coord (v i) 2| ≤ |coord (v (i+1)) 2|+e := by
    have h := ((estimates (massD G (profile G x b T i) (v (i+1))-v i)).2.1 2).trans (hres i hi)
    rw [coord_sub,private_eq,abs_sub_comm] at h
    linarith only [h,abs_sub_abs_le_abs_sub (coord (v i) 2) (coord (v (i+1)) 2)]
  have hpriv : ∀ j ≤ T+U,|coord (v (T+U-j)) 2| ≤ (j+1:ℕ)*e := by
    intro j; induction j with
    | zero => simpa using hz
    | succ j ih =>
      intro hj; have h := hz' (T+U-(j+1)) (by omega)
      rw [show T+U-(j+1)+1=T+U-j by omega] at h
      have hi := ih (by omega); push_cast at hi ⊢; linarith only [hi,h]
  have hzt := hpriv (T+U-t) (by omega)
  rw [Nat.sub_sub_self ht] at hzt
  have hzn : |coord (v t) 2| ≤ N := hzt.trans (mul_le_mul_of_nonneg_right (by
    have h : T+U-t+1 ≤ T+U+1 := by omega
    change ((T+U-t+1:ℕ):ℝ) ≤ (T:ℝ)+U+1; simpa only [Nat.cast_add,Nat.cast_one] using (Nat.cast_le.mpr h : ((T+U-t+1:ℕ):ℝ) ≤ ((T+U+1:ℕ):ℝ))) he)
  have hsmall : m+U*e ≤ 4*N := by dsimp only [m,N]; nlinarith only [mul_nonneg (Nat.cast_nonneg U (α := ℝ)) he]
  have hmb : m ≤ 4*N := by linarith only [hsmall,mul_nonneg (Nat.cast_nonneg U (α := ℝ)) he]
  have hu (v : E k) : ‖centeredAt G v‖ ≤ ‖core v‖ := by
    let w := join (core v) 0 0 0
    have h := (chord G w).2
    have he : ‖w‖=‖core v‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sq]; simp [w]
    rwa [he] at h
  have hsub (j : ℕ) (hj : j < U) : ‖massD G (SeparableLogisticTimerBurnPrefix.deriv G b j) (v (T+(j+1)))-v (T+j)‖ ≤ e := by
    have hh := hres (T+j) (by omega)
    simpa only [profile,ite_eq_right (show ¬T+j<T by omega),Nat.add_sub_cancel_left,Nat.add_assoc] using hh
  have hm := hmain T le_rfl
  have hb' (j : ℕ) (hj : j ≤ U) := SeparableLogisticTimerBurnPrefix.stable G b U hb (fun i => v (T+i)) he
    (by dsimp only [m]; positivity : 0 ≤ m) hg hstart hU (by
      simp only [Nat.add_zero]; exact ⟨hm.1,fun i => (hm.2 i).trans (by dsimp only [m]; nlinarith only [he,mul_nonneg (Nat.cast_nonneg T (α := ℝ)) he])⟩) hsub j hj
  have hnorm : ‖v t‖*G.g ≤ 64*A*N := by
    apply size G _ hg' hA hn _ _ _ hzn
    all_goals by_cases h : t ≤ T
    · exact ((hu _).trans (hmain t h).1).trans hmb
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
      rw [hj]; exact (hb' j (by omega)).1.trans hsmall
    · have hh := abs_real_inner_le_norm (core (v t)) (axis G.F)
      rw [(projected G.F G.prob).1,mul_one] at hh
      change |G.g*⟪core (v t),axis G.F⟫| ≤ _; rw [abs_mul,abs_of_pos G.hg]
      have hl := (mul_le_of_le_one_left (abs_nonneg _) hg').trans (hh.trans ((hmain t h).1.trans hmb))
      nlinarith only [hl,mul_le_mul_of_nonneg_right hA hn]
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
      rw [hj]; have hh := (hb' j (by omega)).2.1
      have hscale := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ A by linarith only [hA])
      change |meanAt G (v (T+j))| ≤ A*(m+U*e) at hh
      nlinarith only [hh,hscale]
    · intro i
      have hh := (hmain t h).2 i
      dsimp only [m] at hmb
      nlinarith only [hh,hmb,mul_le_mul_of_nonneg_right hA hn,he,mul_nonneg (Nat.cast_nonneg T (α := ℝ)) he]
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
      rw [hj]; intro i; have hh := (hb' j (by omega)).2.2 i
      have hscale := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ A by linarith only [hA])
      change |clockPos (v (T+j)) i| ≤ 2*(A*(m+U*e)) at hh
      nlinarith only [hh,hscale]
  dsimp only [N,A] at hnorm; nlinarith only [hnorm]

end LongTails.Proofs.SeparableLogisticTimerWholeGain

namespace LongTails.Proofs.SeparableLogisticTimerLinearSolve

open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerCharges
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerStep
open LongTails.Proofs.SeparableLogisticTimerTrajectory
open LongTails.Proofs.SeparableLogisticTimerWholeGain
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticClockRun

variable {k : ℕ}

def index (T t : ℕ) : Fin (T+1) := ⟨min t T,by omega⟩

lemma inject (G : Frame k) (x : ℕ → Node G.F) (b : ℕ → State G.clock) (T U : ℕ)
    (hx : ∀ i < T,SeparableLogisticControlledTrace.Move G.F (x i) (x (i+1)))
    (hb : ∀ i < U,SeparableLogisticClockRun.Move G.clock (b i) (b (i+1)))
    (hg : G.g ≤ 1/2^200) (hbig : 2^18 ≤ G.F.b*G.F.M)
    (hstart : G.clock.h*G.g/128 ≤ (b U).A) (hU : (U:ℝ)*(G.clock.h*G.clock.s/256) ≤ G.clock.h)
    {L : ℝ} (hcap : 64*Real.exp (2^182)*((T:ℝ)+U+1) ≤ L*G.g)
    (v : Path (E k) (T+U)) :
    ‖v‖ ≤ L*‖tangent mix (fun i => differential (row G) (fun j => G.clock.h*freq G j) (profile G x b T i.val)) v‖ := by
  let D := fun i : Fin (T+U) => differential (row G) (fun j => G.clock.h*freq G j) (profile G x b T i.val)
  let f := tangent mix D v
  let e := ‖f‖
  let y := fun i : ℕ => v (index (T+U) i)
  have epos : 0 ≤ e := norm_nonneg _
  have hm : ‖mix v‖ ≤ e := by
    have hh := norm_le_pi_norm f (Fin.last (T+U))
    change ‖pack (mix v) (fun z => D z (v z.succ)-v z.castSucc) (Fin.last (T+U))‖ ≤ e at hh
    rwa [pack_last] at hh
  have hlin (i : ℕ) (hi : i<T+U) : ‖massD G (profile G x b T i) (y (i+1))-y i‖ ≤ e := by
    let j : Fin (T+U) := ⟨i,hi⟩
    have hj : index (T+U) i=j.castSucc := Fin.ext (min_eq_left hi.le)
    have hj' : index (T+U) (i+1)=j.succ := Fin.ext (min_eq_left hi)
    have hh := norm_le_pi_norm f j.castSucc
    change ‖pack (mix v) (fun z => D z (v z.succ)-v z.castSucc) j.castSucc‖ ≤ _ at hh
    rw [pack_cast] at hh
    simpa only [y,hj,hj',D,SeparableLogisticTimerPhase.derivative_eq] using hh
  have h₀ : y 0=v 0 := rfl
  have hz : y (T+U)=v (Fin.last (T+U)) := by exact congrArg v (show index (T+U) (T+U)=Fin.last (T+U) from Fin.ext (min_self _))
  have hcore := ((estimates (mix v)).1.trans hm)
  change ‖core (v 0)‖ ≤ e at hcore
  have hclock (b : Bool) : |clockPos (y 0) b| ≤ e := by
    have hh := ((estimates (mix v)).2.1 (key b)).trans hm
    rw [h₀]; cases b
    · change |coord (v 0) 1| ≤ e at hh; change |coord (v 0) 1/2| ≤ e; rw [abs_div]; norm_num; linarith only [hh,epos]
    · change |coord (v 0) 0| ≤ e at hh; change |coord (v 0) 0/2| ≤ e; rw [abs_div]; norm_num; linarith only [hh,epos]
  have hpriv : |coord (y (T+U)) 2| ≤ e := by rw [hz]; exact ((estimates (mix v)).2.1 2).trans hm
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ L*e by
    have hp : 0 ≤ 64*Real.exp (2^182)*((T:ℝ)+U+1) := by positivity
    exact mul_nonneg (nonneg_of_mul_nonneg_left (hp.trans hcap) G.hg) epos)).mpr
  intro i
  have hi : i.val ≤ T+U := by omega
  have h := estimate G x b T U y hx hb hg hbig hstart hU epos ⟨hcore,hclock⟩ hpriv hlin i.val hi
  have hval : index (T+U) i.val=i := Fin.ext (min_eq_left hi)
  change ‖v (index (T+U) i.val)‖*G.g ≤ _ at h; rw [hval] at h
  apply le_of_mul_le_mul_right (a := G.g) _ G.hg
  nlinarith only [h,mul_le_mul_of_nonneg_right hcap epos]

end LongTails.Proofs.SeparableLogisticTimerLinearSolve

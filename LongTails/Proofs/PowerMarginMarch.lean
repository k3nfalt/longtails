import LongTails.Proofs.PowerMarginWindow
import LongTails.Algorithms.PowerMarginEscalation

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginMovement

open PowerMarginTrials PowerMarginBatch PowerMarginSlope PowerMarginCone
open PowerMarginIsotropy PowerMarginDensity DuelingReferenceDrift

variable {d L K n : ℕ} {x y : Ball d} {l : ℝ} {W : Grid d L K → Point d}
variable (p : Kernel (Pair d)) {u : Trial (Pair d) (Point d)}
variable {g : Point d} {A η B : ℝ}

lemma magnitude (hk : 0 < K) :
    ‖mean (fieldAt p x y l W)‖^2 ≤ (2*(L:ℝ))^2 := by
  let F := fieldAt p x y l W
  let w := mean F
  have he : ‖w‖^2 = ∑ i, prob i*(F i*⟪vec i,w⟫) := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ i, (prob i*F i) • vec i,w⟫ = _
    simp only [sum_inner,real_inner_smul_left,mul_assoc]
  have hv := moment (d := d) (L := L) hk w
  have hb (i) : 2*‖w‖^2*(F i*⟪vec i,w⟫) ≤ (‖w‖^2)^2 + ⟪vec i,w⟫^2 := by
    have hf : |F i| ≤ 1 := field_bound p i
    have hh := pow_le_pow_left₀ (abs_nonneg _) hf 2
    rw [sq_abs,one_pow] at hh
    nlinarith only [sq_nonneg (‖w‖^2 - F i*⟪vec i,w⟫),mul_le_mul_of_nonneg_right hh (sq_nonneg ⟪vec i,w⟫)]
  by_cases hz : w = 0
  · change ‖w‖^2 ≤ _
    simp [hz]
  have hn := norm_pos_iff.mpr hz
  have hh := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hb i) (prob_pos i).le
  simp only [mul_add,sum_add_distrib,← sum_mul,prob_total,one_mul,
    show ∀ i : Grid d L K, ∀ a, prob i*(2*‖w‖^2*a) = 2*‖w‖^2*(prob i*a) by intros; ring,
    ← mul_sum,← he] at hh
  change ‖w‖^2 ≤ _
  apply le_of_mul_le_mul_right _ (pow_pos hn 2)
  linarith only [hh,hv]

lemma batch_linear (hu : ∀ v : Point d, bill p 0 (fun z => ⟪z,v⟫) u = ⟪g,v⟫)
    (v : Point d) (n : ℕ) :
    bill p 0 (fun z => ⟪z,v⟫) (batch u n) = n*⟪g,v⟫ := by
  induction n with
  | zero => simp [batch,bill]
  | succ n ih =>
    rw [batch,bind_bill,Nat.cast_succ]
    simp only [map_bill,inner_add_left]
    have hh (x : Point d) : bill p 0 (fun y => ⟪x,v⟫+⟪y,v⟫) (batch u n) = ⟪x,v⟫+n*⟪g,v⟫ := by
      simp_rw [add_comm ⟪x,v⟫,offset,ih]
    simp_rw [hh,offset,hu]
    ring

lemma batch_moment (hu : ∀ v : Point d, bill p 0 (fun z => ⟪z,v⟫) u = ⟪g,v⟫)
    (hn : bill p 0 (fun z => ‖z‖^2) u ≤ A^2) (hg : ‖g‖^2 ≤ B^2)
    (h : A^2 ≤ n*B^2) :
    bill p 0 (fun z => ‖z‖^2) (batch u n) ≤ 2*(n:ℝ)^2*B^2 := by
  have hv := norm_variance p hu hn n
  have hh := affine p 0 (fun z => ‖z‖^2) (fun z => ⟪z,g⟫) (batch u n)
    1 (-(2*n)) ((n:ℝ)^2*‖g‖^2) 0
  simp only [one_mul,mul_zero,add_zero,batch_linear p hu,real_inner_self_eq_norm_sq] at hh
  simp only [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    mul_pow] at hv
  simp_rw [show ∀ x : ℝ, -(2*n:ℝ)*x = -(2*(n*x)) by intro; ring,← sub_eq_add_neg] at hh
  rw [hh] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hg (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

lemma progress (hu : ∀ v : Point d, bill p 0 (fun z => ⟪z,v⟫) u = ⟪g,v⟫)
    (hn : bill p 0 (fun z => ‖z‖^2) u ≤ A^2) (hg : ‖g‖^2 ≤ B^2)
    (h : A^2 ≤ n*B^2) (hn₀ : 0 < n) (hB : 0 < B)
    (x z : Ball d) (hη : 0 < η) (hd : η ≤ ⟪g,x.val-z.val⟫) :
    let s := η/(2*n*B^2)
    bill p 0 (fun v => ‖(retract (x.val-s • v)).val-z.val‖^2) (batch u n) +
      η^2/(2*B^2) ≤ ‖x.val-z.val‖^2 := by
  intro s
  have hn' : (0:ℝ) < n := by positivity
  have hs : 0 < s := by unfold s; positivity
  let w := x.val-z.val
  have hh (v : Point d) : ‖(retract (x.val-s • v)).val-z.val‖^2 ≤
      s^2*‖v‖^2+ (-(2*s))*⟪v,w⟫+‖w‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (OracleTemplate.norm_clip_sub_le
      (by norm_num : (0:ℝ) ≤ 1) (norm_ball z.property) _) 2).trans_eq ?_
    rw [sub_right_comm,norm_sub_sq_real,real_inner_smul_right,real_inner_comm v (x.val-z.val),
      norm_smul,Real.norm_of_nonneg hs.le,mul_pow]
    unfold w
    ring
  have ht := affine p 0 (fun v => ‖v‖^2) (fun v => ⟪v,w⟫) (batch u n) (s^2) (-(2*s)) (‖w‖^2) 0
  simp only [mul_zero,add_zero,batch_linear p hu] at ht
  have hi := (mono p 0 _ _ (batch u n) hh).trans_eq ht
  have he : s^2*(2*(n:ℝ)^2*B^2) - 2*s*(n*η) + η^2/(2*B^2) = 0 := by
    unfold s
    field_simp
    ring
  change η ≤ ⟪g,w⟫ at hd
  change _ ≤ ‖w‖^2
  linarith only [hi,he,mul_le_mul_of_nonneg_left (batch_moment p hu hn hg h) (sq_nonneg s),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ s*n by positivity)]

end LongTails.Proofs.PowerMarginMovement

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginAdvance

open PowerMarginWindow PowerMarginTrials PowerMarginBatch PowerMarginSlope PowerMarginMixture
open PowerMarginLocal PowerMarginCalibration DuelingReferenceDrift PowerMarginCone
open PowerMarginWalk PowerMarginDraw PowerMarginRay

variable {d m : ℕ} {A δ T H r l : ℝ} {q : Design}
variable {x y z : Ball d} {f : Point d → ℝ} {ψ : ℝ → ℝ} {p : Kernel (Pair d)}
variable (M : Model p f ψ q.κ q.β H) (R : Response q.κ q.β H q.a)
variable (G : GridData d q.L q.K m A δ q.σ q.τ T)
variable (D : Ready q.a r l f x y) (P : Narrow q.L q.K q.σ f x (2*r/q.a))

structure Late (q : Design) (A r δ : ℝ) : Prop where
  pos : 0 < q.Δ
  small : q.Δ ≤ 1
  fine : δ ≤ q.a^6*min r q.Δ
  error : 8*A*δ ≤ rate q r
  group : 0 < q.group
  big : A^2 ≤ q.group*(2*(q.L:ℝ))^2
  rounds : 128*(2*(q.L:ℝ))^2 ≤ q.rounds*(rate q r)^2

lemma factor {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/64) (n : ℕ) : a^(n+1) ≤ a :=
  PowerMarginBoost.pow_le ha hu n

include R in
lemma weight_bounds (hr : 0 < r) (hΔ : 0 < q.Δ) : weight q r ∈ Set.Ioc (0:ℝ) (1/2) := by
  have ha := R.pos
  unfold LongTails.Algorithms.PowerMarginEscalation.weight
  refine ⟨by positivity,(div_le_iff₀ hr).mpr ?_⟩
  exact mul_le_mul (by linarith [R.small,show q.a^8 ≤ q.a from factor ha R.small 7])
    (min_le_left _ _) (by positivity) (by norm_num)

include R in
lemma point_eq (hr : 0 < r) (hΔ : 0 < q.Δ) (x v : Ball d) :
    (LongTails.Algorithms.PowerMarginEscalation.inner q r x v).val = ((1-weight q r)/(1+weight q r)) • (center q x v).val := by
  obtain ⟨ht,ht'⟩ := weight_bounds R hr hΔ
  apply retract_eq
  apply mem_ball
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
  exact (mul_le_of_le_one_right (by exact div_nonneg (by linarith) (by linarith))
    (norm_ball (center q x v).property)).trans ((div_le_one (by linarith)).mpr (by linarith))

include M R in
lemma interpolated (x v : Ball d) (hr : 0 < r)
    (hv : f (line x v (1/4)).val - f x.val ≤ 2*r/q.a) :
    f (center q x v).val ≤ f x.val+q.a^2*r/4 := by
  have ha := R.pos
  have hh : q.a^4 ≤ q.a := factor ha R.small 3
  have hu : 4*q.a^4 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,by linarith [R.small]⟩
  have he := line_upper M.convex x (line x v (1/4)) hu
  rw [compose x v (by constructor <;> norm_num) hu,show 1/4*(4*q.a^4) = q.a^4 by ring] at he
  have hi : 4*q.a^4*(2*r/q.a) ≤ q.a^2*r/4 := by field_simp; linarith [R.small]
  unfold center
  linarith only [he,hi,mul_le_mul_of_nonneg_left hv hu.1]

variable (J : Late q A r δ)

include M R G D P J in
lemma descent (hgap : f z.val+q.Δ ≤ f x.val)
    (v : Ball d) (hv : f (line x v (1/4)).val - f x.val ≤ 2*r/q.a)
    (hc : f x.val - f (LongTails.Algorithms.PowerMarginEscalation.inner q r x v).val ≤ q.a^6*min r q.Δ) :
    let g := mean (fieldAt p x y l (cloud q r x v))
    rate q r ≤ ⟪g,v.val-z.val⟫ := by
  intro g
  have ha := R.pos
  have hr := D.pos
  have hΔ := J.pos
  have hτ := G.radius
  have hs : q.a^4 ≤ q.a := factor ha R.small 3
  have ha' : q.a^4 ≤ 1 := by linarith [R.small]
  have he : q.a^2 ≤ 1/64 := (factor ha R.small 1).trans R.small
  have ht := weight_bounds R hr hΔ
  have hd : 0 < min r q.Δ := by positivity
  let b := 2*(q.a^6*min r q.Δ)
  have hz : f (center q x z).val+6*b ≤ f x.val := by
    have hh := line_upper M.convex x z (show q.a^4 ∈ Set.Icc (0:ℝ) 1 from ⟨by positivity,ha'⟩)
    unfold center b
    linarith only [hh,mul_le_mul_of_nonneg_left hgap (show 0 ≤ q.a^4 by positivity),
      mul_le_mul_of_nonneg_left (min_le_right r q.Δ) (show 0 ≤ q.a^4 by positivity),
      mul_le_mul_of_nonneg_right he (show 0 ≤ q.a^4*min r q.Δ by positivity),
      show 0 < q.a^4*min r q.Δ by positivity]
  have h₀ : 0 < rate q r := by unfold rate; positivity
  have h₁ : rate q r ≤ 1 := by
    have hh : q.a^15*q.τ*(min r q.Δ)^2 ≤ 1*1*1^2 := by
      have ht' : q.a^15 ≤ 1 := by
        have : q.a^15 ≤ q.a := factor ha R.small 14
        linarith [R.small]
      have := G.rad_le
      have : min r q.Δ ≤ 1 := (min_le_right _ _).trans J.small
      gcongr
    unfold rate
    linarith
  have h₂ : weight q r*(2*r/q.a) ≤ q.a^6*min r q.Δ/4 := by
    unfold LongTails.Algorithms.PowerMarginEscalation.weight
    field_simp
    linarith [R.small]
  have h₃ : 16*(q.a^6*min r q.Δ) ≤ q.a^2*r := by
    linarith only [mul_le_mul_of_nonneg_left (min_le_left r q.Δ) (show 0 ≤ q.a^6 by positivity),
      mul_le_mul_of_nonneg_right (hs.trans R.small) (show 0 ≤ q.a^2*r by positivity),
      show 0 < q.a^2*r by positivity]
  rw [point_eq R hr hΔ] at hc
  have he' : 2*rate q r ≤ weight q r*q.τ*b*(q.a*r) := by
    unfold rate LongTails.Algorithms.PowerMarginEscalation.weight b
    field_simp
    norm_num
  have hh := direction M R G D P (center q x v).property (center q x z).property ht.1 ht.2
    (interpolated M R x v hr hv) (by linarith only [hc]) (by positivity) h₂ J.fine h₃
    le_rfl hz (cloud q r x v) (fun _ => rfl) h₁ he' J.error
  have hu : q.a^4 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,ha'⟩
  change rate q r ≤ ⟪g,(line x v (q.a^4)).val-(line x z (q.a^4)).val⟫ at hh
  rw [line_eq _ _ hu,line_eq _ _ hu,add_sub_add_left_eq_sub,← smul_sub,real_inner_smul_right] at hh
  exact hh.trans (mul_le_of_le_one_left (nonneg_of_mul_nonneg_right (h₀.le.trans hh)
    (by positivity : 0 < q.a^4)) ha')

include M R G D P J in
lemma movement (hgap : f z.val+q.Δ ≤ f x.val)
    (v : Ball d) (hv : f (line x v (1/4)).val - f x.val ≤ 2*r/q.a)
    (hc : f x.val - f (LongTails.Algorithms.PowerMarginEscalation.inner q r x v).val ≤ q.a^6*min r q.Δ) :
    bill p 0 (fun w => ‖w.val-z.val‖^2) (move q r x y l v) +
      (rate q r)^2/(2*(2*(q.L:ℝ))^2) ≤ ‖v.val-z.val‖^2 := by
  have hl : 0 < (q.L:ℝ) := by linarith [G.side]
  have ha := R.pos
  have ht := G.radius
  have hΔ := J.pos
  have hr := D.pos
  have hh : √d*q.L ≤ A := by linarith [G.width,G.base]
  rw [move,map_bill]
  exact PowerMarginMovement.progress p (linear p) (sample_moments p (0:Point d) G.grid hh).1
    (PowerMarginMovement.magnitude p G.grid) J.big J.group (by positivity)
    v z (by unfold rate; positivity) (descent M R G D P J hgap v hv hc)

end LongTails.Proofs.PowerMarginAdvance

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginMarch

open PowerMarginWindow PowerMarginTrials PowerMarginBatch PowerMarginSlope PowerMarginMixture
open PowerMarginLocal PowerMarginCalibration DuelingReferenceDrift PowerMarginCone
open PowerMarginWalk PowerMarginDraw PowerMarginRay

variable {d m : ℕ} {A δ T H r l : ℝ} {q : Design}
variable {x y z : Ball d} {f : Point d → ℝ} {ψ : ℝ → ℝ} {p : Kernel (Pair d)}
variable (M : Model p f ψ q.κ q.β H) (R : Response q.κ q.β H q.a)
variable (G : GridData d q.L q.K m A δ q.σ q.τ T)
variable (D : Ready q.a r l f x y) (P : Narrow q.L q.K q.σ f x (2*r/q.a))
open PowerMarginAdvance PowerMarginBoost Trial
variable {h e : ℝ} {F : Exit d → ℝ}

lemma bounded {X : Type} (u : Trial (Pair d) X) {G : X → ℝ} (hh : ∀ i, G i ≤ 1) :
    bill p 0 G u ≤ 1 := (mono p 0 G (fun _ => 1) _ hh).trans_eq (constant p _ _)

lemma move_depth (v : Ball d) : (move q r x y l v).depth ≤ q.group := by
  rw [move,map_depth]
  exact batch_depth sample_depth _

lemma march_depth (n : ℕ) (v : Ball d) : (march q r x y l n v).depth ≤ n*(3*q.group) := by
  induction n generalizing v with
  | zero => simp [march,depth]
  | succ n ih =>
    rw [march,Nat.succ_mul,show n*(3*q.group)+3*q.group =
      q.group+(q.group+(q.group+n*(3*q.group))) by omega]
    refine (bind_depth _ _ ?_).trans (Nat.add_le_add_right (test_depth _ _) _)
    intro b
    split
    · exact Nat.zero_le _
    refine (bind_depth _ _ ?_).trans (Nat.add_le_add_right (test_depth _ _) _)
    intro b'
    split
    · exact Nat.zero_le _
    exact (bind_depth _ _ ih).trans (Nat.add_le_add_right (move_depth _) _)

lemma quarter (x v : Ball d) :
    path f x (line x v (1/3)) (3/4) = f (line x v (1/4)).val := by
  unfold path
  rw [compose x v (by constructor <;> norm_num) (by constructor <;> norm_num),
    show (1:ℝ)/3*(3/4)=1/4 by norm_num]

structure ExitLoss (f : Point d → ℝ) (x : Ball d) (r h : ℝ) (F : Exit d → ℝ) : Prop where
  le : ∀ w, F w ≤ 1
  low : ∀ v : Ball d, f v.val+h ≤ f x.val → F (.inl v) ≤ 0
  high : ∀ v, f x.val+2*r ≤ path f x v (3/4) → F (.inr v) ≤ 0

variable (J : Late q A r δ) (B : ExitLoss f x r h F)
    (Sh : Sample q.κ q.β (2*r/q.a) e q.group)
    (Sl : Sample q.κ q.β (q.a^6*min r q.Δ) e q.group)

include M R G D P J B Sh Sl in
lemma march_bill (hgap : f z.val+q.Δ ≤ f x.val)
    (v₀ : Ball d) (hh : h ≤ q.a^7*min r q.Δ) (he : 2*q.rounds*e ≤ 1 ∧ 8 ≤ q.rounds) :
    bill p 0 F (march q r x y l q.rounds v₀) ≤ 1/4 := by
  have ha := R.pos
  have hL : 0 < (q.L:ℝ) := by linarith [G.side]
  let N := (q.rounds:ℝ)
  have hN : 0 < N := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) J.rounds) (sq_nonneg _)
  let c := (rate q r)^2/(2*(2*(q.L:ℝ))^2)
  have hc : 64 ≤ N*c := by
    unfold N c
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [J.rounds]
  let V (n : ℕ) (v : Ball d) := ‖v.val-z.val‖^2/32 + (N+1-n)/N
  have he₀ := (by positivity : 0 ≤ 2*exp (-(q.group:ℝ)*(q.κ*(2*r/q.a)^q.β/4)^2/8)).trans Sh.error
  have hi (n : ℕ) (hn : n ≤ q.rounds) (v : Ball d) :
      bill p 0 F (march q r x y l n v) ≤ V n v := by
    induction n generalizing v with
    | zero =>
      simp only [march,bill,V,Nat.cast_zero,sub_zero]
      exact (B.le _).trans ((one_le_div hN |>.mpr (by linarith : N ≤ N+1)).trans
        (le_add_of_nonneg_left (by positivity)))
    | succ n ih =>
      let C := V (n+1) v
      let w := LongTails.Algorithms.PowerMarginEscalation.inner q r x v
      let u := (move q r x y l v).bind (march q r x y l n)
      have hc₀ : 0 ≤ C-2*e := by
        unfold C V
        apply sub_nonneg.mpr
        refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
        rw [le_div_iff₀ hN]
        have ht : ((n+1:ℕ):ℝ) ≤ N := Nat.cast_le.mpr hn
        have h : 2*N*e ≤ 1 := he.1
        linarith only [ht,h]
      have hmove (h₁ : f (line x v (1/4)).val-f x.val ≤ 2*r/q.a)
          (h₂ : f x.val-f w.val ≤ q.a^6*min r q.Δ) : bill p 0 F u + 2*e ≤ C := by
        unfold u
        rw [bind_bill]
        refine le_trans (add_le_add (mono p 0 _ (V n) _ (ih (by omega))) le_rfl) ?_
        have hm := movement M R G D P J hgap v h₁ h₂
        let d' := fun a : Ball d => ‖a.val-z.val‖^2
        have h₃ : bill p 0 (V n) (move q r x y l v) =
            1/32*bill p 0 d' (move q r x y l v) + (N+1-n)/N := by
          have hV : V n = fun z => 1/32*d' z + (N+1-n)/N := by funext z; unfold V d'; ring
          rw [hV,offset,← mul_zero (1/32:ℝ),PowerMarginTrials.smul,mul_zero]
        have h₄ : 1/N+2*e ≤ c/32 := by
          apply le_of_mul_le_mul_left _ hN
          rw [mul_add,mul_one_div,div_self hN.ne']
          have he : 2*N*e ≤ 1 := he.1
          linarith only [hc,he]
        have h₅ : (N+1-(n+1:ℝ))/N = (N+1-n)/N-1/N := by ring
        rw [h₃]
        change bill p 0 d' _ + c ≤ d' v at hm
        change _ ≤ d' v/32 + (N+1-↑(n+1:ℕ))/N
        rw [Nat.cast_succ,h₅]
        linarith only [hm,h₄]
      rw [march,bind_bill]
      refine le_trans (test_bill M R Sh _ _ _ (B := C-e) ?_ ?_ ?_ ?_) (by change C-e+e ≤ C; linarith)
      · linarith only [hc₀,he₀]
      · intro b; exact bounded _ B.le
      · intro h₁
        simp only [ite_true,bill]
        have ht : q.a*(2*r/q.a) = 2*r := by field_simp
        rw [ht] at h₁
        exact (B.high _ (by rw [quarter]; linarith)).trans (by linarith only [hc₀,he₀])
      · intro h₁
        simp only [Bool.false_eq_true,ite_false,bind_bill]
        refine le_trans (test_bill M R Sl _ _ _ (B := C-2*e) hc₀ ?_ ?_ ?_) (by linarith)
        · intro b; exact bounded _ B.le
        · intro h₂
          simp only [ite_true,bill]
          apply le_trans _ hc₀
          apply B.low
          linarith only [hh,h₂]
        · intro h₂
          simp only [Bool.false_eq_true,ite_false]
          exact le_sub_iff_add_le.mpr (hmove h₁ h₂)
  refine (hi q.rounds le_rfl v₀).trans ?_
  have hh₀ := (norm_sub_le v₀.val z.val).trans (by linarith [norm_ball v₀.property,norm_ball z.property] :
    ‖v₀.val‖ + ‖z.val‖ ≤ 2)
  have hlast : (N+1-q.rounds)/N ≤ 1/8 := by
    rw [div_le_iff₀ hN]
    unfold N
    linarith [show (8:ℝ) ≤ q.rounds by exact_mod_cast he.2]
  unfold V
  linarith only [hlast,pow_le_pow_left₀ (norm_nonneg _) hh₀ 2]

end LongTails.Proofs.PowerMarginMarch

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginAttempt

open PowerMarginWindow PowerMarginTrials PowerMarginBatch PowerMarginSlope PowerMarginMixture
open PowerMarginLocal PowerMarginCalibration DuelingReferenceDrift PowerMarginCone
open PowerMarginWalk PowerMarginDraw PowerMarginRay

variable {d m : ℕ} {A δ T H r l : ℝ} {q : Design}
variable {x y z : Ball d} {f : Point d → ℝ} {ψ : ℝ → ℝ} {p : Kernel (Pair d)}
variable (M : Model p f ψ q.κ q.β H) (R : Response q.κ q.β H q.a)
variable (G : GridData d q.L q.K m A δ q.σ q.τ T)
variable (D : Ready q.a r l f x y) (P : Narrow q.L q.K q.σ f x (2*r/q.a))
open PowerMarginAdvance PowerMarginBoost PowerMarginMarch Trial
variable {h e : ℝ} {F : Exit d → ℝ}

structure Size (q : Design) (A r : ℝ) : Prop where
  pos : 0 < q.size
  count : 64*((2*(q.L:ℝ))^2 + (128*r/(q.a*q.Δ))^2*A^2) ≤
    q.size*(q.a^5*q.τ*q.Δ*r/256)^2

variable (B : ExitLoss f x r h F)

lemma boost_depth : (boost q x y l).depth ≤ q.size := by
  rw [boost,map_depth]
  exact batch_depth sample_depth _

include M R G D P B in
lemma boost_bill (E : Early x z f q.a r q.Δ δ q.τ A) (S : Size q A r) :
    bill p 0 F (boost q x y l) ≤ 1/4 := by
  let W : Grid d q.L q.K → Point d := boostPoints q
  let g := mean (fieldAt p x y l W)
  have hW (i) : W i = (q.a^4/8) • (q.τ • vec i) := rfl
  have hh := PowerMarginBoost.magnitude M R G D P hW E
  have ha := R.pos
  have hr := D.pos
  have ht := G.radius
  have hΔ := E.pos
  have hp : 0 < q.a^5*q.τ*q.Δ*r/256 := by positivity
  have hg : 0 < ‖g‖ := hp.trans_le hh
  have hn := sample_moments (x := x) (y := y) (l := l) (W := W)
    p g G.grid (show √d*q.L ≤ A by linarith [G.width,G.base])
  have hc : 128*r/(q.a*q.Δ) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ ha).mp (PowerMarginBoost.small R E),mul_pos ha hΔ]
  rw [boost,map_bill,← zero_add (1/4:ℝ)]
  refine cone_bill p (linear p) hn.1 hn.2 hg S.pos (by positivity) hc
    (S.count.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hh 2) (Nat.cast_nonneg _)))
    _ (fun _ => B.le _) _ le_rfl ?_
  intro v hv
  apply B.high
  rw [quarter]
  have hu := mt (PowerMarginBoost.shallow M R G D P hW E
    (LongTails.Algorithms.PowerMarginBatch.unit v)) (not_le.mpr hv)
  linarith only [hu,show 2*r ≤ 2*r/q.a by
    rw [le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left R.small hr.le,hr]]

end LongTails.Proofs.PowerMarginAttempt

end

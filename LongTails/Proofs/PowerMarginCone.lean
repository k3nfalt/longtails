import LongTails.Proofs.PowerMarginTranslation
import LongTails.Algorithms.PowerMarginEscalation
import LongTails.Proofs.PowerMarginCalibration

section

open Real Finset LongTails.Algorithms.PowerMarginProbes
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginSlope

open PowerMarginTranslation PowerMarginDensity PowerMarginLattice PowerMarginDrift
open PowerMarginConcentration

variable {d L K m : ℕ} {A δ η : ℝ} {v : Point d} (H : Mesh d L K m A δ)
variable {u : Grid d L K → ℝ}

noncomputable def mean (u : Grid d L K → ℝ) := ∑ i, (prob i*u i) • vec i

include H in
lemma transport (_hv : ‖v‖ ≤ 2) (hu : ∀ i, |u i| ≤ 1)
    {y : Grid d L K} (hy : Step m A δ v y) :
    A*m*(∑ i, prob i*(u (i+y)-u i)) ≤ ⟪mean u,v⟫ + 5*A*δ := by
  have ha : 0 < A := by linarith [H.base]
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr H.count
  have he : (∑ i, prob i*(u (i+y)-u i)) = ∑ i, (prob (i-y)-prob i)*u i := by
    simp only [mul_sub,sub_mul,sum_sub_distrib]
    congr 1
    simpa using (Equiv.sum_comp (Equiv.addRight y) (fun i => prob (i-y)*u i))
  rw [he,mean,sum_inner,← sub_le_iff_le_add']
  have hh := mul_le_mul_of_nonneg_left (taylor H hy) ha.le
  rw [← mul_assoc,mul_sum] at hh
  rw [mul_sum,← sum_sub_distrib]
  refine (sum_le_sum fun i _ => ?_).trans (hh.trans_eq (by ring))
  rw [real_inner_smul_left]
  set b := prob (i-y)-prob i-prob i*(⟪vec i,v⟫/A/m)
  have he₁ : b*u i ≤ |b| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (hu i))
  have hi := mul_le_mul_of_nonneg_left he₁ (mul_pos ha hm).le
  refine le_trans (le_of_eq ?_) hi
  unfold b
  field_simp

include H in
lemma drift (hv : ‖v‖ ≤ 2) (hu : ∀ i, |u i| ≤ 1)
    (b : Grid d L K → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hb₁ : m * (∑ i, prob i*b i) ≤ δ) (hd : 8*A*δ ≤ η)
    (hr : ∀ y, Step m A δ v y → ∀ i, escape i < 2 → b i < 4 →
      2*η ≤ A*m*(u (i+y)-u i)) (hη : η ≤ 1) :
    η ≤ ⟪mean u,v⟫ := by
  have ha : 0 < A := by linarith [H.base]
  have hm : (1:ℝ) ≤ m := by exact_mod_cast H.count
  have ha' : 1 ≤ A*m := one_le_mul_of_one_le_of_one_le (by linarith [H.base]) hm
  obtain ⟨y,hy⟩ := step_exists H hv
  have h (i) : 2*η ≤ A*m*(u (i+y)-u i) + A*m*(2*escape i+b i) := by
    by_cases hh : escape i < 2 ∧ b i < 4
    · exact (hr y hy i hh.1 hh.2).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (by linarith only [escape_nonneg i,hb i])))
    have h₁ : 2 ≤ u (i+y)-u i + (2*escape i+b i) := by
      push Not at hh
      rcases le_or_gt 2 (escape i) with h|h
      · linarith only [(abs_le.mp (hu (i+y))).1,(abs_le.mp (hu i)).2,hb i,h]
      · linarith only [(abs_le.mp (hu (i+y))).1,(abs_le.mp (hu i)).2,escape_nonneg i,hh h]
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ A*m by positivity),ha',hη]
  have he := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (prob_pos i).le
  simp only [mul_add,sum_add_distrib,← sum_mul,prob_total,one_mul,
    show ∀ i : Grid d L K, ∀ a, prob i*(A*m*a) = A*m*(prob i*a) by intros; ring,
    show ∀ i : Grid d L K, prob i*(2*escape i) = 2*(prob i*escape i) by intros; ring,
    ← mul_sum] at he
  have ht := (mul_le_mul_of_nonneg_left escape_bound (Nat.cast_nonneg (α := ℝ) m)).trans H.boundary
  linarith only [he,hd,transport H hv hu hy,mul_le_mul_of_nonneg_left ht ha.le,
    mul_le_mul_of_nonneg_left hb₁ ha.le]

variable {G : NNReal} {f : Point d → ℝ} {x z : Point d} {t σ ε : ℝ}

lemma tilt (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d))
    {U : Point d} (hU : U ∈ Ball d) (hz : z ∈ Ball d) (ht : 0 < t) (ht' : t ≤ 1/2)
    {w : Point d} (hw : ‖w‖ < 1) (he : w = (1-t) • x + t • U)
    (hε : 0 ≤ ε) (h₀ : f z + 4*ε ≤ f w) (h₁ : t*(f U-f w) ≤ ε) :
    ∃ g : Point d, ‖g‖ ≤ G ∧ 2*ε ≤ ⟪g,x-z⟫ ∧ ∀ a ∈ Ball d, f w + ⟪g,a-w⟫ ≤ f a := by
  obtain ⟨g,hn,hs⟩ := subgradient hf hl hw
  refine ⟨g,hn,?_,hs⟩
  have hu := hs _ hU
  have hz' := hs _ hz
  rw [inner_sub_right] at hu hz'
  have hh := mul_le_mul_of_nonneg_left hu ht.le
  have hi : ⟪g,w⟫ = (1-t)*⟪g,x⟫ + t*⟪g,U⟫ := by
    rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rw [inner_sub_right]
  apply le_of_mul_le_mul_left _ (show 0 < 1-t by linarith)
  linarith only [hh,mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 1-t by linarith),h₁,hi,mul_le_mul_of_nonneg_left hz' (show 0 ≤ 1-t by linarith),
    mul_nonneg (sub_nonneg.mpr ht') hε]

end LongTails.Proofs.PowerMarginSlope

end

section

open Real Finset LongTails.Algorithms.PowerMarginProbes
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginSensitivity
open PowerMarginTranslation PowerMarginDensity PowerMarginLattice PowerMarginDrift PowerMarginSlope

variable {d L K m : ℕ} {A δ η : ℝ} {v : Point d} (H : Mesh d L K m A δ)
variable {G : NNReal} {f : Point d → ℝ} {x z : Point d} {t σ ε : ℝ}

lemma nearby (hG : (G:ℝ) ≤ 1) (hl : LipschitzOnWith G f (Ball d))
    {u w : Point d} (hu : ‖u‖ < 1) (hw : ‖w‖ < 1) (hd : ‖u-w‖ ≤ ε) :
    |f u-f w| ≤ ε := by
  have h := hl.dist_le_mul _ (mem_closedBall_zero_iff.mpr hu.le) _ (mem_closedBall_zero_iff.mpr hw.le)
  rw [Real.dist_eq,dist_eq_norm] at h
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hG).trans hd)

include H in
lemma translated (hG : (G:ℝ) ≤ 1) (hf : ConvexOn ℝ (Ball d) f)
    (hl : LipschitzOnWith G f (Ball d)) (hz : z ∈ Ball d)
    (ht : 0 < t) (ht' : t ≤ 1/2) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hε : 0 < ε) (hd : δ ≤ ε) (W : Grid d L K → Point d)
    (hW : ∀ i, W i = (1-t) • x + t • (σ • vec i))
    (hI : ∀ i, ‖W i‖ < 1) {i y : Grid d L K} (hi : escape i < 2)
    (hy : Step m A δ (x-z) y) (hU : σ • vec i ∈ Ball d)
    (h₀ : f z + 4*ε ≤ f (W i)) (h₁ : t*(f (σ • vec i)-f (W i)) ≤ ε) :
    t*σ*ε ≤ A*m*(f (W (i+y))-f (W i)) ∧ |f (W (i+y))-f (W i)| ≤ δ := by
  obtain ⟨g,hg,hg',hs⟩ := tilt hf hl hU hz ht ht' (hI i) (hW i) hε.le h₀ h₁
  have ha : 3 ≤ A := H.base
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr H.count
  have hp : 0 < A*m := by exact mul_pos (by linarith) hm
  have he : W (i+y)-W i = (t*σ) • vec y := by
    have hh := shifted H hy i hi 1 H.count
    rw [one_smul,Nat.cast_one,one_smul] at hh
    rw [hW,hW,hh,smul_add,smul_add,mul_smul]
    abel
  have hgn := hg.trans hG
  have hm₁ := (abs_real_inner_le_norm g _).trans (mul_le_mul hgn hy.approx (norm_nonneg _) zero_le_one)
  rw [inner_sub_right,real_inner_smul_right] at hm₁
  have hn : ε ≤ A*m*⟪g,vec y⟫ := by linarith only [hd,(abs_le.mp hm₁).1,hg']
  have hh := hs _ (mem_closedBall_zero_iff.mpr (hI (i+y)).le)
  rw [he,real_inner_smul_right] at hh
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hn (mul_pos ht hσ).le,
      mul_le_mul_of_nonneg_left hh hp.le]
  apply nearby hG hl (hI _) (hI _)
  rw [he,norm_smul,Real.norm_of_nonneg (mul_pos ht hσ).le]
  have htσ : t*σ ≤ 1 := (mul_le_of_le_one_right ht.le hσ').trans (by linarith)
  refine (mul_le_of_le_one_left (norm_nonneg _) htσ).trans ?_
  apply le_of_mul_le_mul_left _ hm
  apply le_of_mul_le_mul_left _ (by linarith : 0 < A)
  linarith only [hy.size,mul_le_mul_of_nonneg_left H.small (by linarith : 0 ≤ A),ha]

include H in
lemma signal (hG : (G:ℝ) ≤ 1) (hf : ConvexOn ℝ (Ball d) f)
    (hl : LipschitzOnWith G f (Ball d)) (hx : x ∈ Ball d) (hz : z ∈ Ball d)
    (ht : 0 < t) (ht' : t ≤ 1/2) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hε : 0 < ε) (hd : δ ≤ ε) (W : Grid d L K → Point d)
    (hW : ∀ i, W i = (1-t) • x + t • (σ • vec i))
    (hI : ∀ i, ‖W i‖ < 1)
    {s r a : ℝ} (hs : 0 < s) (b : Grid d L K → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hb₁ : m * (∑ i, prob i*b i) ≤ δ)
    (hgood : ∀ i, b i < 4 → σ • vec i ∈ Ball d ∧ f z + 4*ε ≤ f (W i) ∧
      t*(f (σ • vec i)-f (W i)) ≤ ε ∧ |f (W i)-a| + δ ≤ r)
    (u : Grid d L K → ℝ) (hu : ∀ i, |u i| ≤ 1)
    (hu' : ∀ i j, |f (W i)-a| ≤ r → |f (W j)-a| ≤ r → f (W i) ≤ f (W j) →
      s*(f (W j)-f (W i)) ≤ u j-u i)
    (hη : η ≤ 1) (hη' : 2*η ≤ t*σ*ε*s) (hd' : 8*A*δ ≤ η) :
    η ≤ ⟪mean u,x-z⟫ := by
  have hw : ‖x-z‖ ≤ 2 := (norm_sub_le _ _).trans
    (by linarith [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hz])
  refine drift H hw hu b hb hb₁ hd' ?_ hη
  intro y hy i hi hg
  obtain ⟨hU,h₀,h₁,hr⟩ := hgood i hg
  obtain ⟨hp,hh⟩ := translated H hG hf hl hz ht ht' hσ hσ' hε hd W hW hI hi hy hU h₀ h₁
  have hr' : |f (W (i+y))-a| ≤ r :=
    (abs_sub_le _ (f (W i)) _).trans (by linarith only [hh,hr])
  have ha : 0 < A := by linarith [H.base]
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr H.count
  have hv := hu' i (i+y) (by have hh₀ := H.small; have hh₁ : 0 ≤ δ := le_of_not_gt (fun h => by linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m) h.le]); linarith only [hr,hh₁]) hr'
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ t*σ*ε).trans hp)
      (mul_pos ha hm)))
  linarith only [hη',mul_le_mul_of_nonneg_right hp hs.le,mul_le_mul_of_nonneg_left hv (mul_pos ha hm).le]

end LongTails.Proofs.PowerMarginSensitivity

end

section

open Real Finset LongTails.Algorithms.PowerMarginProbes
open LongTails.Setups.StronglyConvexDueling (Point)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginIsotropy

open PowerMarginVariance PowerMarginDensity PowerMarginConcentration PowerMarginLattice
variable {d L K : ℕ}

lemma vec_neg (hk : 0 < K) (x : Grid d L K) : vec (-x) = -vec x := by
  ext i
  have hh := coord_lift (L := L) hk (z := -(x i).valMinAbs) (by
    rw [Int.cast_neg,neg_div,abs_neg]
    exact coord_le _)
  rw [Int.cast_neg,Int.cast_neg,neg_div,ZMod.coe_valMinAbs] at hh
  exact hh

lemma moment (hk : 0 < K) (v : Point d) :
    (∑ i : Grid d L K, prob i * ⟪vec i,v⟫^2) ≤ (2*(L:ℝ))^2*‖v‖^2 := by
  let F := fun i : Grid d L K => ⟪v,vec i⟫
  have he : ∑ i, prob i*F i = 0 := by
    have hh := Equiv.sum_comp (Equiv.neg (Grid d L K)) (fun i => prob i*F i)
    have hs (i : Grid d L K) : prob (-i) = prob i := by
      rw [ratio i (-i),vec_neg_norm]
      simp
    simp only [Equiv.neg_apply,hs,F,vec_neg hk,inner_neg_right,mul_neg,sum_neg_distrib] at hh
    unfold F
    linarith only [hh]
  have hh (x y : Grid d L K) (i j : Fin d) :
      vec x j - vec (PowerMarginVariance.swap {i} (x,y)).1 j = 0 ∨
        (i = j ∧ |vec x i - vec (PowerMarginVariance.swap {i} (x,y)).1 i| ≤ 2*L) := by
    by_cases h : i = j
    · right
      refine ⟨h,(abs_sub _ _).trans ?_⟩
      simp [vec,PowerMarginVariance.swap]
      linarith [coord_le (x i),coord_le (y i)]
    · left; simp [vec,PowerMarginVariance.swap,Ne.symm h]
  have hd (x y : Grid d L K) (i : Fin d) :
      F x - F (PowerMarginVariance.swap {i} (x,y)).1 ≤ |v i| * (2*L) := by
    unfold F
    rw [← inner_sub_right]
    exact coordinate_drop vec hh (by positivity) _ _ _ _
  have h := variance weight (fun i => (weight_pos i).le) weight_sum F _ hd
  change (∑ x, ∑ y, prob x * prob y * (F x - F y)^2) ≤
    ∑ x, 2*prob x*∑ i, (|v i| * (2*(L:ℝ)))^2 at h
  have ht (x y : Grid d L K) : prob x * prob y * (F x - F y)^2 =
      prob x*F x^2*prob y+prob x*(prob y*F y^2) - 2*(prob x*F x)*(prob y*F y) := by ring
  simp only [ht,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,he,prob_total,
    mul_zero,sub_zero,one_mul,mul_one,mul_pow,sq_abs,← EuclideanSpace.real_norm_sq_eq] at h
  have hc (i : Grid d L K) : ⟪vec i,v⟫ = ⟪v,vec i⟫ := real_inner_comm _ _
  simp_rw [hc]
  unfold F at h
  linarith only [h]

end LongTails.Proofs.PowerMarginIsotropy

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBatch

open PowerMarginTrials PowerMarginVotes PowerMarginDraw PowerMarginWalk PowerMarginDensity
open PowerMarginLattice PowerMarginIsotropy PowerMarginSlope DuelingBinaryTesting

variable {d L K n : ℕ} {x y : Ball d} {l : ℝ} {W : Grid d L K → Point d}
variable (p : Kernel (Pair d)) {u : Trial (Pair d) (Point d)}

noncomputable def fieldAt (x y : Ball d) (l : ℝ) (W : Grid d L K → Point d) (i : Grid d L K) :=
  bill p 0 id (ray x y (retract (W i)) l)

lemma field_bound (i : Grid d L K) : |fieldAt p x y l W i| ≤ 1 := by
  rw [fieldAt,ray,vote_mean,abs_le]
  generalize p _ = a
  generalize p _ = b
  constructor <;> linarith [a.property.1,a.property.2,b.property.1,b.property.2]

lemma sample_depth : (sample x y l W).depth ≤ 1 := by
  unfold sample
  refine (bind_depth _ _ (m := 1) ?_).trans ?_
  · intro i; rw [map_depth]; simp [ray,vote,Trial.depth]
  · simp [draw,pick_depth]

lemma batch_depth (h : u.depth ≤ 1) (n : ℕ) : (batch u n).depth ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [batch,add_comm n 1]
    exact (bind_depth _ _ fun x => by rw [map_depth]; exact ih).trans (Nat.add_le_add_right h n)

lemma linear (v : Point d) : bill p 0 (fun z => ⟪z,v⟫) (sample x y l W) =
    ⟪mean (fieldAt p x y l W),v⟫ := by
  rw [sample,bind_bill,draw_bill _ _ _ _ (fun i => (prob_pos i).le) prob_total,mean,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [map_bill,real_inner_smul_left]
  simp only [fieldAt,ray,vote_cost,id,mix,real_inner_smul_left]
  ring

lemma quadratic {F : Point d → ℝ} (h : ∀ z, F ((1:ℝ) • z) = F z ∧ F ((-1:ℝ) • z) = F z) :
    bill p 0 F (sample x y l W) = ∑ i : Grid d L K, prob i * F (vec i) := by
  rw [sample,bind_bill,draw_bill _ _ _ _ (fun i => (prob_pos i).le) prob_total]
  apply sum_congr rfl
  intro i _
  rw [map_bill,ray,vote_cost]
  simp only [mix,(h _).1,(h _).2]
  ring

lemma sample_moments (v : Point d) (hk : 0 < K) {A : ℝ} (hA : √d*L ≤ A) :
    bill p 0 (fun z => ‖z‖^2) (sample x y l W) ≤ A^2 ∧
    bill p 0 (fun z => ⟪z,v⟫^2) (sample x y l W) ≤ (2*(L:ℝ))^2*‖v‖^2 := by
  constructor
  · rw [quadratic p (h := fun z => by simp)]
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((vec_le i).trans hA) 2) (prob_pos i).le).trans_eq
      (by rw [← sum_mul,prob_total,one_mul])
  · rw [quadratic p (h := fun z => by simp)]
    exact moment hk v

variable {g : Point d}

lemma batch_variance (hu : ∀ v : Point d, bill p 0 (fun z => ⟪z,v⟫) u = ⟪g,v⟫)
    (F : Point d → ℝ) (h₀ : F 0 = 0) (hn : 0 ≤ F g)
    (H : Point d → Point d)
    (hs : ∀ x y, F (x+y) = F x + F y + ⟪x,H y⟫)
    (hd : ∀ x, F (x-g) = F x + F g - ⟪x,H g⟫)
    {r : ℝ} (hr : bill p 0 F u ≤ r) (n : ℕ) (y : Point d) :
    bill p 0 (fun z => F ((z-n • g)+y)) (batch u n) ≤ n*r + F y := by
  have ha (G J : Point d → ℝ) (a b c : ℝ) :
      bill p 0 (fun z => a*G z+b*J z+c) u = a*bill p 0 G u+b*bill p 0 J u+c := by
    simpa using affine p 0 G J u a b c 0
  have he (v : Point d) : bill p 0 (fun z => ⟪z-g,v⟫) u = 0 := by
    simp_rw [inner_sub_left,sub_eq_add_neg,offset,hu,add_neg_cancel]
  have hv : bill p 0 (fun z => F (z-g)) u ≤ r := by
    have hh := ha F (fun z => ⟪z,H g⟫) 1 (-1) (F g)
    simp only [hu,one_mul,neg_mul] at hh
    have he' := hd g
    rw [sub_self,h₀] at he'
    simp_rw [hd,show ∀ a b c : ℝ, a+b-c = a+ -c+b by intros; ring]
    rw [hh]
    linarith only [hr,hn,he']
  induction n generalizing y with
  | zero => simp [batch,bill]
  | succ n ih =>
    rw [batch,bind_bill,Nat.cast_succ]
    have ht (x z : Point d) : x+z-(n+1) • g+y = z-n • g+(x-g+y) := by rw [succ_nsmul]; abel
    simp only [map_bill,ht]
    refine (mono p 0 _ (fun x => n*r+F (x-g+y)) _ fun x => ih _).trans ?_
    have hh := ha (fun x => F (x-g)) (fun x => ⟪x-g,H y⟫) 1 1 (n*r+F y)
    simp only [one_mul,he,add_zero] at hh
    simp_rw [show ∀ x, n*r+F (x-g+y) = F (x-g)+⟪x-g,H y⟫+(n*r+F y) by intro; rw [hs]; ring]
    rw [hh]
    linarith only [hv]

end LongTails.Proofs.PowerMarginBatch

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginCone

open PowerMarginTrials PowerMarginBatch PowerMarginSlope DuelingReferenceDrift

variable {d L K n : ℕ} {x y : Ball d} {l : ℝ} {W : Grid d L K → Point d}
variable (p : Kernel (Pair d)) {u : Trial (Pair d) (Point d)}
variable {g v : Point d} {A B C N : ℝ}

lemma norm_variance (hu : ∀ v : Point d, bill p 0 (fun z => ⟪z,v⟫) u = ⟪g,v⟫)
    (h : bill p 0 (fun z => ‖z‖^2) u ≤ A) (n : ℕ) :
    bill p 0 (fun z => ‖z-(n:ℝ) • g‖^2) (batch u n) ≤ n*A := by
  have hh := batch_variance p hu (fun x => ‖x‖^2) (by simp) (by positivity) (fun y => (2:ℝ) • y)
    (fun x y => by rw [norm_add_sq_real,real_inner_smul_right]; ring)
    (fun x => by rw [norm_sub_sq_real,real_inner_smul_right]; ring) h n 0
  simpa [Nat.cast_smul_eq_nsmul] using hh

lemma scalar_variance (hu : ∀ v : Point d, bill p 0 (fun z => ⟪z,v⟫) u = ⟪g,v⟫)
    (h : bill p 0 (fun z => ⟪z,g⟫^2) u ≤ A) (n : ℕ) :
    bill p 0 (fun z => ⟪z-(n:ℝ) • g,g⟫^2) (batch u n) ≤ n*A := by
  have hh := batch_variance p hu (fun x => ⟪x,g⟫^2) (by simp) (by positivity)
    (fun y => (2*⟪y,g⟫) • g)
    (fun x y => by rw [inner_add_left,real_inner_smul_right]; ring)
    (fun x => by rw [inner_sub_left,real_inner_smul_right]; ring) h n 0
  simpa [Nat.cast_smul_eq_nsmul] using hh

lemma cone (hg : 0 < ‖g‖) (hN : 0 < N) (hC : 0 < C) (hC' : C ≤ 1/8)
    (hv : ⟪(LongTails.Algorithms.PowerMarginBatch.unit v).val,g⟫ ≤ C*‖g‖) :
    (N*‖g‖^2)^2 ≤ 16*⟪v-N • g,g⟫^2 + 16*C^2*‖g‖^2 * ‖v-N • g‖^2 := by
  have hi : ⟪v,g⟫ ≤ ‖v‖*(C*‖g‖) := by
    by_cases h : v = 0
    · simp [h]
    have hp := norm_pos_iff.mpr h
    have hm : ‖v‖⁻¹ • v ∈ Ball d := mem_ball (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹),inv_mul_cancel₀ hp.ne'])
    rw [LongTails.Algorithms.PowerMarginBatch.unit,retract_eq hm,real_inner_smul_left,inv_mul_le_iff₀ hp] at hv
    exact hv
  have ht := norm_sub_norm_le v (N • g)
  rw [norm_smul,Real.norm_of_nonneg hN.le] at ht
  have hh : N*‖g‖^2/2 ≤ C*‖g‖*‖v-N • g‖ - ⟪v-N • g,g⟫ := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith only [hi,mul_le_mul_of_nonneg_right ht (mul_pos hC hg).le,
      mul_le_mul_of_nonneg_right hC' (show 0 ≤ N*‖g‖^2 by positivity),show 0 < N*‖g‖^2 by positivity]
  have h₀ := pow_le_pow_left₀ (by positivity) hh 2
  linarith only [h₀,sq_nonneg (C*‖g‖*‖v-N • g‖ + ⟪v-N • g,g⟫),sq_nonneg (N*‖g‖^2)]

lemma cone_bill (hu : ∀ v : Point d, bill p 0 (fun z => ⟪z,v⟫) u = ⟪g,v⟫)
    (hn : bill p 0 (fun z => ‖z‖^2) u ≤ A^2)
    (hs : bill p 0 (fun z => ⟪z,g⟫^2) u ≤ B^2*‖g‖^2)
    (hg : 0 < ‖g‖) (hN : 0 < n) (hC : 0 < C) (hC' : C ≤ 1/8)
    (h : 64*(B^2+C^2*A^2) ≤ n*‖g‖^2)
    (F : Point d → ℝ) (hF : ∀ v, F v ≤ 1)
    (e : ℝ) (he : 0 ≤ e) (hv : ∀ v, C*‖g‖ < ⟪(LongTails.Algorithms.PowerMarginBatch.unit v).val,g⟫ → F v ≤ e) :
    bill p 0 F (batch u n) ≤ e+1/4 := by
  let t := ((n:ℝ)*‖g‖^2)^2
  have ht : 0 < t := by unfold t; positivity
  let X := fun v => ⟪v-(n:ℝ) • g,g⟫^2
  let Y := fun v => ‖v-(n:ℝ) • g‖^2
  let b := 16*C^2*‖g‖^2
  have hb : 0 ≤ b := by unfold b; positivity
  have hh (v) : t*F v ≤ 16*X v+b*Y v+t*e := by
    rcases lt_or_ge (C*‖g‖) ⟪(LongTails.Algorithms.PowerMarginBatch.unit v).val,g⟫ with h'|h'
    · exact (mul_le_mul_of_nonneg_left (hv v h') ht.le).trans
        (le_add_of_nonneg_left (by unfold X Y; positivity))
    · exact (mul_le_of_le_one_right ht.le (hF v)).trans
        ((cone hg (by positivity) hC hC' h').trans (le_add_of_nonneg_right (mul_nonneg ht.le he)))
  have hc := mono p 0 _ _ (batch u n) hh
  have ha := affine p 0 X Y (batch u n) 16 b (t*e) 0
  simp only [mul_zero,add_zero] at ha
  rw [ha,← mul_zero t,PowerMarginTrials.smul,mul_zero] at hc
  have hx : bill p 0 X (batch u n) ≤ n*(B^2*‖g‖^2) := scalar_variance p hu hs n
  have hy := mul_le_mul_of_nonneg_left (norm_variance p hu hn n) hb
  apply le_of_mul_le_mul_left _ ht
  unfold t b Y at *
  linarith only [hx,hy,hc,mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)*‖g‖^2 by positivity)]

end LongTails.Proofs.PowerMarginCone

end

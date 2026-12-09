import LongTails.Proofs.GaussNewton.YuePL
import LongTails.Proofs.GaussNewton.LowerFloor

noncomputable section
namespace GaussNewton.Lower.Geometric
open GaussNewton.Lower Finset Set InnerProductSpace
open scoped Gradient RealInnerProductSpace

lemma block_nonneg (a u : ℝ) : 0 ≤ block a u := by
  have h := mul_le_mul (gate_bounds a).2 (eta_mem u).2 (eta_mem u).1 (by norm_num)
  dsimp [block]; rw [penalty_value]; nlinarith [sq_nonneg (negativePart u)]

lemma block_zero (a : ℝ) : 1/2 ≤ block a 0 ∧ block a 0 ≤ 1 := by
  rw [block,penalty_value,eta,ramp_zero]
  norm_num [negativePart]; constructor <;> linarith [(gate_bounds a).1,(gate_bounds a).2]

lemma objective_min {n : ℕ} {q : ℝ} (hq : 0 < q) : IsLeast (Set.range (objective q : V n → ℝ)) 0 := by
  let z : V n := WithLp.toLp 2 fun j ↦ 2*q^(j.val+1)
  have hz (i : ℕ) (hi : i<n) : argument q z (i+1)=2 := by
    simp [argument,coord,hi,z,ne_of_gt hq]
  have hprev (i : ℕ) (hi : i<n) : 1 ≤ argument q z i := by
    cases i with
    | zero => simp [argument,coord]
    | succ i => rw [hz i (by omega)]; norm_num
  refine ⟨⟨z,sum_eq_zero (fun i hi ↦ ?_)⟩, ?_⟩
  · have hi' := Finset.mem_range.mp hi
    rw [block, hz i hi',gate_plateau (hprev i hi'),eta, ramp_plateau le_rfl,penalty_value]
    norm_num [negativePart]
  · rintro _ ⟨x,rfl⟩
    exact sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (block_nonneg ..)

lemma inactive {n k : ℕ} {x : V n} {q : ℝ} (hx : x ∈ coords n k) {i : ℕ} (hi : k ≤ i) :
    argument q x (i+1) = 0 := by
  by_cases h : i<n
  · simp [argument,coord,h,hx ⟨i,h⟩ hi]
  · simp [argument,coord,h]

lemma objective_chain {n k : ℕ} {q : ℝ} (hq : 0 < q) {x : V n} (hx : x ∈ coords n k) :
    ∇ (objective q) x ∈ coords n (k+1) := by
  intro j hj
  have hprev : argument q x j.val = 0 := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show j.val ≠ 0 by omega)
    rw [hi]; apply inactive hx; omega
  rw [objective_gradient hq,component,hprev,inactive hx (show k ≤ j.val by omega)]
  simp [own,next,negativePart,gate_left le_rfl,gateSlope_left le_rfl]

lemma weight_add (q : ℝ) (k i : ℕ) : weight q (k+i) = (q^2)^k*weight q i := by
  dsimp [weight]; rw [show k+i+1=k+(i+1) by omega,pow_add,mul_pow,← pow_mul,← pow_mul,
    Nat.mul_comm k 2,pow_mul q 2 k]

lemma start_pos {n : ℕ} (hn : 0<n) {q : ℝ} (hq : 0<q) : 0<objective q (0 : V n) := by
  apply sum_pos'
  · exact fun i _ ↦ mul_nonneg (sq_nonneg _) (block_nonneg ..)
  · refine ⟨0,Finset.mem_range.mpr hn,mul_pos (by positivity) ?_⟩
    have h := (block_zero (argument q (0 : V n) 0)).1
    simpa [argument] using (show 0<block (argument q (0 : V n) 0) 0 by linarith)

lemma tail_gap {k : ℕ} {q : ℝ} (hq : 0 < q) (h1 : q ≤ 1) (x : V (k+k))
    (hx : x ∈ coords (k+k) k) : (q^2)^k*objective q (0 : V (k+k))/4 ≤ objective q x := by
  let W := ∑ i ∈ Finset.range k, weight q i
  have hw : 0 ≤ W := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hr : (q^2)^k ≤ 1 := pow_le_one₀ (sq_nonneg q) (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ q+1 by linarith)])
  have hsplit : (∑ i ∈ Finset.range (k+k), weight q i) = W+(q^2)^k*W := by
    rw [sum_range_add]; simp only [weight_add,←mul_sum]; rfl
  have h0 : objective q (0 : V (k+k)) ≤ 2*W := by
    have h : objective q (0 : V (k+k)) ≤ ∑ i ∈ Finset.range (k+k), weight q i := by
      unfold objective
      apply sum_le_sum
      intro i _
      rw [show argument q (0 : V (k+k)) (i+1)=0 by simp [argument]]
      exact mul_le_of_le_one_right (sq_nonneg _) (block_zero _).2
    rw [hsplit] at h
    linarith [mul_le_of_le_one_left hw hr]
  let v (i : ℕ) := weight q i * block (argument q x i) (argument q x (i+1))
  have hv0 (i : ℕ) : 0 ≤ v i := mul_nonneg (sq_nonneg _) (block_nonneg ..)
  have hv (i : ℕ) : (q^2)^k*weight q i/2 ≤ v (k+i) := by
    dsimp [v]; rw [inactive hx (Nat.le_add_right k i),weight_add]
    have hh := mul_le_mul_of_nonneg_left (block_zero (argument q x (k+i))).1
      (mul_nonneg (pow_nonneg (sq_nonneg q) k) (show 0≤weight q i from sq_nonneg _))
    linarith
  have hsum := sum_le_sum (s := Finset.range k) (fun i _ ↦ hv i)
  rw [←sum_div,←mul_sum] at hsum
  change _ ≤ ∑ i ∈ Finset.range (k+k), v i
  rw [sum_range_add]
  dsimp only [W] at h0
  linarith [sum_nonneg (s := Finset.range k) (fun i _ ↦ hv0 i),
    mul_le_mul_of_nonneg_left h0 (pow_nonneg (sq_nonneg q) k)]

lemma retained_mass {s D e : ℝ} (hs : 0<s) (hs1 : s≤1/2) (hD : 0<D) (he : 0<e)
    (k : ℕ) (hk : 2*s*k ≤ Real.log (D/(8*e))) : 8*e ≤ (1-s)^k*D := by
  have hp : 0<1-s := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hp
  have hi : (1-s)⁻¹ ≤ 1+2*s := by
    rw [inv_eq_one_div,div_le_iff₀ hp]
    nlinarith [mul_nonneg hs.le (show 0≤1-2*s by linarith)]
  have h := mul_le_mul_of_nonneg_left (show -2*s ≤ Real.log (1-s) by linarith)
    (Nat.cast_nonneg k : (0:ℝ)≤k)
  apply (div_le_iff₀ hD).mp
  apply (Real.log_le_log_iff (by positivity) (pow_pos hp _)).mp
  rw [Real.log_div (by positivity) hD.ne',Real.log_pow]
  rw [Real.log_div hD.ne' (by positivity)] at hk
  linarith

theorem floor_log_lower {L μg ρ D e : ℝ} (hL : 0<L) (hm : 0<μg) (hr : 0<ρ)
    (hD : 0<D) (he : 0<e) (hcond : 816*μg ≤ L) (k : ℕ) (hk : 0<k)
    (hbudget : (k:ℝ) ≤ L/(816*μg)*Real.log (D/(8*e))) :
    ∃ (F : V (k+k) → ℝ) (J : V (k+k) → V (k+k) →L[ℝ] ℝ),
      (∀ x, HasFDerivAt F (J x) x) ∧ (∀ x y, ‖J x-J y‖ ≤ L*‖x-y‖) ∧
      IsLeast (Set.range fun x ↦ |F x|) ρ ∧ |F 0|-ρ=D ∧
      (∀ x, μg*ρ*(|F x|^2-ρ^2) ≤ ‖(J x).adjoint (F x)‖^2) ∧
      ∀ (p : ℕ → V (k+k)), (∀ i, p i ∈ seen (fun j (u:ℝ) ↦ (J (p j)).adjoint u) i) →
        ∀ x ∈ seen (fun j (u:ℝ) ↦ (J (p j)).adjoint u) k, e < |F x|-ρ := by
  let s := 408*μg/L
  have hs : 0<s := by dsimp [s]; positivity
  have hs1 : s≤1/2 := (div_le_iff₀ hL).mpr (by linarith)
  let q := Real.sqrt (1-s)
  have hq : 0<q := Real.sqrt_pos.mpr (by linarith)
  have hq2 : q^2=1-s := Real.sq_sqrt (by linarith)
  have h1 : q<1 := by nlinarith
  let f := (objective q : V (k+k) → ℝ)
  have h0 : 0 < f 0 := start_pos (by omega) hq
  let A := D/f 0
  let b := Real.sqrt (L/(17*A))
  have hA : 0<A := div_pos hD h0
  have hb : 0<b := Real.sqrt_pos.mpr (by positivity)
  have hb2 : b^2=L/(17*A) := Real.sq_sqrt (by positivity)
  have hconst : A*b^2*17=L := by rw [hb2]; field_simp
  have hplconst : A*b^2*(1-q^2)=24*μg := by
    rw [hq2,sub_sub_cancel,hb2]; dsimp [s]; field_simp; ring
  let g := scaled f A b 0
  let d := fun x : V (k+k) ↦ (A*b) • ∇ f (b • x)
  have hd (x : V (k+k)) : HasGradientAt g (d x) x :=
    scaled_deriv x ((objective_deriv q _).differentiableAt.hasGradientAt)
  have hl (x y : V (k+k)) : ‖d x-d y‖ ≤ L*‖x-y‖ := by
    rw [←(hd x).gradient,←(hd y).gradient,←hconst]
    exact scaled_lipschitz hA hb (fun _ ↦ (objective_deriv q _).differentiableAt)
      (objective_lipschitz hq h1.le) x y
  have hmin0 : IsLeast (Set.range f) 0 := objective_min hq
  have hmin : IsLeast (Set.range g) 0 := by
    obtain ⟨z,hz⟩ := hmin0.1
    refine ⟨⟨b⁻¹ • z,?_⟩,?_⟩
    · simp [g,scaled,smul_smul,mul_inv_cancel₀ hb.ne',hz]
    · rintro _ ⟨x,rfl⟩
      simpa [g,scaled] using mul_nonneg hA.le (hmin0.2 ⟨b • x,rfl⟩)
  have hpl (x : V (k+k)) : 2*μg*g x ≤ ‖d x‖^2 := by
    have h := pl_inequality hq h1 (b • x)
    change (1-q^2)*f (b • x) ≤ 12*‖∇ f (b • x)‖^2 at h
    have hscale := mul_le_mul_of_nonneg_left h (sq_nonneg (A*b))
    have hid := congrArg (fun t : ℝ ↦ A*f (b • x)*t) hplconst
    dsimp only [d,g,scaled]; rw [add_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    nlinarith only [hscale,hid]
  have hinit : A*f 0=D := by dsimp only [A]; field_simp
  obtain ⟨hder,hlip,hfloor,hgap,hPL,_,_⟩ := scalar_shift g d hr hm hd hl hmin hpl
  let J := fun x ↦ toDual ℝ (V (k+k)) (d x)
  refine ⟨fun x ↦ g x+ρ,J,hder,hlip,hfloor,?_,hPL,?_⟩
  · rw [hgap]; simpa [g,scaled] using hinit
  · intro p hp x hx
    have hgrow (i : ℕ) (hi : p i ∈ coords (k+k) i) (u : ℝ) :
        (J (p i)).adjoint u ∈ coords (k+k) (i+1) := by
      change (innerSL ℝ (d (p i))).adjoint u ∈ _
      rw [ContinuousLinearMap.adjoint_innerSL_apply]
      apply (coords (k+k) (i+1)).smul_mem
      apply (coords (k+k) (i+1)).smul_mem
      exact objective_chain hq ((coords (k+k) i).smul_mem b hi)
    have H := one_coordinate (coords (k+k)) (coords_mono _) p _ hp hgrow k hx
    have htail := tail_gap hq h1.le (b • x) ((coords (k+k) k).smul_mem b H)
    change (q^2)^k*f 0/4 ≤ f (b • x) at htail
    have hk' : 2*s*k ≤ Real.log (D/(8*e)) := by
      have h := mul_le_mul_of_nonneg_left hbudget (show 0≤816*μg/L by positivity)
      have hmul : 816*μg/L*(L/(816*μg))=1 := by field_simp
      rw [←mul_assoc,hmul,one_mul] at h
      convert h using 1; dsimp [s]; ring
    have hmass := retained_mass hs hs1 hD he k hk'
    rw [←hq2,←hinit] at hmass
    rw [hgap]; dsimp only [g,scaled]
    nlinarith only [he,hmass,mul_le_mul_of_nonneg_left htail hA.le]

end GaussNewton.Lower.Geometric

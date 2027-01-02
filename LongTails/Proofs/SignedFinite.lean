import LongTails.Proofs.SignedExecution

noncomputable section

open scoped RealInnerProductSpace
open Lower Real LongTails.Proofs.SignedRelay

namespace LongTails.Proofs.SignedFinite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Path (n : ℕ) (d : ℝ) (f : E → ℝ) (g : E → E) (x e : E) : Prop where
  diff : ∀ a b, f b - f a - ⟪g a, b-a⟫ = f (b-a)
  low : ∀ a, ⟪e,a⟫^2 ≤ (8*n+4)*f a
  high : ∀ a, f a + d*⟪e,a⟫^2/4 ≤ ‖a‖^2/2
  endpt : ∀ h : List ℝ, h.length ≤ n → ⟪e,evalSteps g x h⟫ = 1

variable {n : ℕ} {f : E → ℝ} {g : E → E} {x e : E}

lemma Path.push (p : Path n 1 f g x e) (c z d : ℝ) (hz : z*c = 1) (hd : (1+d)*c^2 = 2) :
    Path (n+1) d (fun a : Pr E ℝ => f a.fst + (⟪e,a.fst⟫ - a.snd*c)^2/8)
      (fun a => pr (g a.fst + ((⟪e,a.fst⟫-a.snd*c)/4) • e) ((a.snd*c-⟪e,a.fst⟫)*c/4))
      (pr x z) (pr 0 c) := by
  constructor
  · intro a b
    have hh := p.diff a.fst b.fst
    simp only [pr_inner, pr_fst, pr_snd, fst_sub', snd_sub', re_inner,
      inner_add_left, real_inner_smul_left, inner_sub_right] at *
    linarith
  · intro a
    simp only [pr_inner, pr_fst, pr_snd, re_inner, inner_zero_left, zero_add]
    push_cast
    set u := ⟪e,a.fst⟫
    set v := a.snd*c
    have hl : u^2 ≤ (8*n+4)*f a.fst := p.low _
    have ht : 0 < (8:ℝ)*n+4 := by positivity
    apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (8:ℝ)*((n:ℝ)+1)+4 by positivity),
      sq_nonneg ((8*n+12)*u-(8*n+4)*v)]
  · intro a
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [pr_inner, pr_fst, pr_snd, re_inner, inner_zero_left, zero_add,
      Real.norm_eq_abs, sq_abs]
    linarith [p.high a.fst, sq_nonneg (⟪e,a.fst⟫+a.snd*c), congrArg (· * a.snd^2) hd]
  · let G (a : Pr E ℝ) := pr (g a.fst + ((⟪e,a.fst⟫-a.snd*c)/4) • e)
      ((a.snd*c-⟪e,a.fst⟫)*c/4)
    have he (h : List ℝ) (hl : h.length ≤ n+1) :
        evalSteps G (pr x z) h = pr (evalSteps g x h) z := by
      induction h using List.reverseRecOn with
      | nil => rfl
      | append_singleton h t ih =>
        simp only [List.length_append, List.length_singleton] at hl
        rw [eval_append, eval_append, ih (by omega), evalSteps, evalSteps, evalSteps, evalSteps]
        apply pr_ext <;> simp [G, hz, p.endpt h (by omega)]
    intro h hl
    rw [he h hl]
    change ⟪(0:E),evalSteps g x h⟫ + z*c = 1
    rw [inner_zero_left, zero_add, hz]

lemma chain (n : ℕ) (c z d : ℝ) (hz : z*c = 1) (hd : (1+d)*c^2 = 2) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (f : F → ℝ) (g : F → F) (x e : F),
      Path n d f g x e ∧ ‖x‖^2 = (n:ℝ)+z^2 := by
  induction n generalizing c z d with
  | zero =>
    refine ⟨ℝ,inferInstance,inferInstance,inferInstance,fun t => (t*c)^2/4,fun t => t*c^2/2,
      z,c,⟨?_,?_,?_,?_⟩,by simp [sq_abs]⟩
    · intro a b
      rw [re_inner]
      ring
    · intro a
      simp only [re_inner, Nat.cast_zero]
      linarith
    · intro a
      simp only [re_inner, Real.norm_eq_abs, sq_abs]
      linarith [congrArg (· * a^2) hd]
    · intro h hl
      have hh := List.length_eq_zero_iff.mp (by omega : h.length = 0)
      rw [hh, evalSteps, re_inner, hz]
  | succ n ih =>
    obtain ⟨F,i,j,k,f,g,x,e,hp,hx⟩ := ih 1 1 1 (by norm_num) (by norm_num)
    refine ⟨Pr F ℝ,inferInstance,inferInstance,inferInstance,_,_,_,_,hp.push c z d hz hd,?_⟩
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [hx,sq_abs,add_assoc]

lemma smooth (h : ∀ a b, f b - f a - ⟪g a, b-a⟫ = f (b-a))
    (hl : ∀ a, 0 ≤ f a) (hu : ∀ a, f a ≤ ‖a‖^2/2) : Cvx f g 1 := by
  have hs (a b : E) : f a + ⟪g a,b-a⟫ ≤ f b := by linarith [h a b, hl (b-a)]
  refine ⟨hs, ?_⟩
  intro a b
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  let d := g a - g b
  have hb := hs b (a-d)
  rw [sub_right_comm, inner_sub_right] at hb
  have ha := h a (a-d)
  rw [sub_right_comm a d a, sub_self, zero_sub, inner_neg_right] at ha
  have he : ⟪g a,d⟫ - ⟪g b,d⟫ = ‖d‖^2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq d
  have hv := hu (-d)
  rw [norm_neg] at hv
  change ‖d‖^2 ≤ _
  linarith [h b a, hu (a-b)]

open LongTails.Proofs.SignedGate LongTails.Proofs.SignedExecution
open LongTails.Setups.RandomizedGdSchedule MeasureTheory

lemma quadratic (q : Params) (he : 0 < q.ε) (law : ProbabilityMeasure Schedule) (n : ℕ)
    (hn : n < ⌈(√(1/q.ε)-1)/2⌉₊) : ∃ p : Problem, p.Valid ∧ ¬ meets q p law n := by
  have hc : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨F,i,j,k,f,g,x,e,hp,hx⟩ :=
    chain n (√2) (√2/2) 0 (by nlinarith) (by linarith)
  have hl (a : F) : 0 ≤ f a := by
    have hu := (sq_nonneg _).trans (hp.low a)
    exact nonneg_of_mul_nonneg_right hu (by positivity)
  have hu (a : F) : f a ≤ ‖a‖^2/2 := by simpa using hp.high a
  have h0 : f 0 = 0 := le_antisymm (by simpa using hu 0) (hl 0)
  have hv : provides (fun l => f (evalSteps g x l)) (n+1/2:ℝ) :=
    ⟨F,i,j,k,f,g,x,smooth hp.diff hl hu,h0,hl,by rw [hx]; linarith,fun _ => le_rfl⟩
  have h := hv.scale (by positivity : 0 ≤ (8*n+4:ℝ))
  apply failure h n _ q he _ law
  · intro l hh
    have hm := hp.low (evalSteps g x l)
    rw [hp.endpt l hh.le, one_pow] at hm
    exact hm
  · have ht := Nat.lt_ceil.mp hn
    have hu : (2*(n:ℝ)+1)^2 < 1/q.ε :=
      (Real.lt_sqrt (by positivity)).mp (by linarith)
    have hw := (lt_div_iff₀ he).mp hu
    linarith

end LongTails.Proofs.SignedFinite

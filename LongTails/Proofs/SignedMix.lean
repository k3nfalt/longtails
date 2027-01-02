import LongTails.Proofs.SignedChain

noncomputable section

open scoped RealInnerProductSpace
open Lower LongTails.Proofs.SignedRelay

namespace LongTails.Proofs.SignedGate

variable {E Y Z : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace provides

variable {v w : List ℝ → ℝ} {a b : ℝ}

lemma relax (h : provides v a) (hc : a ≤ b) (hw : ∀ l, w l ≤ v l) : provides w b := by
  obtain ⟨F,i,j,k,f,g,x,hf,h0,hn,hb,hv⟩ := h
  exact ⟨F,i,j,k,f,g,x,hf,h0,hn,hb.trans hc,fun l => (hw l).trans (hv l)⟩

lemma zero : provides (fun _ => 0) 0 :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, fun _ => 0, fun _ => 0, 0,
    Cvx.zero.mono zero_le_one, rfl, fun _ => le_rfl, by simp, fun _ => le_rfl⟩

lemma scale (h : provides v a) {p : ℝ} (hp : 0 ≤ p) :
    provides (fun l => p * v l) (p * a) := by
  rcases hp.eq_or_lt with he|hp
  · simpa [← he] using zero
  obtain ⟨F,i,j,k,f,g,x,hf,h0,hn,hb,hv⟩ := h
  let c := Real.sqrt p
  have hc : 0 < c := Real.sqrt_pos.mpr hp
  have he : c^2 = p := Real.sq_sqrt hp.le
  let G (y : F) := c • g (c⁻¹ • y)
  have ex (y : F) (l : List ℝ) : evalSteps G (c • y) l = c • evalSteps g y l := by
    induction l generalizing y with
    | nil => rfl
    | cons t ts ih =>
      rw [evalSteps, evalSteps]
      have hG : G (c • y) = c • g y := by unfold G; rw [inv_smul_smul₀ hc.ne']
      rw [hG, smul_comm t c, ← smul_sub, ih]
  refine ⟨F,i,j,k,_,G,c • x,dilate hf hc,by simp [h0],
    fun y => mul_nonneg (sq_nonneg _) (hn _),?_,?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, he]
    exact mul_le_mul_of_nonneg_left hb hp.le
  intro l
  rw [ex, inv_smul_smul₀ hc.ne', he]
  exact mul_le_mul_of_nonneg_left (hv l) hp.le

lemma add (h : provides v a) (h' : provides w b) :
    provides (fun l => v l + w l) (a + b) := by
  obtain ⟨F,i,j,k,f,g,x,hf,h0,hn,hb,hv⟩ := h
  obtain ⟨T,i',j',k',f',g',x',hf',h0',hn',hb',hw⟩ := h'
  let G (p : Pr F T) := pr (g p.fst) (g' p.snd)
  have ex (y : F) (z : T) (l : List ℝ) :
      evalSteps G (pr y z) l = pr (evalSteps g y l) (evalSteps g' z l) := by
    induction l generalizing y z with
    | nil => rfl
    | cons u us ih =>
      rw [evalSteps, evalSteps, evalSteps,
        show pr y z - u • G (pr y z) = pr (y-u • g y) (z-u • g' z) by
          apply pr_ext <;> simp [G], ih]
  refine ⟨Pr F T,inferInstance,inferInstance,inferInstance,fun p => f p.fst + f' p.snd,
    G,pr x x',⟨?_,?_⟩,by simp [h0,h0'],fun p => add_nonneg (hn _) (hn' _),?_,?_⟩
  · intro p q
    simp only [G, pr_inner, pr_fst, pr_snd, fst_sub', snd_sub']
    linarith [hf.sub p.fst q.fst, hf'.sub p.snd q.snd]
  · intro p q
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [fst_sub', snd_sub', G, pr_fst, pr_snd]
    have h1 := hf.lip p.fst q.fst
    have h2 := hf'.lip p.snd q.snd
    rw [one_mul] at h1 h2
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add hb hb'
  intro l
  rw [ex]
  exact add_le_add (hv l) (hw l)

lemma sum {ι : Type*} (s : Finset ι) (V : ι → List ℝ → ℝ) (A : ι → ℝ)
    (h : ∀ i ∈ s, provides (V i) (A i)) :
    provides (fun l => ∑ i ∈ s, V i l) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma mix {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i ≤ 1) (V : ι → List ℝ → ℝ) (h : ∀ i, provides (V i) 1) :
    provides (fun l => ∑ i, p i * V i l) 1 := by
  have hh := sum Finset.univ (fun i l => p i * V i l) (fun i => p i * 1)
    (fun i _ => (h i).scale (hp i))
  exact hh.relax (by simpa using hs) fun _ => le_rfl

end provides

end LongTails.Proofs.SignedGate

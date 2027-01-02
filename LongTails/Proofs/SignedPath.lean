import LongTails.Proofs.SignedSensor

noncomputable section

open scoped RealInnerProductSpace
open Lower LongTails.Proofs.SignedRelay

namespace LongTails.Proofs.SignedGate

variable {E Y Z : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

variable {s : Sensor E} {d : Device Y} {f : Pr Y Z → ℝ} {g : Pr Y Z → Pr Y Z}
  {L v : ℝ} {P : List ℝ → Prop}

lemma projected {p q : Pr E (Pr Y Z)} {u : ℝ} (ha : allowed s (field s d g) p u q) :
    allowed d.out g (d.gain⁻¹ • p.snd) u (d.gain⁻¹ • q.snd) := by
  have he : d.gain⁻¹ • q.snd - (d.gain⁻¹ • p.snd - u • g (d.gain⁻¹ • p.snd)) =
      (-(d.gain⁻¹ * u * d.rate * push s d p)) • pr (d.g p.snd.fst) (0:Z) := by
    rw [ha.1]
    simp only [field, snd_add', snd_sub', snd_smul', pr_snd]
    rw [smul_sub, smul_comm d.gain⁻¹ u, smul_add, inv_smul_smul₀ d.gain_pos.ne']
    module
  constructor
  · have hh := congrArg (fun x : Pr Y Z => x.snd) he
    simpa only [snd_sub', snd_smul', pr_snd, smul_zero, sub_eq_zero] using hh
  intro hp
  have hh := congrArg (fun x : Pr Y Z => x.fst) he
  rw [fst_sub'] at hh
  rw [hh]
  simp only [fst_smul', pr_fst, real_inner_smul_right] at hp ⊢
  rw [d.perpendicular _ hp, mul_zero]

lemma projected_path {p q : Pr E (Pr Y Z)} {h : List ℝ}
    (hh : path s (field s d g) p h q) :
    path d.out g (d.gain⁻¹ • p.snd) h (d.gain⁻¹ • q.snd) := by
  induction h generalizing p with
  | nil => change q = p at hh; subst q; rfl
  | cons u us ih =>
    obtain ⟨r,h1,h2⟩ := hh
    exact ⟨_,projected h1,ih h2⟩

lemma subvar {a b : List ℝ} (h : a <+: b) : variation a ≤ variation b := by
  obtain ⟨l,rfl⟩ := h
  simpa [variation] using le_add_of_nonneg_right (a := variation a) (variation_nonneg l)

lemma awake (hc : Receiver d.out f g L v P) {gap : List ℝ} {a : ℝ}
    (hd : d.sends gap a) {x : E} (hx : 1 ≤ s.read x)
    {l : List ℝ} (hl : l <+: gap) {u : ℝ} {p q : Pr E (Pr Y Z)}
    (hp : path s (field s d g) (pr x 0) l p) (hprev : p.snd = pr (d.follow l) 0)
    (hu : allowed s (field s d g) p u q) :
    q.snd = pr (d.follow (l ++ [u])) 0 := by
  have hi := (mul_le_mul_of_nonneg_left (subvar hl) d.rate_pos.le).trans hd.1
  have hr := retained d.rate_pos.le (link_bound s d g) l hp (by rw [pr_fst]; linarith)
  have he := hd.2.1 l hl
  have hpush : push s d p = 1 := by
    apply ramp'_of_ge (by norm_num)
    rw [hprev]
    change (1:ℝ)/2 ≤ s.read p.fst + d.f (d.follow l)
    linarith [he.1]
  have hg : g (d.gain⁻¹ • p.snd) = 0 := by
    rw [hprev, show d.gain⁻¹ • (pr (d.follow l) (0:Z)) =
        pr (d.gain⁻¹ • d.follow l) 0 by apply pr_ext <;> simp]
    exact (hc.asleep _ he.2).2
  rw [hu.1, snd_sub', snd_smul', field, hpush, hg, hprev]
  rw [show d.follow (l ++ [u]) = d.follow l - u • d.rate • d.g (d.follow l) by
    unfold Device.follow; rw [eval_append]; rfl]
  apply pr_ext <;> simp

lemma crossed (hc : Receiver d.out f g L v P) {gap : List ℝ} {a : ℝ}
    (hd : d.sends gap a) {x : E} (hx : 1 ≤ s.read x) {q : Pr E (Pr Y Z)}
    (hh : path s (field s d g) (pr x 0) (gap ++ [a]) q) :
    q.snd = pr (d.follow (gap ++ [a])) 0 := by
  have hpre (l : List ℝ) (hl : l <+: gap) (r : Pr E (Pr Y Z))
      (hr : path s (field s d g) (pr x 0) l r) : r.snd = pr (d.follow l) 0 := by
    induction l using List.reverseRecOn generalizing r with
    | nil =>
      change r = pr x 0 at hr
      rw [hr]
      apply pr_ext <;> rfl
    | append_singleton us u ih =>
      have ht := (List.prefix_append us [u]).trans hl
      obtain ⟨p,hp,hq⟩ := path_append us [u] hr
      obtain ⟨r',hu,hrr⟩ := hq
      change r = r' at hrr
      subst r'
      exact awake hc hd hx ht hp (ih ht p hp) hu
  obtain ⟨p,hp,hq⟩ := path_append gap [a] hh
  obtain ⟨q',hu,he⟩ := hq
  change q = q' at he
  subst q'
  exact awake hc hd hx List.prefix_rfl hp (hpre gap List.prefix_rfl p hp) hu

def accepts (d : Device Y) (P : List ℝ → Prop) (h : List ℝ) : Prop :=
  ∃ (l : List ℝ) (a : ℝ) (r : List ℝ), h = (l ++ [a]) ++ r ∧ d.sends l a ∧ P r

lemma combine (s : Sensor E) (hc : Receiver d.out f g L v P) {L₀ M : ℝ}
    (hd : d.regular L₀ M) (h0 : 0 ≤ L₀) (h1 : 0 ≤ L) :
    Receiver s (link s d f) (field s d g) (d.rate * overhead L₀ M + L)
      (d.gain^2 * v) (accepts d P) := by
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have hl (p : Pr E (Pr Y Z)) : d.gain^2 * f (d.gain⁻¹ • p.snd) ≤ link s d f p :=
    le_add_of_nonneg_left (mul_nonneg d.rate_pos.le (ramp_nonneg hhalf _))
  refine ⟨link_cvx hd h0 hc.cvx h1, fun p =>
    (mul_nonneg (sq_nonneg _) (hc.nonneg _)).trans (hl p), ?_, ?_⟩
  · intro x hx
    have hz := hc.asleep 0 d.out.start
    have hzz : (pr (0:Y) (0:Z)) = 0 := by apply pr_ext <;> rfl
    rw [hzz] at hz
    simp only [link, field, push, pr_snd, pr_fst, fst_zero', d.start, add_zero,
      ramp_of_nonpos hx, ramp'_of_nonpos hhalf hx, smul_zero, hz.1, hz.2, zero_smul, mul_zero,
      zero_add]
    refine ⟨trivial, ?_⟩
    apply pr_ext <;> rfl
  · rintro _ ⟨l,a,r,rfl,hs,hr⟩ x hx q hq
    obtain ⟨p,hp,ht⟩ := path_append _ _ hq
    have hu := projected_path ht
    rw [crossed hc hs hx hp, show d.gain⁻¹ • (pr (d.follow (l ++ [a])) (0:Z)) =
        pr (d.gain⁻¹ • d.follow (l ++ [a])) 0 by apply pr_ext <;> simp] at hu
    exact (mul_le_mul_of_nonneg_left (hc.win r hr _ hs.2.2 _ hu)
      (sq_nonneg d.gain)).trans (hl q)

end LongTails.Proofs.SignedGate

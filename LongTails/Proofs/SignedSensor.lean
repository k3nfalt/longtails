import LeanCertificates.Lower.Chain
import LongTails.Proofs.SignedCredit

noncomputable section

open scoped RealInnerProductSpace
open Lower LongTails.Proofs.SignedRelay

namespace LongTails.Proofs.SignedGate

variable {E Y Z : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

structure Sensor (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  read : E → ℝ
  slope : E → E
  cvx : Cvx read slope 1
  bound : ∀ x, ‖slope x‖ ≤ 4
  start : read 0 ≤ 0

def first : Sensor ℝ where
  read x := x
  slope _ := 1
  cvx := ⟨fun x y => by simp, fun x y => by simp⟩
  bound _ := by norm_num
  start := le_rfl

structure Device (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  f : Y → ℝ
  g : Y → Y
  out : Sensor Y
  gain : ℝ
  rate : ℝ
  gain_pos : 0 < gain
  rate_pos : 0 < rate
  start : f 0 = 0
  perpendicular : ∀ y, 3/4 ≤ out.read (gain⁻¹ • y) →
    ⟪out.slope (gain⁻¹ • y), g y⟫ = 0

def Device.regular (d : Device Y) (L M : ℝ) : Prop :=
  Cvx d.f d.g L ∧ ∀ x, ‖d.g x‖ ≤ M

def Device.follow (d : Device Y) (h : List ℝ) : Y :=
  evalSteps (fun x => d.rate • d.g x) 0 h

def Device.sends (d : Device Y) (gap : List ℝ) (a : ℝ) : Prop :=
  d.rate * variation gap ≤ 1/100 ∧
  (∀ p : List ℝ, p <+: gap →
    -(1/10) ≤ d.f (d.follow p) ∧ d.out.read (d.gain⁻¹ • d.follow p) ≤ 0) ∧
  1 ≤ d.out.read (d.gain⁻¹ • d.follow (gap ++ [a]))

def allowed (s : Sensor E) (g : Pr E Z → Pr E Z) (p : Pr E Z) (u : ℝ) (q : Pr E Z) : Prop :=
  q.snd = (p - u • g p).snd ∧
  (3/4 ≤ s.read p.fst → ⟪s.slope p.fst, q.fst - (p - u • g p).fst⟫ = 0)

def path (s : Sensor E) (g : Pr E Z → Pr E Z) (p : Pr E Z) :
    List ℝ → Pr E Z → Prop
  | [], r => r = p
  | u :: us, r => ∃ q, allowed s g p u q ∧ path s g q us r

lemma path_append {s : Sensor E} {g : Pr E Z → Pr E Z} {p r : Pr E Z}
    (l k : List ℝ) (h : path s g p (l ++ k) r) :
    ∃ q, path s g p l q ∧ path s g q k r := by
  induction l generalizing p with
  | nil => exact ⟨p, rfl, h⟩
  | cons u us ih =>
    obtain ⟨p', hp, hh⟩ := h
    obtain ⟨q,hq,hr⟩ := ih hh
    exact ⟨q, ⟨p',hp,hq⟩,hr⟩

lemma path_exec (s : Sensor E) (g : Pr E Z → Pr E Z) (p : Pr E Z) (h : List ℝ) :
    path s g p h (evalSteps g p h) := by
  induction h generalizing p with
  | nil => rfl
  | cons t ts ih =>
    exact ⟨p - t • g p, ⟨rfl, fun _ => by rw [sub_self, inner_zero_right]⟩, ih _⟩

structure Receiver (s : Sensor E) (f : Pr E Z → ℝ) (g : Pr E Z → Pr E Z)
    (L v : ℝ) (P : List ℝ → Prop) : Prop where
  cvx : Cvx f g L
  nonneg : ∀ p, 0 ≤ f p
  asleep : ∀ x, s.read x ≤ 0 → f (pr x 0) = 0 ∧ g (pr x 0) = 0
  win : ∀ h, P h → ∀ x, 1 ≤ s.read x → ∀ r, path s g (pr x 0) h r → v ≤ f r

lemma lose {s : Sensor E} {g : Pr E Z → Pr E Z} {p q : Pr E Z} {u τ : ℝ}
    (ha : allowed s g p u q) (hp : 3/4 ≤ s.read p.fst)
    (hb : ‖(g p).fst‖ ≤ 4*τ) :
    s.read p.fst - 16*τ*|u| ≤ s.read q.fst := by
  have hw := ha.2 hp
  rw [fst_sub', fst_smul', inner_sub_right, inner_sub_right, real_inner_smul_right] at hw
  have hx := s.cvx.sub p.fst q.fst
  rw [inner_sub_right] at hx
  have hy : |u * ⟪s.slope p.fst, (g p).fst⟫| ≤ |u| * (4 * (4*τ)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (s.bound _) hb (norm_nonneg _) (by norm_num))) (abs_nonneg _)
  linarith [(abs_le.mp hy).2]

lemma retained {s : Sensor E} {g : Pr E Z → Pr E Z} {p q : Pr E Z} {τ : ℝ}
    (ht : 0 ≤ τ) (hb : ∀ z, ‖(g z).fst‖ ≤ 4*τ)
    (h : List ℝ) (ha : path s g p h q)
    (hp : 3/4 + 16*τ*variation h ≤ s.read p.fst) :
    3/4 ≤ s.read q.fst := by
  induction h generalizing p with
  | nil =>
    change q = p at ha
    subst q
    simpa [variation] using hp
  | cons u us ih =>
    obtain ⟨z,hz,hq⟩ := ha
    change 3/4 + 16*τ*(|u| + variation us) ≤ _ at hp
    have hu := mul_nonneg ht (abs_nonneg u)
    have hv := mul_nonneg ht (variation_nonneg us)
    have hw := lose hz (by linarith) (hb _)
    exact ih hq (by linarith)

lemma liftFirst {f : E → ℝ} {g : E → E} {L : ℝ} (hc : Cvx f g L) (hl : 0 ≤ L) :
    Cvx (fun p : Pr E Z => f p.fst) (fun p => pr (g p.fst) 0) L := by
  constructor
  · intro p q
    simpa [pr_inner] using hc.sub p.fst q.fst
  intro p q
  rw [show (pr (g p.fst) 0 : Pr E Z) - pr (g q.fst) 0 =
      pr (g p.fst - g q.fst) 0 by apply pr_ext <;> simp]
  refine (norm_mk_le _ _).trans ?_
  rw [norm_zero, add_zero]
  exact (hc.lip _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le' (p-q)) hl)

lemma dilate {f : Y → ℝ} {g : Y → Y} {L c : ℝ} (hc : Cvx f g L) (hp : 0 < c) :
    Cvx (fun y => c^2 * f (c⁻¹ • y)) (fun y => c • g (c⁻¹ • y)) L := by
  constructor
  · intro x y
    have hh := hc.sub (c⁻¹ • x) (c⁻¹ • y)
    rw [← smul_sub, real_inner_smul_right] at hh
    rw [real_inner_smul_left]
    have hu := mul_le_mul_of_nonneg_left hh (sq_nonneg c)
    rw [mul_add, ← mul_assoc (c^2) c⁻¹, show c^2 * c⁻¹ = c by field_simp] at hu
    exact hu
  · intro x y
    have hh := hc.lip (c⁻¹ • x) (c⁻¹ • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at hh
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hp.le]
    refine (mul_le_mul_of_nonneg_left hh hp.le).trans_eq ?_
    field_simp

lemma gate {f : E → ℝ} {g : E → E} {L M : ℝ} (hc : Cvx f g L) (hb : ∀ x, ‖g x‖ ≤ M)
    {r : ℝ} (hr : 0 < r) :
    Cvx (fun p => r * ramp (1/2) (f p)) (fun p => r • ramp' (1/2) (f p) • g p)
      (r * (L + 2*M^2)) := by
  have hh : (0:ℝ) < 1/2 := by norm_num
  have h := Cvx.outer (ramp'_nonneg _) (ramp'_le _) (ramp_sub hh) (ramp'_lip hh)
    (by norm_num) hc hb
  norm_num at h
  exact h.smul hr.le

def link (s : Sensor E) (d : Device Y) (f : Pr Y Z → ℝ) (p : Pr E (Pr Y Z)) : ℝ :=
  d.rate * ramp (1/2) (s.read p.fst + d.f p.snd.fst) + d.gain^2 * f (d.gain⁻¹ • p.snd)

def push (s : Sensor E) (d : Device Y) (p : Pr E (Pr Y Z)) : ℝ :=
  ramp' (1/2) (s.read p.fst + d.f p.snd.fst)

def field (s : Sensor E) (d : Device Y) (g : Pr Y Z → Pr Y Z) (p : Pr E (Pr Y Z)) :=
  d.rate • push s d p • pr (s.slope p.fst) (pr (d.g p.snd.fst) (0:Z)) +
    pr (0:E) (d.gain • g (d.gain⁻¹ • p.snd))

def overhead (L M : ℝ) := 1 + L + 2*(4+M)^2

lemma link_cvx {s : Sensor E} {d : Device Y} {L M : ℝ}
    (hd : d.regular L M) (hl : 0 ≤ L) {f : Pr Y Z → ℝ} {g : Pr Y Z → Pr Y Z}
    {L' : ℝ} (hc : Cvx f g L') (hl' : 0 ≤ L') :
    Cvx (link s d f) (field s d g) (d.rate * overhead L M + L') := by
  let G := fun p : Pr E (Pr Y Z) => pr (s.slope p.fst) (pr (d.g p.snd.fst) (0:Z))
  have hi : Cvx (fun p : Pr E (Pr Y Z) => s.read p.fst + d.f p.snd.fst) G (1+L) := by
    have hh := (liftFirst (Z := Pr Y Z) s.cvx zero_le_one).add
      ((liftFirst (Z := Z) hd.1 hl).liftSnd hl)
    have he (p : Pr E (Pr Y Z)) :
        pr (s.slope p.fst) (0:Pr Y Z) + pr (0:E) (pr (d.g p.snd.fst) (0:Z)) = G p := by
      apply pr_ext <;> simp [G]
    simp_rw [he] at hh
    exact hh
  have hg (p : Pr E (Pr Y Z)) : ‖G p‖ ≤ 4 + M := by
    refine (norm_mk_le _ _).trans (add_le_add (s.bound _) ((norm_mk_le _ _).trans ?_))
    simpa using hd.2 p.snd.fst
  exact (gate hi hg d.rate_pos).add ((dilate hc d.gain_pos).liftSnd hl')

lemma link_bound (s : Sensor E) (d : Device Y) (g : Pr Y Z → Pr Y Z) (p : Pr E (Pr Y Z)) :
    ‖(field s d g p).fst‖ ≤ 4*d.rate := by
  have hp : 0 ≤ push s d p := ramp'_nonneg _ _
  have hu : push s d p ≤ 1 := ramp'_le _ _
  simp only [field, fst_add', fst_smul', pr_fst, add_zero, norm_smul,
    Real.norm_of_nonneg d.rate_pos.le, Real.norm_of_nonneg hp]
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul hu (s.bound _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    d.rate_pos.le

end LongTails.Proofs.SignedGate

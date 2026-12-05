import LongTails.Proofs.SeparableLogisticFiring
import LongTails.Proofs.SeparableLogisticRepeatedPath

namespace LongTails.Proofs.SeparableLogisticObtuse
open SeparableLogisticFiring (scalar_predecessor sigmoid_neg_le_exp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def drop (G : ι → ι → ℝ) (i : ι) (q : ℝ) (v : ι → ℝ) (j : ι) : ℝ :=
  v j - q * G i j

def pivots (G : ι → ι → ℝ) (d : ℝ) : List ι → (ι → ℝ) → Prop
  | [], _ => True
  | i::l, v => d ≤ v i ∧ pivots G d l (drop G i (v i) v)

noncomputable def advance (G : ι → ι → ℝ) (B : ℝ) (v : ι → ℝ) (j : ι) : ℝ :=
  v j + ∑ i, Real.sigmoid (-(B*v i)) * G i j

inductive Trace (G : ι → ι → ℝ) (B d M E : ℝ) :
    List ι → (ι → ℝ) → (ι → ℝ) → Prop where
  | nil (v : ι → ℝ) : Trace G B d M E [] v v
  | cons {i : ι} {l : List ι} {v u w : ι → ℝ}
      (mass : ∑ j, u j ≤ M) (positive : ∀ j, 0 ≤ u j)
      (hot : d ≤ Real.sigmoid (-(B*u i))) (step : ∀ j, |advance G B u j-v j| ≤ E)
      (tail : Trace G B d M E l u w) : Trace G B d M E (i::l) v w

omit [Fintype ι] in
lemma drop_nonneg {G : ι → ι → ℝ} (diag : ∀ i, G i i = 1)
    (off : ∀ i j, j ≠ i → G i j ≤ 0) {v : ι → ℝ} (pos : ∀ j, 0 ≤ v j)
    (i : ι) {q : ℝ} (hq : 0 ≤ q) (lim : q ≤ v i) (j : ι) : 0 ≤ drop G i q v j := by
  by_cases hj : j=i
  · subst j; simpa [drop, diag] using sub_nonneg.mpr lim
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hq (off i j hj)).trans (pos j))

lemma residual {G : ι → ι → ℝ} {f B δ q : ℝ} (diag : ∀ i, G i i = 1)
    (off : ∀ i j, j ≠ i → G i j ≤ -f) (entry : ∀ i j, |G i j| ≤ 1)
    (hB : 0 ≤ B) (hd : 0 < δ) (hf : 0 ≤ f) {v : ι → ℝ}
    (pos : ∀ j, 0 ≤ v j) (i : ι) (hq : δ/2 ≤ q)
    (fires : Real.sigmoid (-(B*(v i-q))) = q) (j : ι) :
    |advance G B (drop G i q v) j - v j| ≤
      (Fintype.card ι : ℝ) * Real.exp (-(B*(f*δ/2))) := by
  classical
  let u := drop G i q v
  let E := Real.exp (-(B*(f*δ/2)))
  have pivot : Real.sigmoid (-(B*u i)) = q := by simpa [u, drop, diag] using fires
  have cut : advance G B u j - v j = ∑ k ∈ Finset.univ.erase i, Real.sigmoid (-(B*u k))*G k j := by
    rw [advance, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), pivot]
    simp only [u,drop]
    ring
  rw [cut]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have cells (k : ι) (hk : k ∈ Finset.univ.erase i) :
      |Real.sigmoid (-(B*u k))*G k j| ≤ E := by
    have gap : f*δ/2 ≤ u k := by
      dsimp only [u, drop]
      have h := mul_le_mul_of_nonneg_left (off i k (Finset.ne_of_mem_erase hk)) (by linarith : 0 ≤ q)
      nlinarith only [h,pos k,mul_le_mul_of_nonneg_right hq hf]
    have small : Real.sigmoid (-(B*u k)) ≤ E :=
      (sigmoid_neg_le_exp _).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left gap hB)))
    rw [abs_mul, abs_of_nonneg (Real.sigmoid_nonneg _)]
    simpa using mul_le_mul small (entry k j) (abs_nonneg _) (Real.exp_pos _).le
  apply (Finset.sum_le_sum cells).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact_mod_cast Finset.card_le_univ (Finset.univ.erase i)

lemma inverse {G : ι → ι → ℝ} {f B δ M : ℝ}
    (diag : ∀ i, G i i = 1) (off : ∀ i j, j ≠ i → G i j ≤ -f)
    (total : ∀ i, 0 ≤ ∑ j, G i j) (entry : ∀ i j, |G i j| ≤ 1)
    (hB : 0 < B) (hd : 0 < δ) (hf : 0 ≤ f) (d1 : δ ≤ 1)
    (half : M ≤ 1/2) (scale : Real.log (2/δ)/B ≤ δ/2)
    (l : List ι) (v u : ι → ℝ) (hot : pivots G (2*δ) l v)
    (pv : ∀ j, 0 ≤ v j) (pu : ∀ j, 0 ≤ u j) (mass : ∑ j, u j ≤ M)
    (θ : ℝ) (under : ∀ j, θ*v j ≤ u j) (unit : θ ≤ 1)
    (room : 1/2 + l.length * (Real.log (2/δ)/B/δ) ≤ θ) :
    ∃ w, (∀ j, 0 ≤ w j) ∧ (∑ j, w j ≤ M) ∧
      Trace G B (δ/2) M ((Fintype.card ι : ℝ)*Real.exp (-(B*(f*δ/2)))) l u w := by
  have off0 i j (ne : j ≠ i) : G i j ≤ 0 := (off i j ne).trans (neg_nonpos.mpr hf)
  let e := Real.log (2/δ)/B/δ
  have ep : 0 ≤ e := by
    have logpos := Real.log_nonneg (show 1 ≤ 2/δ by rw [le_div_iff₀ hd]; linarith)
    dsimp [e]; positivity
  induction l generalizing v u θ with
  | nil => exact ⟨u, pu, mass, .nil _⟩
  | cons i l ih =>
    obtain ⟨ready, more⟩ := hot
    change 1/2+(_ : ℝ)*e ≤ θ at room
    simp only [List.length_cons,Nat.cast_succ] at room
    have next : 1/2+(l.length : ℝ)*e ≤ θ-e := by linarith
    have pe := mul_nonneg (Nat.cast_nonneg l.length : 0 ≤ (l.length : ℝ)) ep
    have θh : 1/2 ≤ θ := by linarith
    have eligible : δ ≤ u i := by
      nlinarith only [under i, mul_le_mul_of_nonneg_left ready (show 0 ≤ θ by linarith),mul_le_mul_of_nonneg_right θh hd.le]
    have upper := (Finset.single_le_sum (fun j _ => pu j) (Finset.mem_univ i)).trans (mass.trans half)
    obtain ⟨q, qlo, qhi, err, fires⟩ := scalar_predecessor hB hd eligible upper scale
    have qp : 0 ≤ q := by linarith
    have small (j : ι) : 0 ≤ drop G i q u j := drop_nonneg diag off0 pu i qp qhi j
    have smaller (j : ι) : 0 ≤ drop G i (v i) v j := drop_nonneg diag off0 pv i (pv i) le_rfl j
    have amass : ∑ j, drop G i q u j ≤ M := by
      simp only [drop,Finset.sum_sub_distrib, ←Finset.mul_sum]
      exact (sub_le_self _ (mul_nonneg qp (total i))).trans mass
    have dval : e*δ=Real.log (2/δ)/B := div_mul_cancel₀ _ hd.ne'
    have pivotal : (θ-e)*v i ≤ q := by
      nlinarith only [under i,err,dval,mul_le_mul_of_nonneg_right (show δ ≤ v i by linarith) ep]
    have cmp (j : ι) : (θ-e)*drop G i (v i) v j ≤ drop G i q u j := by
      by_cases eq : j=i
      · subst j; simpa [drop,diag] using sub_nonneg.mpr qhi
      · dsimp only [drop]
        nlinarith only [mul_le_mul_of_nonpos_right pivotal (off0 i j eq),
          under j, mul_nonneg ep (pv j)]
    obtain ⟨w,pw,wm,trace⟩ := ih _ _ more smaller small amass (θ-e) cmp (by linarith) next
    exact ⟨w,pw,wm,.cons amass small (by simpa [drop, diag] using fires.symm ▸ qlo)
      (residual diag off entry hB.le hd hf pu i qlo fires) trace⟩

end LongTails.Proofs.SeparableLogisticObtuse

namespace LongTails.Proofs.SeparableLogisticObtuse
open SeparableLogisticShadow (sigmoid_lip)
open SeparableLogisticFiring (sigmoid_neg_le_exp)
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticTrajectory (point)
open SeparableLogisticRepeatedData (normalized sum_rows)
open SeparableLogisticHelper (make)
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma dose_dist {B d : ℝ} (hB : 0 ≤ B) {x y : ℝ} (dist : |x-y| ≤ d) :
    |Real.sigmoid (-(B*x))-Real.sigmoid (-(B*y))| ≤ B*d := by
  apply (sigmoid_lip _ _).trans
  rw [show -(B*x)- -(B*y) = -B*(x-y) by ring,abs_mul,abs_neg,abs_of_nonneg hB]
  exact mul_le_mul_of_nonneg_left dist hB

omit [DecidableEq ι] in
lemma advance_dist {B d : ℝ} (hB : 0 ≤ B) {G : ι → ι → ℝ} (entry : ∀ i j, |G i j| ≤ 1)
    {u v : ι → ℝ} (dist : ∀ i, |u i-v i| ≤ d) (k : ι) :
    |advance G B u k - advance G B v k| ≤ (1+Fintype.card ι*B)*d := by
  let p (u : ι→ℝ) (i : ι) := Real.sigmoid (-(B*u i))
  have split : advance G B u k - advance G B v k =
      (u k-v k) + ∑ i, (p u i-p v i)*G i k := by
    simp [advance,p,sub_mul,Finset.sum_sub_distrib]; ring
  rw [split]
  apply (abs_add_le _ _).trans
  have cells (i : ι) : |(p u i-p v i)*G i k| ≤ B*d := by
    rw [abs_mul]
    have diff := dose_dist hB (dist i)
    simpa only [mul_one] using mul_le_mul diff (entry i k) (abs_nonneg _) ((abs_nonneg _).trans diff)
  have sum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum (fun i _ => cells i))
  apply (add_le_add (dist k) sum).trans_eq
  simp [nsmul_eq_mul]; ring

omit [DecidableEq ι] in
lemma Trace.replay {G : ι → ι → ℝ} {B d M E ghost : ℝ} (entry : ∀ i j, |G i j| ≤ 1)
    (hB : 0 ≤ B) {l : List ι} {v w : ι → ℝ} (h : Trace G B d M E l v w)
    (ψ : ℕ → ι → ℝ) (e : ℕ → ℝ) (ini : ∀ i, |ψ 0 i-w i| ≤ e 0)
    (step : ∀ t < l.length, (∀ i, ψ t i ≤ M+e t) →
      ∀ i, |ψ (t+1) i-advance G B (ψ t) i| ≤ ghost)
    (grow : ∀ t < l.length, ghost+(1+Fintype.card ι*B)*e t+E ≤ e (t+1)) :
    (∀ i, |ψ l.length i-v i| ≤ e l.length) ∧
    ∀ t < l.length, ∃ i, d-B*e t ≤ Real.sigmoid (-(B*ψ t i)) := by
  induction h with
  | nil v => exact ⟨ini,fun t h => by simp at h⟩
  | @cons i l v u w m pos hot back tail ih =>
    obtain ⟨arrive,seen⟩ := ih ini
      (fun t ht => step t (by simp; omega)) (fun t ht => grow t (by simp; omega))
    have upper (j : ι) : ψ l.length j ≤ M+e l.length := by
      have cell := (Finset.single_le_sum (fun k _ => pos k) (Finset.mem_univ j)).trans m
      linarith [(abs_le.mp (arrive j)).2]
    have age : l.length < (i::l).length := by simp
    refine ⟨fun j => ?_,fun t ht => ?_⟩
    · have triangle := abs_add_three (ψ (l.length+1) j-advance G B (ψ l.length) j)
        (advance G B (ψ l.length) j-advance G B u j) (advance G B u j-v j)
      simp only [sub_add_sub_cancel] at triangle
      exact triangle.trans ((add_le_add (add_le_add (step _ age upper j)
        (advance_dist hB entry arrive j)) (back j)).trans (grow _ age))
    · by_cases htl : t < l.length
      · exact seen t htl
      · have eq : t=l.length := by simp at ht; omega
        subst t
        exact ⟨i,by linarith [(abs_le.mp (dose_dist hB (arrive i))).1]⟩

variable {p : Params} {r m : ℕ}

lemma physical_step (index : (Fin r ⊕ Fin m) ≃ Fin p.n) (u : Point p)
    (v : Fin r → Point p) (weights : Fin r → ℝ) {g B : ℝ}
    (hg : 0 ≤ g) (pos : ∀ i, 0 ≤ weights i) (hu : ‖u‖=1)
    (perp : ∀ i, ⟪u,v i⟫=0) (hB : 0 ≤ B)
    (cross : ∀ i, (m:ℝ)*|⟪make u v weights g,g • u+v i⟫| ≤ 1) (t : ℕ) :
    let y := fun i => g • u+v i
    let x := normalized index y (make u v weights g)
    let ψ := fun j i => ⟪point x B (j+1),y i⟫
    (∀ i, ψ t i ≤ (p.n:ℝ)*g^2/2) →
    ∀ i, |ψ (t+1) i-advance (fun k j=>⟪y k,y j⟫) B (ψ t) i| ≤
      Real.exp (-(B*((p.n:ℝ)*g^2/2))) := by
  intro y x ψ active i
  let h := make u v weights g
  let W := point x B (t+1)
  have axis (j : Fin p.n) : ⟪u,x j⟫=g := by
    obtain ⟨k,rfl⟩ := index.surjective j
    cases k <;> simp [x,y,normalized,make,inner_add_right,inner_sub_right,inner_sum,real_inner_smul_right,perp,hu]
  have slope : (p.n:ℝ)*g^2/2 ≤ g*⟪W,u⟫ := by
    rw [real_inner_comm u W]
    nlinarith only [mul_le_mul_of_nonneg_left (SeparableLogisticRepeatedPath.axial x u B g hg axis t) hg]
  have warm := SeparableLogisticHelperMultiplicity.passive_score u W v weights g _ pos slope active
  have cold : Real.sigmoid (-(B*⟪W,h⟫)) ≤ Real.exp (-(B*((p.n:ℝ)*g^2/2))) :=
    (sigmoid_neg_le_exp _).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left warm hB)))
  have split : ψ (t+1) i-advance (fun k j => ⟪y k,y j⟫) B (ψ t) i =
      Real.sigmoid (-(B*⟪W,h⟫)) * ((m:ℝ)*⟪h,y i⟫) := by
    change ⟪W+∑ j,Real.sigmoid (-(B*⟪W,x j⟫)) • x j,y i⟫-_=_
    rw [inner_add_left,sum_inner]
    simp only [real_inner_smul_left]
    rw [sum_rows index y h (fun k => Real.sigmoid (-(B*⟪W,k⟫))*⟪k,y i⟫)]
    simp [advance,ψ,W,h,nsmul_eq_mul]; ring
  rw [split, abs_mul, abs_mul, abs_of_nonneg (Real.sigmoid_nonneg _), abs_of_nonneg (Nat.cast_nonneg m)]
  simpa using mul_le_mul cold (cross i) (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) ((Real.exp_pos _).le)

end LongTails.Proofs.SeparableLogisticObtuse

import LongTails.Proofs.SeparableLogisticBoxInverse
import LongTails.Proofs.SeparableLogisticGramInverse

namespace LongTails.Proofs.SeparableLogisticWeightedBox

open LongTails.Proofs.SeparableLogisticBoxInverse
open LongTails.Proofs.SeparableLogisticGramInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma fixed (l u d : ι → ℝ) (hlu : l ≤ u) (hd : ∀ i,0 < d i) (f : (ι → ℝ) → ι → ℝ)
    (hmap : Set.MapsTo f (Set.Icc l u) (Set.Icc l u)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hcon : ∀ q ∈ Set.Icc l u,∀ r ∈ Set.Icc l u,∀ D : ℝ,0 ≤ D →
      (∀ i,|q i-r i| ≤ d i*D) → ∀ i,|f q i-f r i| ≤ d i*(ρ*D)) :
    ∃ q ∈ Set.Icc l u,f q=q := by
  let L := fun i => l i/d i
  let U := fun i => u i/d i
  let x := fun (q : ι → ℝ) i => d i*q i
  let F := fun q i => f (x q) i/d i
  have hb {q : ι → ℝ} (hq : q ∈ Set.Icc L U) : x q ∈ Set.Icc l u := by
    constructor
    · intro i; simpa only [x,mul_comm (d i) _] using (div_le_iff₀ (hd i)).mp (hq.1 i)
    · intro i; simpa only [x,mul_comm (d i) _] using (le_div_iff₀ (hd i)).mp (hq.2 i)
  have hf : Set.MapsTo F (Set.Icc L U) (Set.Icc L U) := fun q hq =>
    ⟨fun i => div_le_div_of_nonneg_right ((hmap (hb hq)).1 i) (hd i).le,
     fun i => div_le_div_of_nonneg_right ((hmap (hb hq)).2 i) (hd i).le⟩
  have hU : L ≤ U := fun i => div_le_div_of_nonneg_right (hlu i) (hd i).le
  obtain ⟨q,hq,he⟩ := box_fixed L U hU F hf hρ hρ' (by
    intro q hq r hr i
    have h (j : ι) : |x q j-x r j| ≤ d j*‖q-r‖ := by
      dsimp only [x]; rw [← mul_sub,abs_mul,abs_of_pos (hd j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (q-r) j) (hd j).le
    have hh := hcon (x q) (hb hq) (x r) (hb hr) _ (norm_nonneg _) h i
    dsimp only [F]; rw [← sub_div,abs_div,abs_of_pos (hd i),div_le_iff₀ (hd i)]
    linarith only [hh])
  refine ⟨x q,hb hq,?_⟩
  funext i
  exact ((div_eq_iff (hd i).ne').mp (congrFun he i)).trans (mul_comm _ _)

lemma odds_mass {m a x y : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hx : a ≤ x) (hx' : x ≤ m/2) (hy : a ≤ y) (hy' : y ≤ m/2) :
    |odds (x/m)-odds (y/m)| ≤ (2/a)*|x-y| := by
  have h := odds_lip (div_pos ha hm) (x := x/m) (y := y/m)
    ⟨div_le_div_of_nonneg_right hx hm.le,(div_le_iff₀ hm).mpr (by linarith)⟩
    ⟨div_le_div_of_nonneg_right hy hm.le,(div_le_iff₀ hm).mpr (by linarith)⟩
  rw [← sub_div,abs_div,abs_of_pos hm] at h
  convert h using 1
  field_simp

lemma off_scaled {K : ι → ι → ℝ} (hK : ∀ i j,0 ≤ K i j) (x y d : ι → ℝ)
    {D : ℝ} (hx : ∀ j,|x j-y j| ≤ d j*D) (i : ι) :
    |off K x i-off K y i| ≤ off K d i*D := by
  unfold off
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [← mul_sub,abs_mul,abs_of_nonneg (hK i j),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx j) (hK i j)

end LongTails.Proofs.SeparableLogisticWeightedBox

namespace LongTails.Proofs.SeparableLogisticWeightedInverse

open LongTails.Proofs.SeparableLogisticBoxInverse
open LongTails.Proofs.SeparableLogisticGramInverse
open LongTails.Proofs.SeparableLogisticWeightedBox
open LongTails.Proofs.SeparableLogisticFiring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma odds_order {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) : odds y ≤ odds x := by
  have h := hx.trans_le hxy
  apply Real.log_le_log (div_pos (by linarith) h)
  rw [div_le_div_iff₀ h hx]; nlinarith

lemma exists_step (K : ι → ι → ℝ) (v m D : ι → ℝ) (a : ι) {l u : ℝ}
    (hK : ∀ i j,0 ≤ K i j) (hrows : ∀ i,(∑ j ∈ Finset.univ.erase i,K i j) ≤ 3)
    (hm : ∀ i,0 < m i) (hl : 16 ≤ l) (hlu : l ≤ u) (hu : u ≤ m a/2)
    (hD : ∀ i,0 ≤ D i) (hD' : ∀ i,D i ≤ 1/64)
    (hlo : l ≤ v a-odds (l/m a)) (hhi : v a+3/64-odds (u/m a) ≤ u)
    (hcold : ∀ i ≠ a,m i*Real.exp (-(v i-D i+K i a*l)) ≤ D i) :
    ∃ q : ι → ℝ,l ≤ q a ∧ q a ≤ u ∧ (∀ i ≠ a,0 ≤ q i ∧ q i ≤ D i) ∧
      ∀ i,q i=m i*Real.sigmoid (-(v i-q i+off K q i)) := by
  let L := fun i => if i=a then l else 0
  let U := fun i => if i=a then u else D i
  let W := fun i => if i=a then (8:ℝ) else 1
  let y := fun (q : ι → ℝ) i => v i-q i+off K q i
  let F := fun q i => if i=a then v a+off K q a-odds (q a/m a) else m i*Real.sigmoid (-(y q i))
  have hlp : 0 < l := by linarith
  have hlu' : L ≤ U := fun i => by by_cases hi : i=a <;> simp [L,U,hi,hlu,hD]
  have hW (i : ι) : 0 < W i := by dsimp only [W]; split <;> norm_num
  have primary {q : ι → ℝ} (hq : q ∈ Set.Icc L U) : l ≤ q a ∧ q a ≤ u := by
    simpa only [L,U,ite_eq_left rfl] using And.intro (hq.1 a) (hq.2 a)
  have secondary {q : ι → ℝ} (hq : q ∈ Set.Icc L U) (i : ι) (hi : i ≠ a) : 0 ≤ q i ∧ q i ≤ D i := by
    simpa only [L,U,ite_eq_right hi] using And.intro (hq.1 i) (hq.2 i)
  have pos {q : ι → ℝ} (hq : q ∈ Set.Icc L U) (i : ι) : 0 ≤ q i := by
    by_cases hi : i=a
    · subst i; exact hlp.le.trans (primary hq).1
    · exact (secondary hq i hi).1
  have cold {q : ι → ℝ} (hq : q ∈ Set.Icc L U) (i : ι) (hi : i ≠ a) :
      v i-D i+K i a*l ≤ y q i := by
    have h := (mul_le_mul_of_nonneg_left (primary hq).1 (hK i a)).trans (off_lower K q hK (pos hq) i a hi.symm)
    dsimp only [y]; linarith only [h,(secondary hq i hi).2]
  have ufrac : u/m a < 1 := (div_lt_one (hm a)).mpr (by linarith [hm a])
  have qfrac {q : ι → ℝ} (hq : q ∈ Set.Icc L U) :
      l/m a ≤ q a/m a ∧ q a/m a ≤ u/m a :=
    ⟨div_le_div_of_nonneg_right (primary hq).1 (hm a).le,div_le_div_of_nonneg_right (primary hq).2 (hm a).le⟩
  have fields {q : ι → ℝ} (hq : q ∈ Set.Icc L U) : l ≤ F q a ∧ F q a ≤ u := by
    have hh := off_upper K q hK a (fun j hj => (secondary hq j hj).2.trans (hD' j))
    have ho := hh.trans (mul_le_mul_of_nonneg_right (hrows a) (by norm_num : 0 ≤ (1/64:ℝ)))
    have hpos : 0 ≤ off K q a := Finset.sum_nonneg (fun j _ => mul_nonneg (hK _ _) (pos hq j))
    obtain ⟨h₁,h₂⟩ := qfrac hq
    have ha := odds_order (div_pos hlp (hm a)) h₁ (h₂.trans_lt ufrac)
    have hb := odds_order ((div_pos hlp (hm a)).trans_le h₁) h₂ ufrac
    simp only [F,ite_eq_left rfl]
    constructor <;> linarith only [ha,hb,hlo,hhi,ho,hpos]
  have hmap : Set.MapsTo F (Set.Icc L U) (Set.Icc L U) := by
    intro q hq
    have hh (i : ι) (hi : i ≠ a) : 0 ≤ F q i ∧ F q i ≤ D i := by
      simp only [F,ite_eq_right hi]
      exact ⟨mul_nonneg (hm i).le (Real.sigmoid_nonneg _),(mul_le_mul_of_nonneg_left
        ((sigmoid_neg_le_exp _).trans (Real.exp_le_exp.mpr (neg_le_neg (cold hq i hi)))) (hm i).le).trans (hcold i hi)⟩
    constructor <;> intro i
    · by_cases hi : i=a
      · subst i; simpa only [L,ite_eq_left rfl] using (fields hq).1
      · simpa only [L,ite_eq_right hi] using (hh i hi).1
    · by_cases hi : i=a
      · subst i; simpa only [U,ite_eq_left rfl] using (fields hq).2
      · simpa only [U,ite_eq_right hi] using (hh i hi).2
  obtain ⟨q,hq,hf⟩ := fixed L U W hlu' hW F hmap (ρ := 1/2) (by norm_num) (by norm_num) (by
    intro q hq r hr X hX hdiff i
    have h (i : ι) : |off K q i-off K r i| ≤ off K W i*X := off_scaled hK q r W hdiff i
    by_cases hi : i=a
    · subst i
      have ho := odds_mass (hm a) hlp (primary hq).1 ((primary hq).2.trans hu) (primary hr).1 ((primary hr).2.trans hu)
      have hoff := (off_upper K W hK a (d := 1) (fun j hj => by simp [W,hj])).trans (by simpa using hrows a)
      have hb := (h a).trans (mul_le_mul_of_nonneg_right hoff hX)
      have hh := hdiff a
      simp only [W,ite_eq_left rfl] at hh ⊢
      have hc : 2/l ≤ 1/8 := (div_le_iff₀ hlp).mpr (by linarith)
      have hod := ho.trans (mul_le_mul hc hh (abs_nonneg _) (by norm_num))
      rw [show F q a-F r a=(off K q a-off K r a)-(odds (q a/m a)-odds (r a/m a)) by simp [F]; ring]
      exact (abs_sub _ _).trans (by linarith only [hb,hod])
    · have hW' (j : ι) : W j ≤ 8 := by dsimp only [W]; split <;> norm_num
      have h₁ := (off_upper K W hK i (fun j _ => hW' j)).trans (mul_le_mul_of_nonneg_right (hrows i) (by norm_num : (0:ℝ) ≤ 8))
      have hq' := hdiff i
      simp only [W,ite_eq_right hi,one_mul] at hq' ⊢
      have h₂ : |y q i-y r i| ≤ 25*X := by
        rw [show y q i-y r i=(off K q i-off K r i)-(q i-r i) by dsimp [y]; ring]
        apply (abs_sub _ _).trans
        linarith only [hq',(h i).trans (mul_le_mul_of_nonneg_right h₁ hX)]
      have h₃ := sigmoid_tail_lip (neg_le_neg (cold hq i hi)) (neg_le_neg (cold hr i hi))
      rw [show -(y q i)- -(y r i)= -(y q i-y r i) by ring,abs_neg] at h₃
      simp only [F,ite_eq_right hi,← mul_sub,abs_mul,abs_of_pos (hm i)]
      have h₄ := mul_le_mul_of_nonneg_left h₃ (hm i).le
      have h₅ := mul_le_mul ((hcold i hi).trans (hD' i)) h₂ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/64)
      linarith only [h₄,h₅,hX])
  refine ⟨q,(primary hq).1,(primary hq).2,secondary hq,?_⟩
  intro i
  by_cases hi : i=a
  · subst i
    have hf' := congrFun hf a
    simp only [F,ite_eq_left rfl] at hf'
    rw [show v a-q a+off K q a=odds (q a/m a) by linarith only [hf']]
    have hqp := div_pos (hlp.trans_le (primary hq).1) (hm a)
    rw [Real.sigmoid_def,neg_neg,odds,Real.exp_log (div_pos (by linarith [(qfrac hq).2]) hqp)]
    field_simp [(hm a).ne',(hlp.trans_le (primary hq).1).ne']
    ring
  · simpa only [F,ite_eq_right hi,y] using (congrFun hf i).symm

end LongTails.Proofs.SeparableLogisticWeightedInverse

namespace LongTails.Proofs.SeparableLogisticCenteredStep

open LongTails.Proofs.SeparableLogisticBoxInverse
open LongTails.Proofs.SeparableLogisticGramInverse
open LongTails.Proofs.SeparableLogisticWeightedInverse

noncomputable def offset (m w : ℝ) := Real.log (m/(8*w))

lemma reset {m w q : ℝ} (hm : 0 < m) (hw : 0 < w) (hq : 0 < q) (hu : q ≤ m/2) :
    odds (q/m)-offset m w=Real.log (8*w/q)+Real.log (1-q/m) := by
  have hq' : 0 < 1-q/m := by
    have h := (div_le_iff₀ hm).mpr (by linarith : q ≤ 1/2*m)
    linarith
  unfold odds offset
  rw [Real.log_div hq'.ne' (div_pos hq hm).ne',Real.log_div hq.ne' hm.ne',
    Real.log_div hm.ne' (by positivity),Real.log_div (by positivity) hq.ne']
  ring

lemma bounds {m w Y : ℝ} (hm : 0 < m) (hw : 1 ≤ w) (hY : 32 ≤ Y) (hcap : 2*Y ≤ m/2)
    (hlog : 2*Real.log (16*w) ≤ Y) :
    Y/2 ≤ Y+offset m w-odds ((Y/2)/m) ∧ Y+offset m w+3/64-odds ((2*Y)/m) ≤ 2*Y := by
  have hw' : 0 < w := by linarith
  have hl : Y/2 ≤ m/2 := by linarith
  have hr := reset hm hw' (by linarith : 0 < Y/2) hl
  have hh := reset hm hw' (by linarith : 0 < 2*Y) hcap
  have hq : 8*w/(Y/2) ≤ 16*w := (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_le_mul_of_nonneg_right hY hw'.le])
  have h₁ := Real.log_le_log (by positivity : 0 < 8*w/(Y/2)) hq
  have h₂ := Real.log_nonpos (sub_nonneg.mpr ((div_le_one hm).mpr (by linarith : Y/2 ≤ m)))
    (by linarith [div_nonneg (by linarith : 0 ≤ Y/2) hm.le] : 1-Y/2/m ≤ 1)
  have h₃ : 1/2 ≤ 1-2*Y/m := by linarith [(div_le_iff₀ hm).mpr (by linarith : 2*Y ≤ 1/2*m)]
  have h₄ := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) h₃
  rw [one_div,Real.log_inv] at h₄
  have h₅ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hz : 0 < 2*Y/(8*w) := by positivity
  have hi : 8*w/(2*Y)=(2*Y/(8*w))⁻¹ := by field_simp
  rw [hi,Real.log_inv] at hh
  have h₆ := Real.log_le_sub_one_of_pos hz
  have h₇ : 2*Y/(8*w) ≤ Y/4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ Y)])
  constructor <;> linarith only [hr,hh,hlog,hY,h₁,h₂,h₄,h₅,h₆,h₇]

lemma residual {m w q : ℝ} (hm : 0 < m) (hw : 1 ≤ w) (hq : 0 < q) (hu : q ≤ m/2) :
    -(q/(8*w))-1 ≤ odds (q/m)-offset m w := by
  have hw' : 0 < w := by linarith
  rw [reset hm hw' hq hu,show 8*w/q=(q/(8*w))⁻¹ by field_simp,Real.log_inv]
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) (show 1/2 ≤ 1-q/m by
    linarith [(div_le_iff₀ hm).mpr (by linarith : q ≤ 1/2*m)])
  rw [one_div,Real.log_inv] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos (by positivity : 0 < q/(8*w))]

lemma cold_exp {m w y : ℝ} (hm : 0 < m) (hw : 0 < w) :
    m*Real.exp (-(offset m w+y))=8*w*Real.exp (-y) := by
  rw [neg_add,Real.exp_add,Real.exp_neg,offset,Real.exp_log (div_pos hm (by positivity))]
  field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def reverseStep (K : ι → ι → ℝ) (Y q : ι → ℝ) (i : ι) := Y i-q i+off K q i

lemma exact_step (K : ι → ι → ℝ) (m w Y D : ι → ℝ) (a : ι)
    (hK : ∀ i j,0 ≤ K i j) (hrows : ∀ i,(∑ j ∈ Finset.univ.erase i,K i j) ≤ 3)
    (hm : ∀ i,0 < m i) (hw : ∀ i,1 ≤ w i) (hD : ∀ i,0 ≤ D i) (hD' : ∀ i,D i ≤ 1/64)
    (hY : 32 ≤ Y a) (hcap : 2*Y a ≤ m a/2) (hlog : 2*Real.log (16*w a) ≤ Y a)
    (hcold : ∀ i ≠ a,8*w i*Real.exp (-(Y i-D i+K i a*(Y a/2))) ≤ D i) :
    ∃ q : ι → ℝ,Y a/2 ≤ q a ∧ q a ≤ 2*Y a ∧ (∀ i ≠ a,0 ≤ q i ∧ q i ≤ D i) ∧
      (∀ i,q i=m i*Real.sigmoid (-(offset (m i) (w i)+reverseStep K Y q i))) ∧
      reverseStep K Y q a=odds (q a/m a)-offset (m a) (w a) ∧
      ∀ i ≠ a,Y i+K i a*q a-D i ≤ reverseStep K Y q i := by
  let v := fun i => Y i+offset (m i) (w i)
  have bound := bounds (hm a) (hw a) hY hcap hlog
  obtain ⟨q,hl,hu,hn,hq⟩ := exists_step K v m D a hK hrows hm (by linarith : 16 ≤ Y a/2)
    (by linarith : Y a/2 ≤ 2*Y a) hcap hD hD' bound.1 bound.2 (by
    intro i hi
    have hh := cold_exp (m := m i) (w := w i) (y := Y i-D i+K i a*(Y a/2)) (hm i) (by linarith [hw i])
    rw [show v i-D i+K i a*(Y a/2)=offset (m i) (w i)+(Y i-D i+K i a*(Y a/2)) by dsimp only [v]; ring,hh]
    exact hcold i hi)
  have hf (i : ι) : q i=m i*Real.sigmoid (-(offset (m i) (w i)+reverseStep K Y q i)) := by
    convert hq i using 3; dsimp [v,reverseStep]; ring
  have hp (i : ι) : 0 ≤ q i := by
    by_cases hi : i=a
    · subst i; linarith
    · exact (hn i hi).1
  have hqa : 0 < q a := by linarith
  refine ⟨q,hl,hu,hn,hf,?_,?_⟩
  · have h := hf a
    let t := offset (m a) (w a)+reverseStep K Y q a
    have ht : q a/m a=Real.sigmoid (-t) := (div_eq_iff (hm a).ne').mpr (by rw [h,mul_comm])
    have hval : (1-q a/m a)/(q a/m a)=Real.exp t := by
      rw [ht,Real.sigmoid_def,neg_neg]; field_simp; ring
    unfold odds
    rw [hval,Real.log_exp]
    dsimp only [t]; ring
  · intro i hi
    have hh := off_lower K q hK hp i a hi.symm
    dsimp only [reverseStep]; linarith only [hh,(hn i hi).2]

end LongTails.Proofs.SeparableLogisticCenteredStep

namespace LongTails.Proofs.SeparableLogisticPriority

abbrev Site (k : ℕ) := Fin (k+1) × Bool

def mate {k : ℕ} (i : Site k) : Site k := (i.1,!i.2)

lemma mate_ne {k : ℕ} (i : Site k) : mate i ≠ i := by
  obtain ⟨i,b⟩ := i; cases b <;> simp [mate]

def eligible {k : ℕ} (w : Fin (k+1) → ℝ) (Y : Site k → ℝ) (i : Site k) := w i.1 ≤ Y i

def regular {k : ℕ} (w : Fin (k+1) → ℝ) (Y : Site k → ℝ) (a : Site k) : Prop :=
  eligible w Y a ∧ ∀ i,eligible w Y i → i.1.val ≤ a.1.val

inductive Pick {k : ℕ} (w : Fin (k+1) → ℝ) (Y : Site k → ℝ) (p a : Site k) : Prop
  | ready (h : regular w Y a) (hd : a.1.val ≤ p.1.val+1)
  | relay (hi : a.1.val=p.1.val+1) (hbusy : ∃ i,eligible w Y i ∧ a.1.val < i.1.val)

lemma select {k : ℕ} (w : Fin (k+1) → ℝ) (Y : Site k → ℝ) (p : Site k)
    (hel : ∃ i,eligible w Y i) : ∃ a,Pick w Y p a := by
  classical
  let S := Finset.univ.filter (eligible w Y)
  obtain ⟨i,hi⟩ := hel
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hle⟩ := Finset.exists_max_image S (fun a : Site k => a.1.val) hs
  have hj' : eligible w Y j := (Finset.mem_filter.mp hj).2
  by_cases hd : j.1.val ≤ p.1.val+1
  · exact ⟨j,.ready ⟨hj',fun i h => hle i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩ hd⟩
  · have hl : p.1.val+1 < k+1 := lt_trans (lt_of_not_ge hd) j.1.isLt
    exact ⟨(⟨p.1.val+1,hl⟩,false),.relay rfl ⟨j,hj',lt_of_not_ge hd⟩⟩

lemma warm {k : ℕ} {w : Fin (k+1) → ℝ} {Y : Site k → ℝ} {p a : Site k}
    {b : ℝ} (hb : b ≤ 1) (hw : ∀ i,0 ≤ w i) (hselect : Pick w Y p a)
    (hfront : ∀ i,p.1.val < i.1.val → b*w i.1 ≤ Y i) : b*w a.1 ≤ Y a := by
  cases hselect with
  | ready h _ =>
    exact (by simpa using mul_le_mul_of_nonneg_right hb (hw a.1) : b*w a.1 ≤ w a.1).trans h.1
  | relay hi _ => exact hfront a (by omega)

lemma distinct {k : ℕ} {w : Fin (k+1) → ℝ} {Y : Site k → ℝ} {p a : Site k}
    (hselect : Pick w Y p a) (hhot : Y p < w p.1) : a ≠ p := by
  intro h; subst a
  cases hselect with
  | ready h _ => exact (not_le_of_gt hhot) h.1
  | relay hi _ => omega

lemma ascending {k : ℕ} {w : Fin (k+1) → ℝ} {Y : Site k → ℝ} {p a : Site k}
    (hselect : Pick w Y p a) (ha : a.1.val < p.1.val) :
    regular w Y a ∧ Y (mate p) < w p.1 := by
  cases hselect with
  | ready h _ =>
    refine ⟨h,?_⟩
    by_contra! hh
    have := h.2 (mate p) hh
    change p.1.val ≤ a.1.val at this
    omega
  | relay hi _ => omega

lemma advance {k : ℕ} {w : Fin (k+1) → ℝ} {Y : Site k → ℝ} {p a : Site k}
    (hselect : Pick w Y p a) : a.1.val ≤ p.1.val+1 := by
  cases hselect with
  | ready _ h => exact h
  | relay h _ => omega

end LongTails.Proofs.SeparableLogisticPriority

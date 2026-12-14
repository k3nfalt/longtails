import LongTails.Proofs.SeparableLogisticBoxInverse
import LongTails.Proofs.SeparableLogisticGramInverse

namespace LongTails.Proofs.SeparableLogisticWeightedInverse

open LongTails.Proofs.SeparableLogisticBoxInverse
open LongTails.Proofs.SeparableLogisticGramInverse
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
  let y := fun (q : ι → ℝ) i => v i-q i+off K q i
  let F := fun q i => if i=a then v a+off K q a-odds (q a/m a) else m i*Real.sigmoid (-(y q i))
  have hlp : 0 < l := by linarith
  have hlu' : L ≤ U := fun i => by by_cases hi : i=a <;> simp [L,U,hi,hlu,hD]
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
  have hcont : ∀ q ∈ Set.Icc L U, ∀ i, ContinuousAt (fun r => F r i) q := by
    intro q hq i
    by_cases hi : i=a
    · simp only [F, ite_eq_left hi]
      have quotient : Continuous (fun r : ι → ℝ => r a / m a) := (continuous_apply a).div_const _
      have ho := (continuousAt_odds (div_pos (hlp.trans_le (primary hq).1) (hm a))
        ((qfrac hq).2.trans_lt ufrac)).comp (f := fun r : ι → ℝ => r a / m a)
          quotient.continuousAt
      exact (continuousAt_const.add (continuous_off K a).continuousAt).sub ho
    · simp only [F, ite_eq_right hi]
      exact (continuous_const.mul (continuous_sigmoid.comp
        ((continuous_const.sub (continuous_apply i)).add (continuous_off K i)).neg)).continuousAt
  let c (i : ι) : ℝ := if i=a then 1 else 12
  have ca : c a=1 := ite_eq_left rfl
  have ci {i : ι} (hi : i ≠ a) : c i=12 := ite_eq_right hi
  have contract {q r : ι → ℝ} (hq : q ∈ Set.Icc L U) (hr : r ∈ Set.Icc L U) {A : ℝ}
      (h : ∀ i, c i*|q i-r i| ≤ A) (i : ι) : c i*|F q i-F r i| ≤ 3/4*A := by
    have ha : |q a-r a| ≤ A := by have := h a; rwa [ca,one_mul] at this
    have hj {j : ι} (hj : j ≠ a) : |q j-r j| ≤ A/12 := by have := h j; rw [ci hj] at this; linarith
    have A0 := (abs_nonneg _).trans ha
    by_cases hi : i=a
    · subst i
      have o := (off_close K q r hK a (fun j => hj)).trans
        (mul_le_mul_of_nonneg_right (hrows a) (by linarith : 0 ≤ A/12))
      have d := odds_close (m := m a) (hl.trans (primary hq).1) (hl.trans (primary hr).1)
        ((primary hq).2.trans hu) ((primary hr).2.trans hu)
      simp only [F,ite_eq_left rfl,ca,one_mul]
      rw [show v a+off K q a-odds (q a/m a)-(v a+off K r a-odds (r a/m a))=
        (off K q a-off K r a)-(odds (q a/m a)-odds (r a/m a)) by ring]
      exact (abs_sub _ _).trans (by linarith)
    · have all (j : ι) : |q j-r j| ≤ A := by
        by_cases hja : j=a
        · subst j; exact ha
        · exact (hj hja).trans (by linarith)
      have o := (off_close K q r hK i (fun j _ => all j)).trans
        (mul_le_mul_of_nonneg_right (hrows i) A0)
      have dy : |y q i-y r i| ≤ 37/12*A := by
        dsimp only [y]
        rw [show v i-q i+off K q i-(v i-r i+off K r i)=(off K q i-off K r i)-(q i-r i) by ring]
        exact (abs_sub _ _).trans (by linarith [hj hi])
      have d := mul_le_mul_of_nonneg_left (sigmoid_close (cold hq i hi) (cold hr i hi)) (hm i).le
      rw [← mul_assoc] at d
      have d' := mul_le_mul ((hcold i hi).trans (hD' i)) dy (abs_nonneg _) (by norm_num)
      simp only [F,ite_eq_right hi,ci hi]
      rw [← mul_sub,abs_mul,abs_of_pos (hm i)]
      linarith
  let f (q : Set.Icc L U) : Set.Icc L U := ⟨F q.val,hmap q.property⟩
  have fc : Continuous f := Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x =>
    continuousAt_pi.mpr fun i => (hcont x.val x.property i).comp continuous_subtype_val.continuousAt) _
  obtain ⟨⟨q,hq⟩,fix⟩ := contraction_fixed isCompact_Icc (Set.nonempty_Icc.mpr hlu') f fc c
    (fun i => by by_cases hi : i=a <;> simp [c,hi])
    (fun u v _ h i => contract u.property v.property h i)
  have hf : F q=q := congrArg Subtype.val fix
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

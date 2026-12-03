import LongTails.Proofs.SeparableLogisticClockConstruction
import LongTails.Proofs.SeparableLogisticLiftedInverse

namespace LongTails.Proofs.SeparableLogisticClockBalance

open LongTails.Proofs.SeparableLogisticClockSlice
open LongTails.Proofs.SeparableLogisticClockSensitivity
open LongTails.Proofs.SeparableLogisticClockLow

noncomputable def cost (F : Model) (a : ℝ) := (2:ℝ)^55*F.s*(1+F.h*tail a)

end LongTails.Proofs.SeparableLogisticClockBalance

namespace LongTails.Proofs.SeparableLogisticClockGain

open LongTails.Proofs.SeparableLogisticClockSlice
open LongTails.Proofs.SeparableLogisticClockRun
open LongTails.Proofs.SeparableLogisticClockSensitivity
open LongTails.Proofs.SeparableLogisticClockBalance

noncomputable def fee (F : Model) (a : ℝ) := (2:ℝ)^140*F.s*(1+F.h*tail a)

lemma exp_cap {d A : ℝ} (_hd : 0 < d) (h : d ≤ A) : d*Real.exp (-A) ≤ 1 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith only [h,Real.add_one_le_exp A]

lemma decay_charge {d A B : ℝ} (h : B+d ≤ A) :
    d*Real.exp (-A) ≤ Real.exp (-B)-Real.exp (-A) := by
  have hh := (Real.add_one_le_exp d).trans (Real.exp_le_exp.mpr (show d ≤ A-B by linarith))
  have hx := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-A)).le
  rw [← Real.exp_add,show A-B+-A= -B by ring] at hx
  linarith only [hx]

lemma sum_exp (A : ℕ → ℝ) (T : ℕ) {d : ℝ} (hd : 0 < d)
    (hdec : ∀ i < T,A (i+1)+d ≤ A i) (hl : 0 ≤ A T) (hend : d*Real.exp (-(A T)) ≤ 1) :
    (∑ i ∈ Finset.range T,d*Real.exp (-(A (i+1)))) ≤ 2 := by
  have hs := Finset.sum_le_sum (s := Finset.range T) fun i hi => decay_charge (hdec i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub (fun i => Real.exp (-(A i))) T] at hs
  have hsum : (∑ i ∈ Finset.range T,d*Real.exp (-(A (i+1))))=
    (∑ i ∈ Finset.range T,d*Real.exp (-(A i)))+d*Real.exp (-(A T))-d*Real.exp (-(A 0)) := by
    have hh := Finset.sum_range_succ' (fun i => d*Real.exp (-(A i))) T
    rw [Finset.sum_range_succ] at hh; linarith only [hh]
  have h₁ : Real.exp (-(A T)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [hsum]; linarith only [hs,hend,h₁,mul_nonneg hd.le (Real.exp_pos (-(A 0))).le,Real.exp_pos (-(A 0))]

lemma tail_bound {a A : ℝ} (ha : A-1 ≤ a) (hn : 0 ≤ A) : tail a ≤ 2^30*Real.exp (-A) := by
  have h₁ := Real.exp_le_exp.mpr (show 16-2*a ≤ 18+ -A by linarith)
  have h₂ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 18
  have he : Real.exp 18=(Real.exp 1)^18 := by convert Real.exp_nat_mul (1:ℝ) 18 using 1; norm_num
  have h₃ : Real.exp 18 ≤ 2^30 := by rw [he]; norm_num at h₂ ⊢; linarith
  dsimp only [tail]; rw [Real.exp_add] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)

lemma fees (F : Model) (x : ℕ → State F) (T : ℕ) {g : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1) (hs : F.s=g^2) (hend : F.h*g/128 ≤ (x T).A)
    (hT : (T:ℝ)*(F.h*F.s/256) ≤ F.h) (hmove : ∀ t < T,Move F (x t) (x (t+1))) :
    (∑ t ∈ Finset.range T,fee F ((x (t+1)).A-1)) ≤ 2^182 := by
  have hp : 0 < F.h := by linarith [F.huge]
  have hd : 0 < F.h*F.s/256 := by positivity [F.sep]
  have he := exp_cap (by positivity : 0 < F.h*g/128) hend
  have hf : F.h*F.s/256*Real.exp (-(x T).A) ≤ 1 := by
    rw [hs]
    nlinarith only [mul_le_mul_of_nonneg_right he hg.le,hg',mul_nonneg (mul_nonneg hp.le (sq_nonneg g)) (Real.exp_pos (-(x T).A)).le]
  have hh := sum_exp (fun t => (x t).A) T hd (fun i hi => (hmove i hi).gap) (x T).axial.1 hf
  let E := fun t : ℕ => Real.exp (-(x (t+1)).A)
  have one (t : ℕ) : fee F ((x (t+1)).A-1) ≤ 2^140*F.s+2^178*(F.h*F.s/256*E t) := by
    have h₁ := tail_bound (a := (x (t+1)).A-1) le_rfl (x (t+1)).axial.1
    dsimp only [fee,E]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp.le F.sep.le)]
  have hu := Finset.sum_le_sum (s := Finset.range T) fun t _ => one t
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range,← Finset.mul_sum] at hu
  have ht : (T:ℝ)*F.s ≤ 256 := by
    apply le_of_mul_le_mul_right (a := F.h) _ hp; nlinarith only [hT]
  change (∑ t ∈ Finset.range T,F.h*F.s/256*E t) ≤ 2 at hh
  nlinarith only [hu,hh,ht]

end LongTails.Proofs.SeparableLogisticClockGain

namespace LongTails.Proofs.SeparableLogisticClockInverse

open LongTails.Proofs.SeparableLogisticClockSlice
open LongTails.Proofs.SeparableLogisticClockSensitivity
open LongTails.Proofs.SeparableLogisticClockBalance
open LongTails.Proofs.SeparableLogisticClockGain

variable (F : Model)

lemma small {g a : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^200) (hs : F.s=g^2)
    (ha : F.h*g/256 ≤ a) : cost F a ≤ 1/2 := by
  have hp : 0 < F.h := by linarith [F.huge]
  have pA := (show 0 < F.h*g/256 by positivity).trans_le ha
  have he := exp_cap (by positivity : 0 < F.h*g/256) ha
  have ht := tail_bound (a := a) (A := a) (by linarith) pA.le
  dsimp only [cost]; rw [hs]
  have htrans := mul_le_mul_of_nonneg_left ht (mul_nonneg hp.le (sq_nonneg g))
  have hsmall := mul_le_mul_of_nonneg_right hg' hg.le
  nlinarith only [htrans,mul_le_mul_of_nonneg_right he hg.le,hg',hsmall,hg.le]

end LongTails.Proofs.SeparableLogisticClockInverse

namespace LongTails.Proofs.SeparableLogisticClockJacobian

open LongTails.Proofs.SeparableLogisticClockLow
open LongTails.Proofs.SeparableLogisticClockSlice
open LongTails.Proofs.SeparableLogisticClockSensitivity
open LongTails.Proofs.SeparableLogisticClockGain
open LongTails.Proofs.SeparableLogisticSecants

lemma coefficients {X Y s : ℝ} (hx : 8 ≤ X) (hy : 0 ≤ Y) (hs : 0 ≤ s) :
    let d := X+Y-1
    let r := (X-Y)/d
    let E := 1+4*s*((X+Y-4*X*Y)/d)
    4 ≤ d ∧ |r| ≤ 3/2 ∧ 1-32*s*Y ≤ E := by
  let d := X+Y-1
  have hd : 4 ≤ d := by dsimp only [d]; linarith
  have hp : 0 < d := by linarith
  have hab : |X-Y| ≤ X+Y := abs_le.mpr ⟨by linarith,by linarith⟩
  have hX : X ≤ 2*d := by dsimp only [d]; linarith
  change _ ∧ |(X-Y)/d| ≤ _ ∧ _ ≤ 1+4*s*((X+Y-4*X*Y)/d)
  refine ⟨hd,?_,?_⟩
  · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]; dsimp only [d]; linarith
  · have he : -8*Y ≤ (X+Y-4*X*Y)/d := by
      rw [le_div_iff₀ hp]; nlinarith only [mul_le_mul_of_nonneg_right hX hy,hx,hy]
    nlinarith only [mul_le_mul_of_nonneg_left he hs]

lemma linear {X Y s u v W y M : ℝ} (hx : 8 ≤ X) (hy : 0 ≤ Y) (hs : 0 ≤ s)
    (hsmall : 32*s*Y ≤ 1/2) (hM : 0 ≤ M) (hW : |W| ≤ M) (hy' : |y| ≤ 2*M)
    (hm : W=(1-4*s*(X+Y))*u-4*s*(X-Y)*v)
    (hc : y=(Y-X)*u+(1-X-Y)*v) :
    |u| ≤ (1+128*s*(1+Y))*M ∧ |v| ≤ 2*((1+128*s*(1+Y))*M) := by
  let d := X+Y-1
  let r := (X-Y)/d
  let E := 1+4*s*((X+Y-4*X*Y)/d)
  have h := coefficients hx hy hs
  change 4 ≤ d ∧ |r| ≤ 3/2 ∧ 1-32*s*Y ≤ E at h
  have hd : 0 < d := by linarith [h.1]
  have hEp : 0 < E := by linarith [h.2.2]
  have hpow : E*u=W-4*s*r*y := by
    rw [hm,hc]; dsimp only [E,r]; field_simp [hd.ne']; dsimp only [d]; ring
  have hrec : v= -y/d-r*u := by rw [hc]; dsimp only [r]; field_simp [hd.ne']; dsimp only [d]; ring
  have h₁ := abs_sub W (4*s*r*y)
  rw [← hpow,abs_mul,abs_of_pos hEp,abs_mul (4*s*r),abs_mul (4*s),abs_of_nonneg (show 0 ≤ 4*s by positivity)] at h₁
  have hbase : (1-32*s*Y)*|u| ≤ (1+12*s)*M := by
    have hr := mul_le_mul h.2.1 hy' (abs_nonneg y) (by norm_num)
    nlinarith only [h₁,hW,mul_le_mul_of_nonneg_right h.2.2 (abs_nonneg u),mul_le_mul_of_nonneg_left hr hs]
  have hgain : 1+12*s ≤ (1-32*s*Y)*(1+128*s*(1+Y)) := by
    have ha := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hs (show 0 ≤ 1+Y by linarith))
    nlinarith only [ha,hs,mul_nonneg hs hy]
  have hmean : |u| ≤ (1+128*s*(1+Y))*M := by
    apply le_of_mul_le_mul_left (a := 1-32*s*Y) _ (by linarith)
    nlinarith only [hbase,mul_le_mul_of_nonneg_right hgain hM]
  refine ⟨hmean,?_⟩
  have h₂ := abs_sub (-y/d) (r*u)
  rw [← hrec,abs_div,abs_neg,abs_of_pos hd,abs_mul] at h₂
  have hj : |y|/d ≤ M/2 := by rw [div_le_iff₀ hd]; nlinarith only [hy',mul_le_mul_of_nonneg_right h.1 hM]
  have h₃ := mul_le_mul h.2.1 hmean (abs_nonneg u) (by norm_num)
  nlinarith only [h₂,hj,h₃,mul_nonneg hM (mul_nonneg hs (show 0 ≤ 1+Y by linarith))]

lemma nominal (F : Model) {A z : ℝ} (hz : z ∈ Set.Icc (-16:ℝ) 8) :
    8 ≤ F.h*F.P*SeparableLogisticSecants.slope z ∧ 0 ≤ F.h*F.N*SeparableLogisticSecants.slope (-2*A-z) ∧
    F.h*F.N*SeparableLogisticSecants.slope (-2*A-z) ≤ F.h*tail A := by
  have hp : 0 ≤ F.h := by linarith [F.huge]
  have hP : 0 ≤ F.P := by linarith [F.positive.1]
  have hs : 1/2^40 ≤ SeparableLogisticSecants.slope z := by
    have lower := Real.sigmoid_strictMono.monotone hz.1
    have upper := Real.sigmoid_strictMono.monotone hz.2
    have e : Real.exp 16 ≤ 3^16 := by
      have e := Real.exp_nat_mul (1:ℝ) 16
      have a := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 16
      norm_num at a e ⊢; linarith only [a,e]
    have hmin : 1/2^26 ≤ Real.sigmoid (-16) := by
      rw [Real.sigmoid_def,neg_neg,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at e ⊢; linarith only [e]
    have hmax : 1/2^14 ≤ 1-Real.sigmoid 8 := by
      rw [← Real.sigmoid_neg,Real.sigmoid_def,neg_neg,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have e := Real.exp_nat_mul (1:ℝ) 8
      have a := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 8
      norm_num at e a ⊢; linarith only [e,a]
    have h := mul_le_mul (hmin.trans lower) (hmax.trans (sub_le_sub_left upper 1)) (by norm_num) (Real.sigmoid_nonneg _)
    change _ ≤ Real.sigmoid z*(1-Real.sigmoid z); norm_num at h ⊢; exact h
  have hu : SeparableLogisticSecants.slope (-2*A-z) ≤ tail A := by
    have hh := SeparableLogisticFiring.sigmoid_neg_le_exp (2*A+z)
    rw [show -(2*A+z)= -2*A-z by ring] at hh
    have h := Real.exp_le_exp.mpr (show -2*A-z ≤ 16-2*A by linarith only [hz.1])
    apply le_trans _ (hh.trans h)
    apply mul_le_of_le_one_right (Real.sigmoid_nonneg _); linarith [Real.sigmoid_nonneg (-2*A-z)]
  have hd := mul_le_mul F.huge F.positive.1 (by norm_num) hp
  have hh := mul_le_mul hd hs (by norm_num) (mul_nonneg hp hP)
  refine ⟨by norm_num at hh ⊢; linarith only [hh],mul_nonneg (mul_nonneg hp F.negative.1) (positive _).le,?_⟩
  have hn : F.N ≤ 1 := by linarith [F.negative.2]
  have hm := mul_le_mul hn hu (positive _).le zero_le_one
  nlinarith only [mul_le_mul_of_nonneg_left hm hp]

end LongTails.Proofs.SeparableLogisticClockJacobian

namespace LongTails.Proofs.SeparableLogisticTimerBurnGain

open LongTails.Proofs.SeparableLogisticClockLow
open LongTails.Proofs.SeparableLogisticClockRun
open LongTails.Proofs.SeparableLogisticClockSlice
open LongTails.Proofs.SeparableLogisticClockSensitivity
open LongTails.Proofs.SeparableLogisticClockGain

noncomputable def size (a b c : ℝ) := max |a| (max (|b|/2) (|c|/2))

lemma size_bounds (a b c : ℝ) : |a| ≤ size a b c ∧ |b| ≤ 2*size a b c ∧ |c| ≤ 2*size a b c := by
  have h := le_max_right |a| (max (|b|/2) (|c|/2))
  exact ⟨le_max_left ..,by dsimp only [size]; linarith only [h,le_max_left (|b|/2) (|c|/2)],
    by dsimp only [size]; linarith only [h,le_max_right (|b|/2) (|c|/2)]⟩

lemma single (F : Model) {g A z a b c a' b' c' e : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^200)
    (hs : F.s=g^2) (hA : F.h*g/256 ≤ A) (hz : z ∈ Set.Icc (-16:ℝ) 8) (he : 0 ≤ e)
    (h₁ : let X := F.h*F.P*SeparableLogisticSecants.slope z
          let Y := F.h*F.N*SeparableLogisticSecants.slope (-2*A-z)
          |(1-4*F.s*(X+Y))*a'-4*F.s*(X-Y)*c'-a| ≤ e)
    (h₂ : let X := F.h*F.P*SeparableLogisticSecants.slope z
          let Y := F.h*F.N*SeparableLogisticSecants.slope (-2*A-z)
          |(Y-X)*a'+(1-X-Y)*c'-b| ≤ 2*e)
    (h₃ : |b'-c| ≤ 2*e) :
    size a' b' c' ≤ (1+fee F (A-1))*(size a b c+e) := by
  let X := F.h*F.P*SeparableLogisticSecants.slope z
  let Y := F.h*F.N*SeparableLogisticSecants.slope (-2*A-z)
  let M := size a b c+e
  let W := (1-4*F.s*(X+Y))*a'-4*F.s*(X-Y)*c'
  let y := (Y-X)*a'+(1-X-Y)*c'
  change |W-a| ≤ e at h₁
  change |y-b| ≤ 2*e at h₂
  have hb := size_bounds a b c
  have hM : 0 ≤ M := add_nonneg ((abs_nonneg _).trans hb.1) he
  have ext (u v : ℝ) : |u| ≤ |u-v|+|v| := by simpa only [sub_add_cancel] using abs_add_le (u-v) v
  have hw : |W| ≤ M := by dsimp only [M]; linarith only [ext W a,h₁,hb.1]
  have hy : |y| ≤ 2*M := by dsimp only [M]; linarith only [ext y b,h₂,hb.2.1]
  have hhi : |b'| ≤ 2*M := by dsimp only [M]; linarith only [ext b' c,h₃,hb.2.2]
  obtain ⟨hx,hY,hTail⟩ := SeparableLogisticClockJacobian.nominal F (A := A) hz
  change 8 ≤ X at hx
  change 0 ≤ Y at hY
  change Y ≤ F.h*tail A at hTail
  have hc := SeparableLogisticClockInverse.small F hg hg' hs hA
  dsimp only [SeparableLogisticClockBalance.cost] at hc
  have hp : 0 ≤ F.h := by linarith [F.huge]
  have ht := mul_nonneg hp (Real.exp_pos (16-2*A)).le
  change 0 ≤ F.h*tail A at ht
  have hsY := mul_le_mul_of_nonneg_left hTail F.sep.le
  have hsmall : 32*F.s*Y ≤ 1/2 := by nlinarith only [hc,hsY,F.sep.le,mul_nonneg F.sep.le ht]
  obtain ⟨hax,hlo⟩ := SeparableLogisticClockJacobian.linear hx hY F.sep.le hsmall hM hw hy rfl rfl
  have htail : tail A ≤ tail (A-1) := Real.exp_le_exp.mpr (by linarith)
  have hmon := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail hp) F.sep.le
  have hf : 128*F.s*(1+Y) ≤ fee F (A-1) := by
    dsimp only [fee]; nlinarith only [hsY,hmon,F.sep.le,mul_nonneg F.sep.le ht]
  have hsmall' := mul_le_mul_of_nonneg_right hf hM
  have hpos := mul_nonneg F.sep.le (show 0 ≤ 1+Y by linarith)
  dsimp only [size]
  change max |a'| (max (|b'|/2) (|c'|/2)) ≤ (1+fee F (A-1))*M
  exact max_le (by nlinarith only [hax,hsmall']) (max_le (by nlinarith only [hhi,hsmall',mul_nonneg hpos hM])
    (by nlinarith only [hlo,hsmall']))

lemma propagate (m f : ℕ → ℝ) (T : ℕ) {e C : ℝ} (he : 0 ≤ e) (hf : ∀ i,0 ≤ f i)
    (h₀ : 0 ≤ m 0) (hc : (∑ i ∈ Finset.range T,f i) ≤ C)
    (hm : ∀ i < T,m (i+1) ≤ (1+f i)*(m i+e)) :
    ∀ t ≤ T,m t ≤ Real.exp C*(m 0+T*e) := by
  have aux : ∀ t ≤ T,m t ≤ Real.exp (∑ i ∈ Finset.range t,f i)*(m 0+t*e) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have hh := ih (by omega)
      let S := ∑ i ∈ Finset.range t,f i
      have hS : 1 ≤ Real.exp S := Real.one_le_exp (Finset.sum_nonneg (fun j _ => hf j))
      have h₁ : m t+e ≤ Real.exp S*(m 0+(t+1:ℕ)*e) := by
        push_cast
        nlinarith only [hh,mul_le_mul_of_nonneg_right hS he]
      have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+f t by linarith [hf t])
      have h₃ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (f t))
        (mul_nonneg (Real.exp_pos S).le (add_nonneg h₀ (mul_nonneg (Nat.cast_nonneg (t+1)) he)))
      rw [Finset.sum_range_succ,Real.exp_add]
      change m (t+1) ≤ Real.exp S*Real.exp (f t)*(m 0+(t+1:ℕ)*e)
      nlinarith only [hm t (by omega),h₂,h₃]
  intro t ht
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (fun i _ _ => hf i)
  exact (aux t ht).trans (mul_le_mul (Real.exp_le_exp.mpr (h.trans hc))
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) he) _) (add_nonneg h₀ (mul_nonneg (Nat.cast_nonneg _) he)) (Real.exp_pos _).le)

end LongTails.Proofs.SeparableLogisticTimerBurnGain

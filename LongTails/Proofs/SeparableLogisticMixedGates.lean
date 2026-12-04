import LongTails.Proofs.SeparableLogisticMixedCycle

namespace LongTails.Proofs.SeparableLogisticMixedGates

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle

structure Box (f : Frame) (δ : ℝ) : Prop where
  pos : 0 < δ
  tiny : δ ≤ 1/10^6
  angle : f.a = 1-δ
  first : f.b ∈ Set.Icc (99/100:ℝ) 1
  multiple : f.k ∈ Set.Icc (6:ℝ) 8
  gap : f.b-f.d ∈ Set.Icc (0:ℝ) (1/100)
  diag : f.z ∈ Set.Icc (99/100:ℝ) 1
  schur : f.s ∈ Set.Icc (0:ℝ) (128*δ)

structure Near (p : State) (δ τ : ℝ) : Prop where
  horizontal : |p.x| ≤ τ
  vertical : |p.y| ≤ δ/4096
  remaining : p.h ∈ Set.Icc (43/100:ℝ) (55/100)

lemma Box.m_range {δ : ℝ} {f : Frame} (C : Box f δ) : f.m ∈ Set.Icc δ (2*δ) := by
  dsimp only [Frame.m]
  rw [C.angle]
  constructor <;> nlinarith only [sq_nonneg δ,
    mul_nonneg C.pos.le (by linarith only [C.tiny] : 0≤1-δ)]

lemma Box.reset_bounds {δ τ : ℝ} {f : Frame} (C : Box f δ) {p : State} (Q : Near p δ τ)
    {l : Tape} (hτ : τ ≤ δ/100) (hl : l.small τ) :
    let t := f.pulse p l.pivot₃
    let u := p.x-1+f.a+f.b*t-l.pivot₁
    let r := f.reset p l.pivot₃ l.pivot₁
    t ∈ Set.Icc (2/5:ℝ) (3/5) ∧ u ∈ Set.Icc (3/8:ℝ) (5/8) ∧
    r.y ∈ Set.Icc δ (10*δ) ∧ 2/5 ≤ r.h ∧
    p.x-1 ≤ -9/10 ∧ 9/10 ≤ f.score₂ p+f.a ∧ 1 ≤ f.score₃ p+f.b ∧
    3/8 ≤ p.x-1+f.a+f.b*t ∧ f.score₂ p+f.a-1-f.d*t ≤ -1/3 := by
  intro t u r
  have hxp := abs_le.mp Q.horizontal
  have hyp := abs_le.mp Q.vertical
  have h₁ := abs_le.mp hl.2.1
  have h₃ := abs_le.mp hl.1
  have ab : |f.b| ≤ 1 := abs_le.mpr ⟨by linarith only [C.first.1], C.first.2⟩
  have ak : |f.k| ≤ 8 := abs_le.mpr ⟨by linarith only [C.multiple.1], C.multiple.2⟩
  have aa : |f.a| ≤ 1 := abs_le.mpr ⟨by linarith only [C.angle,C.tiny],by linarith only [C.angle,C.pos]⟩
  have est (A B a b : ℝ) (hA : |a| ≤ A) (hB : |b| ≤ B) : |a*b| ≤ A*B := by
    rw [abs_mul];exact mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)
  have X := abs_le.mp (est _ _ _ _ ab Q.horizontal)
  have Y := abs_le.mp (est _ _ _ _ ak Q.vertical)
  have Ax := abs_le.mp (est _ _ _ _ aa Q.horizontal)
  have xl : 0 < f.z := by linarith only [C.diag.1]
  have lt : 2/5 ≤ t := by
    apply (le_div_iff₀ xl).mpr
    dsimp only [Frame.score₃]
    linarith only [C.tiny,hτ,X.2,Y.2,C.gap.1,C.diag.2,Q.remaining.1,h₃.2]
  have ut : t ≤ 3/5 := by
    apply (div_le_iff₀ xl).mpr
    dsimp only [Frame.score₃]
    linarith only [C.tiny,hτ,X.1,Y.1,C.gap.2,C.diag.1,Q.remaining.2,h₃.1]
  have tp : 0 ≤ t := by linarith only [lt]
  have bl := mul_le_mul C.first.1 lt (by norm_num) (by linarith only [C.first.1])
  have bu := mul_le_mul C.first.2 ut tp (by norm_num)
  have kl := mul_le_mul C.multiple.1 lt (by norm_num) (by linarith only [C.multiple.1])
  have ku := mul_le_mul C.multiple.2 ut tp (by norm_num)
  have dl : 98/100 ≤ f.d := by linarith only [C.first.1,C.gap.2]
  have Dt := mul_le_mul dl lt (by norm_num) (by linarith only [dl])
  have sm := mul_le_mul_of_nonneg_right ut C.schur.1
  have subm := mul_le_mul_of_nonneg_left C.schur.2 (by norm_num : 0 ≤ (3/5:ℝ))
  have hmp : 0 ≤ f.m := C.pos.le.trans C.m_range.1
  have bot := mul_le_mul_of_nonneg_left kl hmp
  have top := mul_le_mul_of_nonneg_left ku hmp
  refine ⟨⟨lt,ut⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [u]; linarith only [bl,C.angle,C.tiny,hτ,hxp.1,h₁.2]
  · dsimp only [u]; linarith only [bu,C.angle,C.tiny,hτ,hxp.2,h₁.1,C.pos]
  · change δ ≤ p.y-f.m+f.k*f.m*t
    nlinarith only [bot,C.m_range.1,hyp.1,C.pos]
  · change p.y-f.m+f.k*f.m*t ≤ 10*δ
    nlinarith only [top,C.m_range.2,hyp.2,C.pos]
  · change 2/5 ≤ p.h-f.s*t
    nlinarith only [sm,subm,Q.remaining.1,C.tiny]
  · linarith only [C.tiny,hτ,hxp.2]
  · dsimp only [Frame.score₂];linarith only [C.angle,C.tiny,hτ,hyp.1,Ax.2]
  · dsimp only [Frame.score₃];linarith only [C.first.1,C.tiny,hτ,Q.remaining.1,X.2,Y.2]
  · linarith only [C.angle,C.tiny,bl,hτ,hxp.1]
  · dsimp only [Frame.score₂];linarith only [hyp.2,Ax.1,C.angle,C.tiny,hτ,Dt,C.pos]

lemma Box.pair_bounds {δ τ : ℝ} {f : Frame} (C : Box f δ) {p : State} (Q : Near p δ τ)
    {l : Tape} (hl : l.small τ) (hτ : τ ≤ δ/100) (j : ℕ)
    (scale : 100*τ ≤ (f.a^2)^j*δ) :
    let q := after f p l j
    let A := (f.a^2)^j*δ
    let v := f.score₂ q-l.pair₂ j
    let u := q.x+f.a*v-l.pair₁ j
    v ∈ Set.Icc (A/2) (12*δ) ∧ u ∈ Set.Icc (A/3) (13*δ) ∧
      A/3 ≤ q.x+f.a*v ∧ A/3 ≤ f.score₂ (after f p l (j+1)) ∧
      1/3 ≤ f.score₃ q ∧ 1/3 ≤ f.score₃ (f.advance q 0 (-v) 0) := by
  intro q A v u
  have reset := C.reset_bounds Q hτ hl
  have aa : |f.a| ≤ 1 := abs_le.mpr ⟨by linarith only [C.angle,C.tiny],by linarith only [C.angle,C.pos]⟩
  have a₉ : 9/10 ≤ f.a := by linarith only [C.angle,C.tiny]
  have ap : 0 ≤ f.a := by linarith only [a₉]
  have am : f.a ≤ 1 := (abs_le.mp aa).2
  have apow : (f.a^2)^j ≤ 1 := pow_le_one₀ (sq_nonneg _) (by nlinarith only [mul_le_mul am am ap zero_le_one])
  have Apos : 0 ≤ A := mul_nonneg (pow_nonneg (sq_nonneg _) _) C.pos.le
  have Ale : A ≤ δ := (mul_le_mul_of_nonneg_right apow C.pos.le).trans_eq (one_mul _)
  have err := abs_le.mp (decay f p l hl aa j)
  have mn := mul_le_mul_of_nonneg_left reset.2.2.1.1 (pow_nonneg (sq_nonneg f.a) j)
  have mx := mul_le_mul (pow_le_one₀ (sq_nonneg _) (show f.a^2 ≤ 1 by nlinarith only [mul_le_mul am am ap zero_le_one]) (n:=j))
    reset.2.2.1.2 (C.pos.le.trans reset.2.2.1.1) zero_le_one
  have small := (abs_nonneg _).trans hl.1
  have pl : 0 ≤ τ*(f.a^2)^j := mul_nonneg small (pow_nonneg (sq_nonneg _) _)
  change A ≤ _ at mn
  change _ ≤ 1*(10*δ) at mx
  change _ ≤ (f.a^2)^j*(p.y-f.m+f.k*f.m*f.pulse p l.pivot₃) at mn
  change (f.a^2)^j*(p.y-f.m+f.k*f.m*f.pulse p l.pivot₃) ≤ _ at mx
  change -(2*τ*(1-(f.a^2)^j)) ≤ q.y-(f.a^2)^j*(p.y-f.m+f.k*f.m*f.pulse p l.pivot₃) ∧
    q.y-(f.a^2)^j*(p.y-f.m+f.k*f.m*f.pulse p l.pivot₃) ≤ 2*τ*(1-(f.a^2)^j) at err
  have ylo : A-2*τ ≤ q.y := by nlinarith only [err.1,pl,mn]
  have yhi : q.y ≤ 10*δ+2*τ := by nlinarith only [err.2,pl,mx]
  have xlr := abs_le.mp (x_bound f p l hl j)
  have ax : |f.a*q.x| ≤ τ := by
    rw [abs_mul];exact (mul_le_mul aa (x_bound f p l hl j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have axlr := abs_le.mp ax
  have vj := abs_le.mp (hl.2.2.1 j)
  have uj := abs_le.mp (hl.2.2.2 j)
  change 100*τ ≤ A at scale
  have vl : A/2 ≤ v := by dsimp only [v,Frame.score₂];linarith only [ylo,axlr.2,vj.2,scale,Apos]
  have vu : v ≤ 12*δ := by dsimp only [v,Frame.score₂];linarith only [yhi,axlr.1,vj.1,hτ,C.pos]
  have vpos : 0 ≤ v := by linarith only [vl,Apos]
  have vlow := mul_le_mul a₉ vl (by linarith only [Apos]) ap
  have vmax := mul_le_mul am vu vpos zero_le_one
  have afterv : A/3 ≤ q.x+f.a*v := by linarith only [xlr.1,vlow,scale,Apos]
  have step : f.score₂ (after f p l (j+1))=f.a*(q.x+f.a*v-l.pair₁ j)+l.pair₂ j := by
    dsimp only [after,Frame.score₂,Frame.follow,Frame.pair,q,v,Frame.m];ring
  have strong : 2*A/5 ≤ u := by dsimp only [u];linarith only [xlr.1,uj.2,vlow,scale,Apos]
  have us := mul_le_mul a₉ strong (by linarith only [Apos]) ap
  have bx : |f.b*q.x| ≤ τ := by
    rw [abs_mul,abs_of_nonneg (by linarith only [C.first.1] : 0 ≤ f.b)]
    exact (mul_le_mul C.first.2 (x_bound f p l hl j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ky := mul_le_mul_of_nonneg_left yhi (by linarith only [C.multiple.1] : 0 ≤ f.k)
  have ku := mul_le_mul_of_nonneg_right C.multiple.2 (by positivity [C.pos] : 0 ≤ 10*δ+2*τ)
  have hh : 2/5 ≤ q.h := by rw [show q.h=p.h-f.s*f.pulse p l.pivot₃ from height ..];exact reset.2.2.2.1
  have cold : 3/8 ≤ f.score₃ q := by
    dsimp only [Frame.score₃];linarith only [hh,(abs_le.mp bx).2,ky,ku,C.tiny,hτ]
  have dmax : f.d ≤ 1 := by linarith only [C.gap.1,C.first.2]
  refine ⟨⟨vl,vu⟩,⟨by linarith only [strong,Apos],?_⟩,afterv,?_,by linarith only [cold],?_⟩
  · dsimp only [u];linarith only [xlr.2,uj.1,vmax,hτ,C.pos]
  · rw [step];change A/3 ≤ f.a*u+l.pair₂ j
    linarith only [us,vj.1,scale,Apos]
  · rw [(f.observed q 0 (-v) 0).2.2]
    nlinarith only [cold,mul_le_mul_of_nonneg_right dmax vpos,vu,C.tiny]

end LongTails.Proofs.SeparableLogisticMixedGates

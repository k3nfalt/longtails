import LongTails.Proofs.SeparableLogisticGuardedRun
import LongTails.Proofs.SeparableLogisticPivotActions

namespace LongTails.Proofs.SeparableLogisticGuardedPairs

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticMixedGates
open SeparableLogisticMixedStages (Timing)
open SeparableLogisticMixedPivots (Gate lower mass)
open SeparableLogisticShiftedScale (frame)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticShiftedOutput (Trace)
open SeparableLogisticShiftedCalibration (gateLog)
open SeparableLogisticShiftedStages (invariants)
open SeparableLogisticGuardedRun (Local guard)
open SeparableLogisticPivotActions (read)
open SeparableLogisticMixedWalk (scores)
open SeparableLogisticNominalScores (amount)

lemma pair {δ r v τ : ℝ} {K P : ℕ} (S : Scale δ r v) (T : Timing δ τ P K)
    (w : Trace K P) (box : w.inside τ) (N : ℤ) (k : Fin K) (j : Fin P) :
    let f := frame δ r w.β w.κ
    let p := w.state δ r v k
    let l := w.inputs k
    let m := lower δ P
    ∃ pre,Local w δ r v m (m/4) (read N (.pair k j true)) (after f p l (j+1:ℕ)) pre ∧
      Local w δ r v m (m/4) (read N (.pair k j false)) pre (after f p l j) := by
  intro f p l m
  have C := (S.bounds box.1 box.2.1).1
  have Q := (invariants S T box.1 box.2.1 box.2.2.1 w.inputs box.2.2.2 k k.isLt.le).2
  have hl : l.small τ := box.2.2.2 k
  let q := after f p l j
  let r0 := after f p l (j+1:ℕ)
  let v0 := f.score₂ q-l.pair₂ j
  let u := q.x+f.a*v0-l.pair₁ j
  let pre := f.advance r0 u 0 0
  let A := (f.a^2)^(j:ℕ)*δ
  have ⟨rx,sy,back⟩ := f.pair_replay q (l.pair₂ j) (l.pair₁ j)
  have e : f.advance pre 0 v0 0=q := back
  have inv : pre=f.advance q 0 (-v0) 0 := by rw [←e];ext <;> dsimp only [Frame.advance] <;> ring
  have α : (1-δ)^2≤1 := by nlinarith only [mul_nonneg C.pos.le (by linarith only [C.tiny] : 0≤2-δ)]
  have lim := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (sq_nonneg (1-δ)) α j.isLt.le) C.pos.le
  have scale : 100*τ≤A := by dsimp only [A];rw [C.angle];exact T.floor.trans lim
  have cut : m≤A/3 := by dsimp only [m,lower,A];rw [C.angle];linarith only [lim]
  have mp : 0≤m := by dsimp only [m,lower];positivity [C.pos]
  have hlp := C.pair_bounds Q hl (by linarith only [T.small,C.pos]) j scale
  have small : m≤δ/3 := by
    dsimp only [m,lower];linarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ (sq_nonneg _) α (n:=P)) C.pos.le]
  have xpre : pre.x=q.x+f.a*v0 := by rw [inv,(f.observed ..).1];ring
  have cpre : 1/3 ≤ f.score₃ pre := inv ▸ hlp.2.2.2.2.2
  have bound₁ : m≤u := (SeparableLogisticMixedPivots.range T C Q hl (.pair j true)).1
  have bound₂ : m≤v0 := (SeparableLogisticMixedPivots.range T C Q hl (.pair j false)).1
  have low : m/4≤f.score₃ r0 := by
    have z : f.score₃ pre=f.score₃ r0-f.b*u := by dsimp only [pre];rw [(f.observed ..).2.2];ring
    linarith only [z,cpre,mul_nonneg (by linarith only [C.first.1] : 0≤f.b) (mp.trans bound₁),small,C.tiny]
  have lf : A/3≤f.score₂ r0 := hlp.2.2.2.1
  have ls : A/3≤q.x+f.a*v0 := hlp.2.2.1
  refine ⟨pre,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · change pre=f.advance r0 u 0 0
    rfl
  · intro i;fin_cases i
    · change r0.x=l.pair₁ j
      exact rx
    · change m/4≤f.score₂ r0
      linarith only [lf,cut,mp]
    · exact low
  · exact ⟨0,bound₁⟩
  · change q=f.advance pre 0 v0 0
    exact e.symm
  · intro i;fin_cases i
    · change m/4≤pre.x
      rw [xpre];linarith only [ls,cut,mp]
    · exact sy
    · change m/4≤f.score₃ pre
      linarith only [cpre,small,C.tiny]
  · exact ⟨1,bound₂⟩

lemma reset {δ r v τ : ℝ} {K P : ℕ} (S : Scale δ r v) (T : Timing δ τ P K)
    (w : Trace K P) (box : w.inside τ) (N : ℤ) (k : Fin K) :
    let f := frame δ r w.β w.κ
    let p := w.state δ r v k
    let l := w.inputs k
    let m := lower δ P
    ∃ v₁ v₂,Local w δ r v m (m/4) (read N (.initial k)) (f.reset p l.pivot₃ l.pivot₁) v₁ ∧
      Local w δ r v m (m/4) (read N (.third k)) v₁ v₂ ∧
      Local w δ r v m (m/4) (read N (.hot k)) v₂ p := by
  intro f p l m
  have C := (S.bounds box.1 box.2.1).1
  have Q := (invariants S T box.1 box.2.1 box.2.2.1 w.inputs box.2.2.2 k k.isLt.le).2
  have hl : l.small τ := box.2.2.2 k
  have title : τ≤δ/100 := by linarith only [T.small,S.pos]
  have lim := mul_le_mul_of_nonneg_right T.tail S.pos.le
  have hd : m/4≤δ/8 := by dsimp only [m,lower];linarith only [lim,S.pos]
  have hm : m≤1/8 := by dsimp only [m,lower];linarith only [lim,S.tiny]
  let d := m/4
  let t := f.pulse p l.pivot₃
  let u := p.x-1+f.a+f.b*t-l.pivot₁
  let r0 := f.reset p l.pivot₃ l.pivot₁
  let v0 := f.advance r0 u 0 0
  let w0 := f.advance v0 0 1 t
  have ⟨initial,third,final⟩ := f.reset_replay (by linarith only [C.diag.1] : f.z≠0) p l.pivot₃ l.pivot₁
  have ⟨_,sizes,y,h,A,B₁,C₁,D₁,E₁⟩ := C.reset_bounds Q title hl
  have eq : f.advance w0 1 0 0=p := final
  have pre : w0=f.advance p (-1) 0 0 := by rw [← eq];ext <;> dsimp only [Frame.advance] <;> ring
  have back : v0=f.advance w0 0 (-1) (-t) := by ext <;> dsimp only [w0,Frame.advance] <;> ring
  have aw : w0.x=p.x-1 := by rw [pre,(f.observed ..).1];ring
  have sw₂ : f.score₂ w0=f.score₂ p+f.a := by rw [pre,(f.observed ..).2.1];ring
  have sw₃ : f.score₃ w0=f.score₃ p+f.b := by rw [pre,(f.observed ..).2.2];ring
  have av : v0.x=p.x-1+f.a+f.b*t := by rw [back,(f.observed ..).1,aw];ring
  have sv : f.score₂ v0=f.score₂ p+f.a-1-f.d*t := by rw [back,(f.observed ..).2.1,sw₂];ring
  have a : |f.a|≤1 := abs_le.mpr ⟨by linarith only [C.angle,C.tiny],by linarith only [C.angle,C.pos]⟩
  have ra : |r0.x| ≤ τ := hl.2.1
  have ax : |f.a*r0.x| ≤ τ := by rw [abs_mul];exact (mul_le_mul a ra (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have b : |f.b*r0.x| ≤ τ := by
    rw [abs_mul,abs_of_pos (by linarith only [C.first.1] : 0<f.b)]
    exact (mul_le_mul C.first.2 ra (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  change d≤δ/8 at hd
  change r0.y∈Set.Icc δ (10*δ) at y
  change 2/5≤r0.h at h
  change p.x-1≤ -9/10 at A
  change 9/10≤f.score₂ p+f.a at B₁
  change 1≤f.score₃ p+f.b at C₁
  change 3/8≤p.x-1+f.a+f.b*t at D₁
  change f.score₂ p+f.a-1-f.d*t≤ -1/3 at E₁
  have ky : f.k*r0.y≤8*(10*δ) := mul_le_mul C.multiple.2 y.2 (C.pos.le.trans y.1) (by norm_num)
  have e₂ : d≤f.score₂ r0 := by
    change d≤r0.y-f.a*r0.x;linarith only [y.1,hd,title,C.pos,(abs_le.mp ax).2]
  have e₃ : d≤f.score₃ r0 := by
    change d≤r0.h-f.b*r0.x-f.k*r0.y;linarith only [h,ky,C.tiny,hd,(abs_le.mp b).2,title]

  refine ⟨v0,w0,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · rfl
  · intro i;fin_cases i
    · exact initial
    · exact e₂
    · exact e₃
  · exact ⟨0,hm.trans ((by norm_num : (1:ℝ)/8≤3/8).trans sizes.1)⟩
  · rfl
  · intro i;fin_cases i
    · change d≤v0.x;rw [av];linarith only [D₁,hd,C.tiny]
    · change f.score₂ v0≤ -d;rw [sv];linarith only [E₁,hd,C.tiny]
    · exact third
  · exact ⟨1,(hm.trans (by norm_num : (1:ℝ)/8≤1))⟩
  · exact eq.symm
  · intro i;fin_cases i
    · change w0.x≤ -d;rw [aw];linarith only [A,hd,C.tiny]
    · change d≤f.score₂ w0;rw [sw₂];linarith only [B₁,hd,C.tiny]
    · change d≤f.score₃ w0;rw [sw₃];linarith only [C₁,hd,C.tiny]
  · exact ⟨0,(hm.trans (by norm_num : (1:ℝ)/8≤1))⟩

end LongTails.Proofs.SeparableLogisticGuardedPairs

import LongTails.Proofs.SeparableLogisticRelay.RelayReduced
namespace LogisticUniformCollision.RelayLip
open Warm Replay LogisticUniformRelay Set
lemma slow_change {B:ℝ} {f g:Frame} {w v:State} (kf:f.k=4) (kg:g.k=4)
    (d:0≤f.δ) (s:f.s∈Icc (0:ℝ) f.δ):
    let Q:=r B f w;let P:=r B g v
    let D:=|w.E-v.E|+|w.h-v.h|
    let t:=|Q 0 1-P 0 1|;let y:=|Q 1 2-P 1 2|
    let E:=dormant Q P
    |(orbit B f w 3).E-(orbit B g v 3).E|+|(orbit B f w 3).h-(orbit B g v 3).h|≤
      D+f.δ*(t+5*y+5*E)+15*|f.δ-g.δ|+3*|f.s-g.s|:=by
  intro Q P D t y E
  obtain ⟨_,F,H⟩:=three w f B;obtain ⟨_,G,I⟩:=three v g B
  rw [kf] at F;rw [kg] at G
  let m:=fun (A:ℕ→Fin 3→ℝ)=>1+A 0 1-4*A 1 2+e₂ A-4*e₃ A
  let z:=fun (A:ℕ→Fin 3→ℝ)=>A 1 2+e₃ A
  have E0:0≤E:=by dsimp only [E,dormant];positivity
  have prob (j:ℕ) (i:Fin 3):P j i∈Icc (0:ℝ) 1:=Reset.probabilities B g (orbit B g v j) i
  have mp:|m P|≤15:=by
    unfold m e₂ e₃
    apply abs_le.mpr;constructor <;> linarith only [(prob 0 1).1,(prob 0 1).2,(prob 1 2).1,(prob 1 2).2,(prob 1 1).1,(prob 1 1).2,(prob 2 1).1,(prob 2 1).2,(prob 0 2).1,(prob 0 2).2,(prob 2 2).1,(prob 2 2).2]
  have zp:|z P|≤3:=by
    unfold z e₃
    apply abs_le.mpr;constructor <;> linarith only [(prob 1 2).1,(prob 1 2).2,(prob 0 2).1,(prob 0 2).2,(prob 2 2).1,(prob 2 2).2]
  have four:|4*Q 1 2-4*P 1 2|=4*y:=by rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num :(0:ℝ)≤4)]
  have dd:|m Q-m P|≤t+4*y+4*E:=by
    dsimp only [m]
    have a:=diff_sub (le_refl |Q 0 1-P 0 1|) four.le
    have c:=diff_add a (slow_error Q P)
    convert c using 1; congr 1; ring
  have zz:|z Q-z P|≤y+E:=by
    have h:=e_diff Q P
    exact diff_add (le_refl _) (by linarith only [h,abs_nonneg (e₁ Q-e₁ P),abs_nonneg (e₂ Q-e₂ P)])
  have m0:=diff_add (le_refl |w.E-v.E|) (product_change (abs_of_nonneg d).le mp (le_refl |f.δ-g.δ|) dd)
  have z0:=diff_add (le_refl |w.h-v.h|) (product_change ((abs_of_nonneg s.1).le.trans s.2) zp (le_refl |f.s-g.s|) zz)
  rw [F,G,H,I]
  change |w.E+f.δ*m Q-(v.E+g.δ*m P)|+|w.h+f.s*z Q-(v.h+g.s*z P)|≤_
  dsimp only [D];nlinarith only [m0,z0]
end LogisticUniformCollision.RelayLip

import LongTails.Proofs.SeparableLogisticRelay.RelayAngles
import LongTails.Proofs.SeparableLogisticRelay.RelayPivotMode
import LongTails.Proofs.SeparableLogisticRelay.RelayReduced
import LongTails.Proofs.SeparableLogisticRelay.RelayMacroSecant
namespace LogisticUniformCollision.RelayLip
open Replay Warm Set LogisticUniformRelay
lemma captured {B D ρ:ℝ} {f g:Frame} {w v:State} (A:Corridor B f w) (Z:Corridor B g v)
    (h:Close f g ρ) (EE:|w.E-v.E|≤D) (hh:|w.h-v.h|≤D)
    (s0:|w.X f B|≤8) (s1:|v.X g B|≤8) (z0:|(orbit B f w 3).X f B|≤8) (z1:|(orbit B g v 3).X g B|≤8)
    (mode:(r B f w 0 1∈Icc (55/100:ℝ) (86/100) ∧ r B g v 0 1∈Icc (55/100:ℝ) (86/100)) ∨
      (r B f w 0 1∈Icc (14/100:ℝ) (37/100) ∧ r B g v 0 1∈Icc (14/100:ℝ) (37/100))):
    let F:=r B f w;let G:=r B g v
    let u:=|w.X f B-v.X g B|;let z:=|(orbit B f w 3).X f B-(orbit B g v 3).X g B|
    u≤6000*(D+ρ)+600*(z/B) ∧
      |F 0 1-G 0 1|+|F 1 2-G 1 2|≤1300*(D+ρ)+130*(z/B):=by
  intro F G u z
  have b:0<B:=by linarith only [A.large]
  obtain ⟨ag,bg,dg,zg⟩:=same_geometry h
  have dp:0≤D:=(abs_nonneg _).trans EE;have rp:0≤ρ:=(abs_nonneg _).trans ag
  have T:F 0 1∈Icc (1/8:ℝ) (7/8) ∧ G 0 1∈Icc (1/8:ℝ) (7/8):=by
    rcases mode with ⟨a,b⟩|⟨a,b⟩ <;> exact ⟨⟨by linarith only [a.1],by linarith only [a.2]⟩,⟨by linarith only [b.1],by linarith only [b.2]⟩⟩
  have NF:=sensitive_near A s0 T.1;have NG:=sensitive_near Z s1 T.2
  obtain ⟨_,wg,last⟩:=initial_scores b dp rp A Z s1 EE hh ag bg h.k
  let E:=dormant F G
  have gs:E≤(13*D+3*(u/B)+13*ρ+|F 0 1-G 0 1|+|F 1 2-G 1 2|)/1000000:=by
    have H:=ghost_sum b rp (unit_gram A) h.matrix last NF NG
    change E≤(13*D+3*(u/B)+4*ρ+9*ρ+|F 0 1-G 0 1|+|F 1 2-G 1 2|)/1000000 at H
    linarith only [H]
  have e0:0≤E:=by dsimp only [E,dormant];positivity
  obtain ⟨e1,_,e3⟩:=error_box NG
  change |e₁ G|≤_ at e1;change e₃ G∈Icc _ _ at e3
  have small:1/(10^8*B)≤1/1000:=by rw [div_le_div_iff₀ (by positivity : 0<10^8*B) (by norm_num : (0:ℝ)<1000)];nlinarith only [A.large]
  have a0:0<f.a:=by linarith only [A.angle1.1]
  have g0:0<g.a:=by linarith only [Z.angle1.1]
  obtain ⟨f0,f1⟩:=exact_sums f w b a0.ne';obtain ⟨g0',g1⟩:=exact_sums g v b g0.ne'
  have aa0:|f.a|≤1:=by rw [abs_of_pos a0];exact A.angle1.2
  have dd0:|f.d|≤1:=by apply abs_le.mpr;constructor <;> linarith only [A.connection.1,A.connection.2]
  have bb0:|f.b|≤1:=by apply abs_le.mpr;constructor <;> linarith only [A.angle2.1,A.angle2.2]
  have zz0:|f.z|≤1:=by rw [abs_of_nonneg A.radius.1];exact A.radius.2
  have rf:=fast_error (Q:=F) (P:=G) aa0 dd0 ag dg (by linarith only [small,e1]) (by rw [abs_of_nonneg e3.1];linarith only [small,e3.2])
  have Q (t:ℕ) (i:Fin 3):G t i∈Icc (0:ℝ) 1:=Reset.probabilities B g (orbit B g v t) i
  have qabs (t:ℕ) (i:Fin 3):|G t i|≤1:=by rw [abs_of_nonneg (Q t i).1];exact (Q t i).2
  have fgate:|(F 0 1-G 0 1)+f.d*(F 1 2-G 1 2)|≤z/B+u/B+E+4*ρ:=by
    have H:=signed_fast f0 g0' ag dg rf (qabs 1 2)
    rw [diff_div b,diff_div b] at H;linarith only [H]
  obtain ⟨ar,ar'⟩:=angle_ratio h A Z
  have rm:=middle_error (Q:=F) (P:=G) bb0 zz0 bg zg (by rw [abs_of_nonneg (sub_nonneg.mpr (Q 0 0).2)];linarith only [NG.first,small]) (by rw [abs_of_nonneg (Q 0 2).1];linarith only [NG.third,small])
  have sm:|v.X g B/B|≤1/100:=by rw [abs_div,abs_of_pos b,div_le_iff₀ b];nlinarith only [s1,A.large]
  have m:=signed_middle f1 g1 wg bg ar' ar sm dg (qabs 0 1) rm
  rw [diff_div b] at m
  have QF:=pivot_mode A s0 T.1 z0;have QG:=pivot_mode Z s1 T.2 z1
  have mo:=mode_secant (f:=f) (g:=g) (w:=w) (v:=v) b (by
    rcases mode with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨QF.1 a,QG.1 b⟩
    · exact Or.inr ⟨QF.2 a,QG.2 b⟩)
  apply physical_secant (d:=f.d) (m:=(orbit B f w 1).third f-(orbit B g v 1).third g) ⟨by linarith only [A.connection.1],by linarith only [A.connection.2]⟩ (abs_nonneg _) dp rp (abs_nonneg _) (by linarith only [A.large]) e0 _ gs fgate m mo
  exact inverse_inner (a:=w.X f B) (b:=v.X g B) T.1 T.2
end LogisticUniformCollision.RelayLip

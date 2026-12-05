import LongTails.Proofs.SeparableLogisticIsotonic.PeriodScale
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodOuterPulse
namespace LogisticRenewal.Motif.Segments.Choice
noncomputable section
open LogisticRenewal.Period
variable {a:ℕ→ℝ} {T J:ℕ} {A b c Q:ℝ} (X:Choice a T J A b c Q)
lemma fineFlags {L κ:ℝ} (ll:256≤L) (kn:0≤κ) (kl:κ≤L) (ql:2*Q≤L) (i:Fin (X.fine.N+1)):
  let f:=fun j:Fin (X.fine.N+1)=>2*Size.gain L*X.fine.f j
  κ*(f i+(next i).elim 0 f)+(if next i=none then κ*(2*Size.gain L)*(256*X.F^2) else 0)
     ≤Size.d L*(f i)^2:=by
  dsimp only
  let g:Fin (X.fine.N+1)→ℝ:=fun t=>2*X.fine.f t
  let nxt:=(next i).elim 0 g
  let extra:ℝ:=if next i=none then 512*X.F^2 else 0
  have f1:1≤g i:=by dsimp [g];linarith only [X.fine.low i]
  have gp:0≤g i:=by linarith
  have bound:nxt≤L*(g i)^2:=by
    unfold nxt next;split
    · rename_i h
      change 2*X.fine.f ((i:ℕ)+1)≤L*(g i)^2
      have v:=X.fine.next i
      have mult:=mul_le_mul_of_nonneg_right ql gp
      have comp:=mul_nonneg (by linarith only [ll]:0≤L) (mul_nonneg gp (sub_nonneg.mpr f1))
      dsimp [g] at *;nlinarith only [v,mult,comp]
    · exact mul_nonneg (by linarith) (sq_nonneg _)
  have ex:extra≤L*(g i)^2:=by
    unfold extra;split
    · rename_i done
      have e:i.val=X.fine.N:=by
        have hi:=i.isLt;by_contra! e
        have n:i.val+1<X.fine.N+1:=by omega
        simp [next,n] at done
      have f:4*X.F≤g i:=by dsimp [g];rw [e];linarith only [X.fine.major]
      have r:=pow_le_pow_left₀ (by linarith only [X.fp]:0≤4*X.F) f 2
      have p:=mul_le_mul_of_nonneg_right ll (sq_nonneg (g i))
      nlinarith only [r,p]
    · exact mul_nonneg (by linarith) (sq_nonneg _)
  have v:=Size.flags (by linarith only [ll]:2≤L) f1 bound ex kn kl
  cases e:next i with
  | none=>simp [e,nxt,extra,g] at v ⊢;nlinarith only [v]
  | some j=>simp [e,nxt,extra,g] at v ⊢;nlinarith only [v]
end
end LogisticRenewal.Motif.Segments.Choice

import LongTails.Proofs.SeparableLogisticIsotonic.PeriodBaseBounds
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodPopulation
namespace LogisticRenewal.Period.Pack
noncomputable section
open LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m n:ℕ}
variable (Z:Table E F n m)
def warmth (L b:ℝ):ℝ:=128*Size.gain L*L^3*b*Real.sqrt b
lemma normBounds {L b B:ℝ} (ll:2≤L) (b1:1≤b) (nf:n≤L*b) (nm:m≤L*b) (dl:Z.δ=Size.d L)
    (dp:0<Z.δ) (cost:∀j,∑i,|Z.mix j i|≤1) (baseF:∀i,|Z.finBase i|≤8*Size.gain L*L*b)
    (baseO:∀j,|Z.outBase j|≤8*Size.gain L*L*b) (bp:0<B) (doses:∀i,1≤Z.dose i) (ol:Real.log (1+B)≤L):
    ‖initial Z B‖≤‖Z.arrival 0‖+warmth L b ∧ ‖interp Z (score Z B)‖≤warmth L b ∧ ∀i,‖dual Z i‖≤warmth L b:=by
  have zp:0<Size.gain L:=(Size.gains ll).1
  have lo:0≤L:=by linarith
  have bb:0<b:=zero_lt_one.trans_le b1
  have ub:0≤warmth L b:=by unfold warmth;positivity
  let K:=8*Size.gain L*L*b
  have kp:0≤K:=by dsimp [K];positivity
  have num:=Size.warm_polynomial ll b1 nf nm lo le_rfl kp (le_refl K)
  rw [←dl] at num;change n*(L+K)^2+m*(2*(L+K))^2≤(warmth L b)^2*Z.δ^2 at num
  have log(i):|score Z B i|≤L:=by
    have v:=Empirical.bounds bp (doses i);change |Empirical.odds B (Z.dose i)|≤L
    rw [abs_of_nonneg v.1];exact v.2.trans ol
  have fix (f:Fin n⊕Fin m→ℝ) (bound:∀i,|f i|≤L):‖interp Z f‖≤warmth L b:=by
    have axes:=Z.cor_bound dp _ _ (fun i=>(bound (.inl i)).trans (le_add_of_nonneg_right kp))
      (fun j=>(bound (.inr j)).trans (le_add_of_nonneg_right kp)) (add_nonneg lo kp) cost
    change ‖interp Z f‖^2≤(_)/Z.δ^2 at axes
    have tight:=(le_div_iff₀ (sq_pos_of_pos dp)).mp axes
    have eq:(L+K+(L+K))^2=(2*(L+K))^2:=by ring
    rw [eq] at tight
    have comp:‖interp Z f‖^2≤(warmth L b)^2:=(mul_le_mul_iff_left₀ (sq_pos_of_pos dp)).mp (tight.trans num)
    nlinarith only [comp,ub,norm_nonneg (interp Z f)]
  refine ⟨Z.warm_bound dp _ _ _ (fun i=>log (.inl i)) (fun j=>log (.inr j)) baseF baseO (add_nonneg lo kp) cost ub num,fix _ log,?_⟩
  intro i;apply fix;intro j;split <;> norm_num <;> linarith only [ll]
end
end LogisticRenewal.Period.Pack

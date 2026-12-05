import LongTails.Proofs.SeparableLogisticIsotonic.PeriodOuterPulse
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodScaledBank
namespace LogisticRenewal.Motif.Segments.Choice
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal LogisticRenewal.Period.Clock
variable {a:ℕ→ℝ} {T J:ℕ} {A b c Q:ℝ} (X:Choice a T J A b c Q)
def price (C:ℝ) (j:ℕ):ℝ:=C+cheapestRadix C j
lemma rows : 0<X.G.N:=by
  obtain ⟨j⟩:=Fintype.card_pos_iff.mp X.sel
  exact Nat.zero_lt_of_lt j.val.isLt
lemma dualSum {cPub:ℝ} (room:c+2*cheapestRadix (c+5) J+40≤cPub):
    price (X.P+5) J+price (c-X.P+4) J+18≤cPub:=by
  have p:=X.paid
  have co:=cheapestRadix_mono (show X.P+5≤c+5 by linarith only [p.2]) J
  have fi:=cheapestRadix_mono (show c-X.P+4≤c+5 by linarith only [p.1]) J
  unfold price;linarith only [room,co,fi]
lemma banks (b1:1≤b) (ba:b≤A)
    (bd:∀i<T,0≤a i ∧ a i≤A)
    (mass:(∑i∈Finset.range T,a i)≤c*A)
    (range:128*(1+c)*A≤(2:ℝ)^J):
    Nonempty (FiniteBank X.G.p X.G.d 0 X.G.N (price (X.P+5) J)) ∧
      Nonempty (FiniteBank X.fine.f (fun _=>1) 0 (X.fine.N+1) (price (c-X.P+4) J)):=by
  have bp:=zero_lt_one.trans_le b1
  have ap:=bp.trans_le ba
  have cf:=X.smallF;have ff:=X.fp;have paid:=X.paid
  have cp:0≤c:=paid.1.trans paid.2
  have mn:0≤4*X.F:=by linarith only [ff]
  have h:=X.G.pulses bp ba mn bd
  constructor
  · apply economical_bank X.G.p X.G.d (fun j=>(h j).1) (fun j=>(h j).2.1) (by linarith only [paid.1]) (m:=1) (by norm_num) 0 X.G.N J X.rows X.fees
    intro i hi
    have bound:=X.G.pulseBounds bp ba mn bd mass (⟨i,hi⟩:Fin X.G.N)
    simp only [Nat.zero_add,mul_one]
    exact ⟨by linarith only [bound.1,b1],by nlinarith only [bound.2.1,range,mul_nonneg cp ap.le,ap.le]⟩
  · apply economical_bank X.fine.f (fun _=>1) (fun i=>by linarith only [X.fine.low i]) (fun _=>by norm_num) (by linarith only [paid.2]) (m:=1/2) (by norm_num) 0 (X.fine.N+1) J (Nat.succ_pos _) X.fine.fee
    intro i _;simp only [Nat.zero_add];refine ⟨X.fine.low i,?_⟩
    have guard:max b (3*X.F)≤(2:ℝ)^J*(1/2):=by
      apply max_le <;> nlinarith only [cf,range,ba,mul_nonneg cp (sub_nonneg.mpr ba),mul_nonneg cp ap.le,ap.le]
    exact (X.fine.high i).trans (X.fineCap ▸ guard)
end
end LogisticRenewal.Motif.Segments.Choice

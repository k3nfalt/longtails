import LongTails.Proofs.SeparableLogisticIsotonic.CutCalendarTransfer
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.EmpiricalLeaf
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SourceCompiler
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeDiscount

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep LogisticRenewal.Thermal CalendarSource CalendarSource.PriceTree CalendarPrice CutTree
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
attribute [local instance] Piece.ng Piece.ip Realization.ft Realization.di Realization.ng Realization.ip Realization.fd
lemma suppliedHard {p:Params} {P z Z F:ℝ} {d:ℕ} (Y:Window (p.n:ℝ) P p.ε z Z d)
    (large:17179869184*((2:ℝ)^d)^2*Z≤P)
    (lo:128≤F) (small:F≤128*Z)
    (make:∀(V u:ℝ),1≤u→u+5≤P→1≤V→6*((P+1)*V)≤(2:ℝ)^(levels Z)→
      ∃B:Piece V u (Z^32) (Z^7),‖B.trace.axis‖^2≤u+(F-26))
    (ex:P=(p.R/p.γ)^2) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η) {T:ℕ}
    (fund:T≤⌊1/(2^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)*scale (p.n:ℝ) ((P-(2:ℝ)^d*F)) p.ε*p.ε)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  obtain ⟨_,_,down,twice,X⟩:=shiftedWindow Y lo small large
  obtain ⟨low,_,_,_,_,cf,_,_⟩:=basic X
  have Z1:1≤Z:=by linarith only [low]
  let D:ℝ:=2^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)
  have D8:8192≤D:=by
    have bin:2^(13:ℕ)≤(2:ℝ)^(2^d+20:ℕ):=pow_le_pow_right₀ (by norm_num) ((by decide:13≤20).trans (Nat.le_add_left 20 _))
    exact (by norm_num:(8192:ℝ)≤2^(13:ℕ)).trans (bin.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ Z1)))
  apply executeWith X down Y.top D8 _ ex he rp yp step fund
  have s1:1≤(2:ℝ)^d:=one_le_pow₀ (by norm_num)
  have len:=mul_le_mul_of_nonneg_left lo (zero_le_one.trans s1)
  have u1:1≤(P-(2:ℝ)^d*F):=by linarith only [cf,low]
  have run:=bankFor X down twice Y.top (show (P-(2:ℝ)^d*F)/2≤(P-(2:ℝ)^d*F) by linarith only [u1])
    (show (P-(2:ℝ)^d*F)+5*(d:ℝ)≤P-5 by nlinarith only [len,(exponents d).2.1,s1])
    (show 16+(P-(2:ℝ)^d*F)+(2:ℝ)^d*((F-26)+9)≤P by nlinarith only [s1])
    (make _)
  have fixed:=durationFor X 0 (by push_cast;linarith only [low]) (by simpa only [Nat.cast_zero,zero_mul,sub_zero] using run)
  obtain ⟨B,len,price⟩:=fixed
  refine ⟨B,?_,price⟩
  dsimp only [D]
  simpa only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add,mul_assoc,mul_left_comm,mul_comm] using len

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open LongTails.Proofs.SeparableLogisticIsotonic LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution CalendarDepth
lemma universalShift {p:Params} {A P z Z:ℝ} {d:ℕ} (run:SingleCompiler A)
    (big:(2:ℝ)^110≤A) (lowA:A^550≤Z) (margin:Z≤4*A^600) (top:P≤2^82*A^894)
    (Y:Window (p.n:ℝ) P p.ε z Z d) (large:17179869184*((2:ℝ)^d)^2*Z≤P)
    (ex:P=(p.R/p.γ)^2) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ)
    {η:ℝ} (step:0<η) {T:ℕ}
    (fund:T≤⌊1/(2^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)*
      scale (p.n:ℝ) (P-(2:ℝ)^d*(2^95*A^440)) p.ε*p.ε)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  have a1:1≤A:=by linarith only [big]
  have ap:=zero_lt_one.trans_le a1
  have mult:(2:ℝ)^95≤A^110:=by linarith only [big,show A≤A^110 by simpa only [pow_one] using pow_le_pow_right₀ a1 (by decide:1≤110)]
  have cap:(2:ℝ)^95*A^440≤Z:=(mul_le_mul_of_nonneg_right mult (pow_nonneg ap.le 440)).trans
    (by simpa only [←pow_add] using lowA)
  apply suppliedHard Y large (by linarith only [one_le_pow₀ (n:=440) a1]) (cap.trans (by linarith only [(basic Y).1])) _ ex he rp yp step fund
  exact fun _ _ x y v a=>leafFromCompiler run big lowA margin top x y v a

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution LongTails.Algorithms.SeparableLogisticContactStep
open LogisticRenewal.PilotLedger.Snapshot
noncomputable section

def amplitude (Z P:ℝ) := max (max (2^110) (2*(Z/2)^(1/600:ℝ))) ((P/2^82)^(1/894:ℝ))
def corrected (n Z P ε:ℝ) (d:ℕ) :=
  let a:=amplitude Z P
  let h:=effective n Z P ε d
  if a^550≤Z then min h (scale n (P-(2:ℝ)^d*(2^95*a^440)) ε) else h

lemma radiusScale {Z P:ℝ} (zp:0≤Z) (pp:0≤P) :
    2^110≤amplitude Z P ∧ Z≤4*(amplitude Z P)^600 ∧ P≤2^82*(amplitude Z P)^894 := by
  let x:=(Z/2)^(1/600:ℝ)
  have nn:0≤x:=Real.rpow_nonneg (by positivity) _
  have base:x^600=Z/2:=by
    dsimp only [x]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    norm_num
  have xu:x≤amplitude Z P:=by
    exact (show x≤2*x by linarith only [nn]).trans ((le_max_right ..).trans (le_max_left ..))
  let y:=(P/2^82)^(1/894:ℝ)
  have yn:0≤y:=Real.rpow_nonneg (by positivity) _
  have ye:y^894=P/2^82:=by
    dsimp only [y]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    norm_num
  have yu:y≤amplitude Z P:=le_max_right ..
  have pc:=pow_le_pow_left₀ yn yu 894
  rw [ye] at pc
  refine ⟨(le_max_left ..).trans (le_max_left ..),?_,?_⟩
  · linarith only [pow_le_pow_left₀ nn xu 600,base,zp]
  · linarith only [(div_le_iff₀ (by positivity:(0:ℝ)<2^82)).mp pc]

lemma realizedHard {p:Params} {P z Z:ℝ} {d:ℕ} (Y:Window (p.n:ℝ) P p.ε z Z d)
    (large:17179869184*((2:ℝ)^d)^2*Z≤P)
    (ex:P=(p.R/p.γ)^2) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η) {T:ℕ}
    (fund:T≤⌊1/(2^(2^d+20:ℕ)*Z^(200*10^d+8*(2^d-1):ℕ)*corrected p.n Z P p.ε d*p.ε)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  dsimp only [corrected] at fund
  split at fund
  next gate =>
    rcases le_total (effective p.n Z P p.ε d) (scale p.n (P-(2:ℝ)^d*(2^95*(amplitude Z P)^440)) p.ε) with old|new
    · rw [min_eq_left old] at fund
      exact pairedHard Y large ex he rp yp step fund
    · rw [min_eq_right new] at fund
      have zp:= (basic Y).1
      have pp:0≤P:=ex ▸ sq_nonneg _
      obtain ⟨big,width,cap⟩:=radiusScale (P:=P) (by linarith only [zp]:0≤Z) pp
      exact universalShift (certifiedCompiler big) big gate width cap Y large ex he rp yp step fund
  next _ => exact pairedHard Y large ex he rp yp step fund
end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth

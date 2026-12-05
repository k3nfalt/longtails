import LongTails.Proofs.SeparableLogisticIsotonic.RampGrain
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarAtom
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource
noncomputable section
open LogisticRenewal LogisticRenewal.Motif LogisticRenewal.Motif.Ladder
attribute [local instance] Piece.ng Piece.ip Piece.fd

def rampBill (C Q:ℝ):=(C+2)/(cut Q)^2+512*Q^2+4

lemma rampTotal {a b d f Q:ℝ} (q:16≤Q) (positive:0≤a+b+d+f)
    (grant:a+b+d+f≤Q^3):
    rampBill a Q+rampBill b Q+rampBill d Q+rampBill f Q≤a+b+d+f+3072*Q^2:=by
  let S:=a+b+d+f
  have low:1/2≤cut Q:=by
    unfold cut
    linarith only [one_div_le_one_div_of_le (by norm_num:0<(16:ℝ)) q]
  have cp:0<cut Q:=lt_of_lt_of_le (by norm_num) low
  have qp:0<Q:=by linarith only [q]
  have q1:1≤Q:=by linarith only [q]
  have r:(S+8)/(cut Q)^2≤S+8+16*(S+8)/Q:=by
    apply (div_le_iff₀ (sq_pos_of_pos cp)).mpr
    have sn:0≤S+8:=by dsimp only [S];linarith only [positive]
    have lo:1/Q≤1/16:=one_div_le_one_div_of_le (by norm_num) q
    have zz:0≤1/Q:=(one_div_pos.mpr qp).le
    have sq:=mul_le_mul_of_nonneg_left lo zz
    have p:1≤(1+16*(1/Q))*(1-1/Q)^2:=by
      nlinarith only [zz,sq,mul_nonneg zz (sq_nonneg (1/Q))]
    have m:=mul_le_mul_of_nonneg_left p sn
    unfold cut;convert m using 1 <;> ring
  have gap:(S+8)/Q≤2*Q^2:=by
    rw [div_le_iff₀ qp]
    have q3:8≤Q^3:=by nlinarith only [pow_le_pow_left₀ (by norm_num:(0:ℝ)≤16) q 3]
    change S≤Q^3 at grant
    linarith only [grant,q3]
  have sum:rampBill a Q+rampBill b Q+rampBill d Q+rampBill f Q=
      (S+8)/(cut Q)^2+2048*Q^2+16:=by unfold rampBill S;ring
  rw [sum]
  change _≤S+3072*Q^2
  have mon:1≤Q^2:=one_le_pow₀ q1
  nlinarith only [r,gap,mon,show 16*(S+8)/Q=16*((S+8)/Q) by ring]

lemma rampAtom {A C K r Q:ℝ} {J:ℕ} (a1:1≤A) (c0:0≤C) (qq:16≤Q)
    (range:6*((C+1)*A)≤(2:ℝ)^J) (r64:64≤r) (k64:64≤K)
    (count:r^2*((C+2)*(J+1:ℝ))≤K) (heat:r^3*(1+Q)≤K) (large:8*(C+1)≤K)
    (axis:4*rampBill C Q≤K) : ∃B:Piece A C K r, ‖B.trace.axis‖^2=rampBill C Q/(1-8/r)^2:=by
  let T:=(C+2)/(cut Q)^2
  have cap:=binaryRange a1 c0 qq range
  obtain ⟨F,lo,top,M⟩:=(sourceLimit a1 c0 qq (P:=T-4) (by dsimp only [T];linarith) cap).some
  have fee:tests M.f (pulseEnergy M.f (fun _=>1)) 0 (M.N+1) T:=by
    simpa only [sub_add_cancel] using M.fee
  have tt:0≤T:=div_nonneg (by linarith only [c0]) (sq_nonneg _)
  obtain ⟨X⟩:=RampGrain.bank M.f (fun _=>1) (fun i=>lt_of_lt_of_le (by norm_num) (M.low i))
    (by intro i;norm_num) (by linarith only [qq]:1≤2*Q) (D:=512*Q^2) (by ring_nf; rfl)
    M.next (Nat.zero_lt_succ _) tt fee
  exact makePiece a1 c0 qq lo top M X r64 k64 count heat large axis
end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource

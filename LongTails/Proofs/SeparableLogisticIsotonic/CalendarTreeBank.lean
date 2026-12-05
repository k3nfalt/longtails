import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeRuler
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPrice
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource.PriceTree
noncomputable section
open CalendarLeaf CalendarTrace CutTree LogisticRenewal.Thermal

lemma sumShift {d:ℕ} (T:PriceTree d) (A:ℝ):T.sumWith (fun c=>c+A)=T.sumWith id+(2:ℝ)^d*A:=by
  induction T with
  | atom c=>simp [sumWith]
  | branch l r il ir=>rw [sumWith,il,ir,sumWith,pow_succ];ring

lemma rangeAt {K q C:ℝ} (k1:1≤K) (q1:1≤q) (c0:0≤C) {j d:ℕ} (jd:j≤d):
    max (width K q j) (C*(K*span q j)^2)≤max (width K q d) (C*(K*span q d)^2):=by
  have k0:=zero_le_one.trans k1
  have a:=pow_le_pow_right₀ q1 (Nat.pow_le_pow_right (by decide:0<2) jd)
  have b:=mul_le_mul_of_nonneg_left a k0
  have p:=mul_nonneg k0 (pow_nonneg (zero_le_one.trans q1) (2^j:ℕ))
  exact max_le_max (pow_le_pow_left₀ p b 4) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p b 2) c0)

attribute [local instance] Realization.ft Realization.di Realization.ng Realization.ip Realization.fd Piece.ng Piece.ip Piece.fd

lemma build {K q C v K' r R fee:ℝ} (d J:ℕ) (k1:1≤K) (q1:1≤q)
    (v1:1≤v) (room:v+5*d≤C) (cost:8*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤K) (major:64*C≤K)
    (range:max (width K q d) (C*(K*span q d)^2)<(2:ℝ)^(J+1))
    (heavy:threshold K q d<W (width K q d) v)
    (k64:64≤K') (R1:1≤R) (Rk:R≤K') (stages:(d:ℝ)/R≤4/r)
    (supply:∀a,1≤a ∧ a≤C→∃B:Piece (width K q 0) a K' r,‖B.trace.axis‖^2≤a+fee):
    let V:=width K q 0
    ∃B:Realization V (V^(2^d:ℕ)) (K'^(10^d:ℕ)) (1-4/r+d/R),
      W (width K q d) v≤(2*K)^(2^d-1:ℕ)*(B.trace.length:ℝ) ∧
      ‖B.trace.axis‖^2≤v+(2:ℝ)^d*(fee+9):=by
  intro V
  have c0:0≤C:=by nlinarith only [v1,room,Nat.cast_nonneg (α:=ℝ) d]
  have v0:1≤V:=by dsimp [V,width,span];exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le k1 (one_le_pow₀ q1))
  have k:1≤2*K:=by linarith only [k1]
  obtain ⟨T,h,sum,len⟩:=extract k (width K q) (threshold K q) d v1 room (fun j jd p pp pc strong=>
    splitAt j k1 q1 pp pc cost major ((rangeAt k1 q1 c0 (Nat.succ_le_of_lt jd)).trans_lt range) strong) heavy
  obtain ⟨B,lb,axis⟩:=T.realize v0 k64 R1 Rk _ _ supply h stages
  refine ⟨B,len.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast lb) (pow_nonneg (zero_le_one.trans k) _)),?_⟩
  rw [sumShift,sum] at axis
  push_cast at axis;linarith only [axis]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource.PriceTree

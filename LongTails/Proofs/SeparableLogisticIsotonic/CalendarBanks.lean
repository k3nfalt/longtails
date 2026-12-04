import LongTails.Proofs.SeparableLogisticIsotonic.CalendarResources
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
noncomputable section
open CalendarPrice CalendarSource CentralUnits CutTree LogisticRenewal.Thermal
open LongTails.Algorithms.SeparableLogisticContactStep
attribute [local instance] Atom.ng Atom.ip Atom.fd Bank.ng Bank.ip Bank.fd Bank.ft Bank.di
variable {n C ε z:ℝ} (X:Window n C ε z)
local notation "h" => scale n C ε
local notation "q" => root h z
local notation "V" => ((z^8)^3*q^2)
local notation "J" => levels z

include X in
lemma leaf {a:ℝ} (a1:1≤a) (ac:a+5≤C) (v1:1≤V)
    (area:6*((C+1)*V)≤(2:ℝ)^J):Nonempty (Atom V a (z^32) (z^7) J):=by
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have up {i j:ℕ} (ij:i≤j):z^i≤z^j:=pow_le_pow_right₀ z1 ij
  have first {i : ℕ} (one : 1 ≤ i) : z ≤ z^i := by simpa only [pow_one] using up one
  have cc:C≤z^5:=by nlinarith only [X.top,mul_le_mul_of_nonneg_right (show 2≤z by linarith only [X.large]) (pow_nonneg zp.le 4)]
  have ac':a+2≤z^5:=by linarith only [ac,cc]
  have jl:(J:ℝ)+1≤z^2:=by nlinarith only [(index z1).2,X.large,mul_nonneg zp.le (show 0≤z-8 by linarith only [X.large])]
  have rr:64≤z^7:=le_trans (by linarith only [X.large]:64≤z) (first (by decide))
  have kk:64≤z^32:=rr.trans (up (by decide))
  refine atom (Q:=z^6) v1 (by linarith only [a1]) (by linarith only [first (i:=6) (by decide),X.large]) (by linarith only [up (by decide:5≤6),ac']) ?_ rr kk ?_ ?_ ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [ac]:a+1≤C+1) (zero_le_one.trans v1)) (by norm_num:(0:ℝ)≤6)).trans area
  · have m:=mul_le_mul ac' jl (by positivity : 0≤(J:ℝ)+1) (pow_nonneg zp.le 5)
    nlinarith only [mul_le_mul_of_nonneg_left m (pow_nonneg zp.le 14),up (by decide:21≤32)]
  · have b:1+z^6≤z^7:=by nlinarith only [one_le_pow₀ (n:=6) z1,mul_le_mul_of_nonneg_right (show 2≤z by linarith only [X.large]) (pow_nonneg zp.le 6)]
    nlinarith only [mul_le_mul_of_nonneg_left b (pow_nonneg zp.le 21),up (by decide:28≤32)]
  · nlinarith only [ac',mul_le_mul_of_nonneg_right (show 8≤z by linarith only [X.large]) (pow_nonneg zp.le 5),up (by decide:6≤32)]
  · have root:Real.sqrt C≤C:=by
      have c1:=a1.trans (by linarith only [ac]:a≤C)
      nlinarith only [Real.sq_sqrt (zero_le_one.trans c1),sq_nonneg (Real.sqrt C-1),c1]
    change 4*CalendarPrice.fee a J≤z^32
    nlinarith only [fee_bound J ac,root,ac,cc,jl,first (i:=5) (by decide),up (by decide:2≤5),up (by decide:6≤32),
      mul_le_mul_of_nonneg_right (show 100≤z by linarith only [X.large]) (pow_nonneg zp.le 5),one_le_pow₀ (n:=5) z1]

include X in
lemma banks : ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤C ∧
    W (q^8) (donor z C)≤8*(z^8)^3*(B.trace.length:ℝ):=by
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  obtain ⟨_,_,_,_,q1,_,_⟩:=roots X
  have v1:1≤V:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ z1)) (one_le_pow₀ q1)
  have c1:2≤C:=by nlinarith only [X.floor,sq_nonneg (z-1),X.large]
  obtain ⟨_,lo,cash,_,_⟩:=reserve X.large X.floor
  obtain ⟨ck,ct,ar,br,leafArea⟩:=widths X
  obtain ⟨a,b,d,e,a1,b1,d1,e1,sum,split⟩:=CalendarSplit.four q1 (by linarith only [lo,c1])
    (by linarith only [cash,Real.sqrt_nonneg C,Nat.cast_nonneg (α:=ℝ) J]:donor z C+5≤C) ck (one_le_pow₀ z1) ar br ct (heavy X)
  obtain ⟨all,paid⟩:=CalendarPrice.paid X.large X.floor X.top a1 b1 d1 e1 sum
  obtain ⟨A⟩:=leaf X a1 (all a (by simp)) v1 leafArea
  obtain ⟨B⟩:=leaf X b1 (all b (by simp)) v1 leafArea
  obtain ⟨D⟩:=leaf X d1 (all d (by simp)) v1 leafArea
  obtain ⟨E⟩:=leaf X e1 (all e (by simp)) v1 leafArea
  have rr:64≤z^7:=le_trans (by linarith only [X.large]:64≤z) (by simpa only [pow_one] using pow_le_pow_right₀ z1 (by decide:1≤7))
  have rk:=pow_le_pow_right₀ z1 (by decide:7≤32)
  obtain ⟨bank,len,price⟩:=CalendarSource.four (rr.trans rk) rr rk v1 A B D E
  refine ⟨bank,?_,split.trans ?_⟩
  · rw [price,A.cost,B.cost,D.cost,E.cost,←add_div,←add_div,←add_div]
    exact paid
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold W
    exact_mod_cast len
end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers

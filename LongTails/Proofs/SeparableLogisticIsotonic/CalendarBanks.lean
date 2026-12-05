import LongTails.Proofs.SeparableLogisticIsotonic.CalendarResources
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
noncomputable section
open CalendarPrice CalendarSource CentralUnits CutTree LogisticRenewal.Thermal
open LongTails.Algorithms.SeparableLogisticContactStep
attribute [local instance] Piece.ng Piece.ip Piece.fd Bank.ng Bank.ip Bank.fd Bank.ft Bank.di
variable {n C ε z:ℝ} (X:Window n C ε z)
local notation "h" => scale n C ε
local notation "q" => root h z
local notation "V" => ((z^8)^3*q^2)
local notation "J" => levels z

include X in
lemma leafSize {a amplitude:ℝ} (ac:a+5≤C) (v1:1≤amplitude) (area:6*((C+1)*amplitude)≤(2:ℝ)^J):
    6*((a+1)*amplitude)≤(2:ℝ)^J ∧ 64≤z^7 ∧ 64≤z^32 ∧
    (z^7)^2*((a+2)*(J+1:ℝ))≤z^32 ∧ (z^7)^3*(1+z^6)≤z^32 ∧ 8*(a+1)≤z^32 ∧ a+1≤z^6:=by
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have up {i j:ℕ} (ij:i≤j):z^i≤z^j:=pow_le_pow_right₀ z1 ij
  have first {i : ℕ} (one : 1 ≤ i) : z ≤ z^i := by simpa only [pow_one] using up one
  have cc:C≤z^5:=by nlinarith only [X.top,mul_le_mul_of_nonneg_right (show 2≤z by linarith only [X.large]) (pow_nonneg zp.le 4)]
  have ac':a+2≤z^5:=by linarith only [ac,cc]
  have jl:(J:ℝ)+1≤z^2:=by nlinarith only [(index z1).2,X.large,mul_nonneg zp.le (show 0≤z-8 by linarith only [X.large])]
  have rr:64≤z^7:=le_trans (by linarith only [X.large]:64≤z) (first (by decide))
  have kk:64≤z^32:=rr.trans (up (by decide))
  refine ⟨?_,rr,kk,?_,?_,?_,by linarith only [up (by decide:5≤6),ac',cc]⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [ac]:a+1≤C+1) (zero_le_one.trans v1)) (by norm_num:(0:ℝ)≤6)).trans area
  · have m:=mul_le_mul ac' jl (by positivity : 0≤(J:ℝ)+1) (pow_nonneg zp.le 5)
    nlinarith only [mul_le_mul_of_nonneg_left m (pow_nonneg zp.le 14),up (by decide:21≤32)]
  · have b:1+z^6≤z^7:=by nlinarith only [one_le_pow₀ (n:=6) z1,mul_le_mul_of_nonneg_right (show 2≤z by linarith only [X.large]) (pow_nonneg zp.le 6)]
    nlinarith only [mul_le_mul_of_nonneg_left b (pow_nonneg zp.le 21),up (by decide:28≤32)]
  · nlinarith only [ac',mul_le_mul_of_nonneg_right (show 8≤z by linarith only [X.large]) (pow_nonneg zp.le 5),up (by decide:6≤32)]

include X in
lemma leaf {a amplitude:ℝ} (a1:1≤a) (ac:a+5≤C) (v1:1≤amplitude)
    (area:6*((C+1)*amplitude)≤(2:ℝ)^J):
    ∃B:Piece amplitude a (z^32) (z^7), ‖B.trace.axis‖^2=CalendarPrice.fee a J/(1-8/z^7)^2:=by
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have up {i j:ℕ} (ij:i≤j):z^i≤z^j:=pow_le_pow_right₀ z1 ij
  have first {i : ℕ} (one : 1 ≤ i) : z ≤ z^i := by simpa only [pow_one] using up one
  have cc:C≤z^5:=by nlinarith only [X.top,mul_le_mul_of_nonneg_right (show 2≤z by linarith only [X.large]) (pow_nonneg zp.le 4)]
  have jl:(J:ℝ)+1≤z^2:=by nlinarith only [(index z1).2,X.large,mul_nonneg zp.le (show 0≤z-8 by linarith only [X.large])]
  obtain ⟨range,rr,kk,num,heat,scale,pitchCap⟩:=leafSize X ac v1 area
  apply atom (Q:=z^6) v1 (by linarith only [a1]) (by linarith only [first (i:=6) (by decide),X.large]) pitchCap range rr kk num heat scale
  have root:Real.sqrt C≤C:=by
    have c1:=a1.trans (by linarith only [ac]:a≤C)
    nlinarith only [Real.sq_sqrt (zero_le_one.trans c1),sq_nonneg (Real.sqrt C-1),c1]
  change 4*CalendarPrice.fee a J≤z^32
  nlinarith only [fee_bound J ac,root,ac,cc,jl,first (i:=5) (by decide),up (by decide:2≤5),up (by decide:6≤32),
    mul_le_mul_of_nonneg_right (show 100≤z by linarith only [X.large]) (pow_nonneg zp.le 5),one_le_pow₀ (n:=5) z1]

include X in
lemma banksWith {v P:ℝ} (lo:C/2≤v) (cap:v+32≤C) (bill:ℝ→ℝ)
    (make:∀a,1≤a→a+5≤C→1≤V→6*((C+1)*V)≤(2:ℝ)^J→
      ∃B:Piece V a (z^32) (z^7),‖B.trace.axis‖^2≤bill a)
    (cash:∀a b d e:ℝ,1≤a→1≤b→1≤d→1≤e→a+b+d+e=v+27→16+(bill a+bill b+bill d+bill e)≤P):
    ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤P ∧ W (q^8) v≤8*(z^8)^3*(B.trace.length:ℝ):=by
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  obtain ⟨_,_,_,_,q1,_,_⟩:=roots X
  have v1:1≤V:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ z1)) (one_le_pow₀ q1)
  have c1:2≤C:=by nlinarith only [X.floor,sq_nonneg (z-1),X.large]
  obtain ⟨ck,ct,ar,br,leafArea⟩:=widths X
  obtain ⟨a,b,d,e,a1,b1,d1,e1,sum,split⟩:=CalendarSplit.four q1 (by linarith only [lo,c1])
    (by linarith only [cap]:v+5≤C) ck (one_le_pow₀ z1) ar br ct (heavy X lo)
  have all(y:ℝ)(sub:y∈({a,b,d,e}:Set ℝ)):y+5≤C:=by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at sub
    rcases sub with eq|eq|eq|eq <;> rw [eq] <;> linarith only [a1,b1,d1,e1,cap,sum]
  obtain ⟨A,pa⟩:=make a a1 (all _ (by simp)) v1 leafArea
  obtain ⟨B,pb⟩:=make b b1 (all _ (by simp)) v1 leafArea
  obtain ⟨D,pd⟩:=make d d1 (all _ (by simp)) v1 leafArea
  obtain ⟨E,pe⟩:=make e e1 (all _ (by simp)) v1 leafArea
  have rr:64≤z^7:=le_trans (by linarith only [X.large]:64≤z) (by simpa only [pow_one] using pow_le_pow_right₀ z1 (by decide:1≤7))
  have rk:=pow_le_pow_right₀ z1 (by decide:7≤32)
  obtain ⟨bank,len,price⟩:=CalendarSource.four (rr.trans rk) rr rk v1 A B D E
  refine ⟨bank,?_,split.trans ?_⟩
  · rw [price];linarith only [pa,pb,pd,pe,cash a b d e a1 b1 d1 e1 sum]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold W
    exact_mod_cast len

include X in
lemma banks (rich:z^2≤C) : ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤C ∧
    W (q^8) (donor z C)≤8*(z^8)^3*(B.trace.length:ℝ):=by
  obtain ⟨_,lo,cash,_,_⟩:=reserve X.large rich
  apply banksWith X lo (by linarith only [cash,Real.sqrt_nonneg C,Nat.cast_nonneg (α:=ℝ) J]) (fun a=>CalendarPrice.fee a J/(1-8/z^7)^2)
  · intro a a1 ac v1 area
    obtain ⟨B,charge⟩:=leaf X a1 ac v1 area
    exact ⟨B,charge.le⟩
  · intro a b d e a1 b1 d1 e1 sum
    rw [←add_div,←add_div,←add_div]
    exact (CalendarPrice.paid X.large rich X.top a1 b1 d1 e1 sum).2

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers

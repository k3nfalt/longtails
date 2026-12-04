import LongTails.Proofs.SeparableLogisticIsotonic.PeriodSelectedSource
import LongTails.Proofs.SeparableLogisticIsotonic.Donor

namespace LongTails.Proofs.SeparableLogisticIsotonic.SelectedDuration

open LogisticRenewal.Thermal LogisticRenewal.Motif LogisticRenewal.Motif.Segments
open LogisticRenewal.Period.Clock

lemma fee_loss {q C:ℝ} (q1:1≤q) (cn:0≤C) :
    C*q^4/q^2+C*q^2+Real.sqrt ((C*q^4/q^2)*(C*q^4))≤3*C*q^3 := by
  have qp:=zero_lt_one.trans_le q1
  rw [show C*q^4/q^2=C*q^2 by field_simp,show C*q^2*(C*q^4)=(C*q^3)^2 by ring,Real.sqrt_sq (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (show 2≤3 by decide)) cn]

lemma selected {h C F q Q:ℝ} {d J:ℕ} (jp:0<J) (fp:1≤F) (hp:2*F≤h) (q1:1≤q)
    (raw:q^4=h/F) (room:16777216*(J:ℝ)≤C) (fit:(2:ℝ)^d*(131072*h*C)<(2:ℝ)^J) (ds:(d:ℝ)≤128*(J:ℝ))
    (rp:4096*Real.log (131072*h)+4≤C) (hot:16≤Q) (cq:C≤Q) :
    let c:=C-(d:ℝ)*(C/(256*J))
    let V:=(4:ℝ)^d*(2*((2:ℝ)^d*(262144*C*F)))
    (16*V*C)^2≤q → ∃T:ℕ,∃a:ℕ→ℝ,∃B:Choice a T J (q^4) (q^2) c Q,
      (∀i<T,0≤a i ∧ a i≤q^4) ∧ (∑i∈Finset.range T,a i)≤c*q^4 ∧
      (envelope (131072*h) C:ℝ)≤8*V*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2*(Fintype.card (Active B.G.outerPick):ℝ)*(B.fine.N+1) := by
  intro c V ample
  have j1:1≤(J:ℝ):=by exact_mod_cast jp
  have c1:1≤C:=by linarith
  have pos:0<h:=by linarith
  have qn:=zero_le_one.trans q1
  have fn:=zero_le_one.trans fp
  have fpos:=zero_lt_one.trans_le fp
  have raw':q^4*F=h:=(eq_div_iff fpos.ne').mp raw
  have qbound:q^4≤h:=by rw [←raw'];simpa only [mul_one] using mul_le_mul_of_nonneg_left fp (pow_nonneg qn 4)
  have debit:0≤(d:ℝ)*(C/(256*J)):=by positivity
  have upper:c≤C:=by dsimp only [c];linarith
  have lower:0≤c:=by
    have bound:=mul_le_mul_of_nonneg_right ds (show 0≤C/(256*J) by positivity)
    have id:128*(J:ℝ)*(C/(256*J))=C/2:=by field_simp;ring
    dsimp only [c];linarith only [bound,id,c1]
  have v1:1≤V:=by
    dsimp only [V];repeat' first | apply one_le_mul_of_one_le_of_one_le | apply one_le_pow₀
    all_goals linarith
  obtain ⟨T,count,word⟩:=Donor.prepare jp fp hp room fit ds
  obtain ⟨len,cap⟩:=Donor.duration q1 qbound c1 v1 ample rp count
  rw [←raw] at word
  obtain ⟨a,sz,price⟩:=word
  have sq:q^2≤q^4:=pow_le_pow_right₀ q1 (by decide)
  have big:3*C*q^4<(2:ℝ)^J:=by
    apply lt_of_le_of_lt _ fit
    have aff:=mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=d) (by norm_num : (1:ℝ)≤2)) (show 0≤131072*h*C by positivity)
    nlinarith only [aff,mul_le_mul_of_nonneg_left qbound (show 0≤C by linarith),mul_nonneg pos.le (zero_le_one.trans c1)]
  have grow:(2:ℝ)^J≤(2:ℝ)^(J+1):=pow_le_pow_right₀ (by norm_num) (by omega)
  have limit:3*c*q^2≤3*C*q^4:=by gcongr
  have small:max (q^4) (c*q^2)<(2:ℝ)^(J+1):=by
    apply lt_of_le_of_lt _ (big.trans_le grow);apply max_le
    · nlinarith only [mul_le_mul_of_nonneg_right c1 (pow_nonneg qn 4),pow_nonneg qn 4]
    · nlinarith only [limit,mul_nonneg lower (sq_nonneg q)]
  have top:max (q^2) (3*(c*q^2))<Q^(J+1):=by
    apply lt_of_le_of_lt _ ((big.trans_le grow).trans_le (pow_le_pow_left₀ (by norm_num) (by linarith : 2≤Q) _))
    apply max_le
    · nlinarith only [sq,mul_le_mul_of_nonneg_right c1 (pow_nonneg qn 4),pow_nonneg qn 4]
    · linarith only [limit]
  have discarded:=fee_loss q1 lower
  have enough:3*c*q^3<(T:ℝ):=by nlinarith only [len,mul_le_mul_of_nonneg_right upper (pow_nonneg qn 3),mul_pos (zero_lt_one.trans_le c1) (pow_pos (zero_lt_one.trans_le q1) 3)]
  obtain ⟨B⟩:=choosePlan (one_le_pow₀ q1) sq hot (upper.trans cq) lower small top sz price (discarded.trans_lt enough)
  have bd i (hi:i<T):0≤a i ∧ a i≤q^4:=⟨zero_le_one.trans (sz _ hi).1,(sz _ hi).2⟩
  refine ⟨T,a,B,bd,Division.global c _ (pow_pos (zero_lt_one.trans_le q1) _) bd (price T le_rfl),?_⟩
  let work:=(Fintype.card (Active B.G.outerPick):ℝ)*(B.fine.N+1)
  have slots:=B.duration
  push_cast at slots
  have cc:(⌈c⌉₊:ℝ)≤⌈C⌉₊:=Nat.cast_le.mpr (Nat.ceil_mono upper)
  have offset:=mul_le_mul_of_nonneg_right cc (show 0≤((J:ℝ)+2)^2*work by dsimp [work];positivity)
  have main:(T:ℝ)≤4*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2*work:=by
    dsimp only [work] at offset ⊢
    nlinarith only [slots,discarded,len,offset,mul_le_mul_of_nonneg_right upper (pow_nonneg qn 3)]
  exact cap.trans ((mul_le_mul_of_nonneg_left main (show 0≤2*V by linarith)).trans_eq (by dsimp only [work];ring))

end LongTails.Proofs.SeparableLogisticIsotonic.SelectedDuration

import LongTails.Proofs.SeparableLogisticIsotonic.Balance

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

structure Inputs (n c ε : ℝ) : Prop where
  margin : 128≤c
  samples : 10*c≤n
  pos : 0<ε
  precision : ε*n^2<1
  growing : c≤Real.log (Real.log (1/(2*n*ε)))

noncomputable def span (n ε : ℝ) := Real.log (1/(2*n*ε))
noncomputable def level (c : ℝ) := ⌊c⌋₊-3
noncomputable def bits (c : ℝ) := Nat.log 2 (level c+1)
noncomputable def unitPrice (n c ε : ℝ) := span n ε / (2^16*((level c:ℝ)+1)*(bits c:ℝ))

lemma accuracy {n c ε:ℝ} (h:Inputs n c ε) :
    0<n ∧ 0<c ∧ 0<ε ∧ 0<span n ε ∧ 1≤span n ε ∧ ε<1 ∧
    Real.log n≤span n ε+1 ∧ -Real.log ε≤2*span n ε+2 := by
  have cm:=h.margin
  have ns:=h.samples
  have np : 0<n := by linarith
  have cp : 0<c := by linarith
  have ep := h.pos
  have nn : 2*n≤n^2 := by nlinarith [sq_nonneg (n-2),ns,cm]
  have ne : 2*n*ε < 1 := by nlinarith only [h.precision,mul_le_mul_of_nonneg_right nn ep.le]
  have sp : 0<span n ε := Real.log_pos ((one_lt_div (by positivity : 0<2*n*ε)).2 (by linarith))
  have lp : 1≤span n ε := by
    by_contra! lo
    exact (not_lt_of_ge (h.growing.trans' cm)) (by
      change Real.log (span n ε)<128
      linarith only [Real.log_nonpos sp.le lo.le])
  have one : ε<1 := by nlinarith only [ne,mul_le_mul_of_nonneg_right (show 1≤2*n by linarith) h.pos.le]
  have logeq : span n ε= -Real.log 2-Real.log n-Real.log ε := by
    unfold span;rw [one_div,Real.log_inv,Real.log_mul (by positivity) h.pos.ne',Real.log_mul (by norm_num) np.ne'];ring
  have hnl : Real.log ε+2*Real.log n≤0 := by
    have a:=Real.log_nonpos (by positivity : 0≤ε*n^2) h.precision.le
    rwa [Real.log_mul h.pos.ne' (sq_pos_of_pos np).ne', Real.log_pow, Nat.cast_ofNat] at a
  exact ⟨np,cp,h.pos,sp,lp,one,by linarith only [hnl,logeq,Real.log_two_lt_d9],by linarith only [logeq,hnl,Real.log_two_lt_d9]⟩

lemma rankFacts {c:ℝ} (cm : 128≤c) :
    let s:=level c
    let q:=bits c
    125≤s ∧ (s:ℝ)+3≤c ∧ c<(s:ℝ)+4 ∧
    6≤q ∧ (q:ℝ)≤c ∧ Real.log (96*c)≤3*q := by
  intro s q
  have f : 128≤⌊c⌋₊ := (Nat.le_floor (by exact_mod_cast cm))
  have sn : s+3=⌊c⌋₊ := by dsimp [s,level];omega
  have slo : (s:ℝ)+3≤c := by have a:=Nat.floor_le (by linarith : 0≤c); rw [←sn] at a;exact_mod_cast a
  have shi : c<(s:ℝ)+4 := by have a:=Nat.lt_floor_add_one c;rw [←sn] at a;push_cast at a;linarith
  have s125 : 125≤s := by omega
  have q6 : 6≤q := (Nat.le_log_iff_pow_le (by decide) (by omega : s+1≠0)).mpr (by norm_num;omega)
  have qle : q≤s+1 := Nat.log_le_self _ _
  have c4 : c≤2*((s:ℝ)+1) := by
    have ss : (125:ℝ)≤s := by exact_mod_cast s125
    linarith only [ss,shi]
  have hi : (s:ℝ)+1 ≤ (2:ℝ)^(q+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) (s+1)).le
  have cl : 96*c≤(2:ℝ)^(q+9) := by
    rw [show q+9=q+1+8 by omega,pow_add];norm_num
    nlinarith only [hi,c4,slo,cm]
  have bound:=Real.log_le_log (by linarith : 0<96*c) cl
  rw [Real.log_pow] at bound
  have qr : (6:ℝ)≤q := by exact_mod_cast q6
  push_cast at bound
  refine ⟨s125,slo,shi,q6,?_,?_⟩
  · have hh : (q:ℝ)≤(s:ℝ)+1 := by exact_mod_cast qle
    linarith
  · nlinarith only [bound,qr,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show 0≤(q:ℝ)+9 by linarith)]

lemma bigCosts {c L:ℝ} (cm : 128≤c) (lp : 0<L) (growth : c≤Real.log L) :
    2^18*c^2≤Real.sqrt L ∧ 2^18*c^2≤L := by
  have cp : 0<c := by linarith
  have e : Real.log c≤c/16 := by
    have a:=Real.log_le_sub_one_of_pos (by positivity : 0<c/128)
    rw [Real.log_div cp.ne' (by norm_num),
      show (128:ℝ)=2^7 by norm_num, Real.log_pow] at a
    push_cast at a
    linarith only [a,cm,Real.log_two_lt_d9]
  have hroot:=Real.sq_sqrt lp.le
  have root:=Real.sqrt_pos.mpr lp
  have hs : 2^18*c^2≤Real.sqrt L := by
    apply (Real.log_le_log_iff (by positivity) root).mp
    rw [Real.log_mul (by norm_num) (sq_pos_of_pos cp).ne',Real.log_pow,Real.log_pow,Real.log_sqrt lp.le]
    push_cast
    linarith only [Real.log_two_lt_d9,e,cm,growth]
  have r1 : 1≤Real.sqrt L := by nlinarith only [hs,cm,sq_nonneg (c-1)]
  have rL : Real.sqrt L≤L := by nlinarith only [hroot,mul_le_mul_of_nonneg_right r1 root.le]
  exact ⟨hs,hs.trans rL⟩

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeSplit
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource.PriceTree
noncomputable section
open CutTree CalendarSplit LogisticRenewal.Thermal

def span (q:ℝ) (j:ℕ):=q^(2^j:ℕ)
def width (K q:ℝ) (j:ℕ):=(K*span q j)^4
def threshold (K q:ℝ) (j:ℕ):=(4*K^6)^(j+1)*(span q j)^4/q

lemma span_succ (q:ℝ) (j:ℕ):span q (j+1)=(span q j)^2:=by
  simp only [span,pow_succ (2:ℕ),pow_mul]

lemma span_lower {q:ℝ} (q1:1≤q) (j:ℕ):q≤span q j:=by
  simpa only [span,pow_one] using pow_le_pow_right₀ q1 (Nat.one_le_pow j 2 (by decide))

lemma threshold_succ {q:ℝ} (K:ℝ) (j:ℕ):
    threshold K q (j+1)=4*K^6*threshold K q j*(span q j)^4:=by
  simp only [threshold,span_succ,pow_succ (4*K^6) (j+1)]
  ring

lemma threshold_lower {K q:ℝ} (k1:1≤K) (q1:1≤q) (j:ℕ):
    (span q j)^2≤threshold K q j:=by
  have v:=span_lower q1 j
  have s1:=q1.trans v
  have sp:=zero_lt_one.trans_le s1
  have q0:=zero_lt_one.trans_le q1
  have k:1≤4*K^6:=by linarith only [one_le_pow₀ (n:=6) k1]
  have shape: q≤(span q j)^2:=le_trans v (by nlinarith only [mul_nonneg sp.le (sub_nonneg.mpr s1)])
  apply (le_div_iff₀ q0).mpr
  calc
    _ ≤ (span q j)^2*(span q j)^2:=mul_le_mul_of_nonneg_left shape (sq_nonneg _)
    _ = (span q j)^4:=by ring
    _ ≤ _:=le_mul_of_one_le_left (pow_nonneg sp.le 4) (one_le_pow₀ k)

lemma splitAt {K C q p:ℝ} (j:ℕ) {J:ℕ} (k1:1≤K) (q1:1≤q) (p1:1≤p)
    (pc:p+5≤C) (cost:8*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤K) (major:64*C≤K)
    (range:max (width K q (j+1)) (C*(K*span q (j+1))^2)<(2:ℝ)^(J+1))
    (heavy:threshold K q (j+1)<W (width K q (j+1)) p):
    ∃a b:ℝ,1≤a ∧ 1≤b ∧ a+b=p+9 ∧ a≤p+5 ∧ b≤p+5 ∧
      threshold K q j<W (width K q j) a ∧ threshold K q j<W (width K q j) b ∧
      W (width K q (j+1)) p≤(2*K)*W (width K q j) a*W (width K q j) b:=by
  let y:=span q j
  have kp:=zero_lt_one.trans_le k1
  have y1:=q1.trans (span_lower q1 j)
  have yp:0<y:=zero_lt_one.trans_le y1
  have pC:p≤C:=by linarith only [pc]
  have k2:K≤K^2:=by nlinarith only [mul_nonneg kp.le (sub_nonneg.mpr k1)]
  have rad:64*p*(K*span q (j+1))^2≤width K q j:=by
    rw [span_succ,width]
    nlinarith only [mul_le_mul_of_nonneg_right (show 64*p≤K^2 by linarith only [pC,major,k2]) (mul_nonneg (sq_nonneg K) (pow_nonneg yp.le 4))]
  have param:=CalendarSplit.level (one_le_mul_of_one_le_of_one_le k1 (q1.trans (span_lower q1 (j+1)))) p1 rad
    ((max_le_max_left _ (mul_le_mul_of_nonneg_right pC (sq_nonneg _))).trans_lt range)
    (le_trans (by gcongr : 8*((⌈p⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤8*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2) cost)
    (by linarith only [p1,pC,major]:3*p≤K)
  obtain ⟨a,b,a1,b1,ab,ac,bc,root⟩:=param
  have cap (v:ℝ) (v1:1≤v) (vc:v≤p+5):W (width K q j) v≤K^5*y^4:=by
    have z:=Balance.cap (mul_nonneg (pow_nonneg (mul_pos kp yp).le 4) (zero_le_one.trans v1))
    change W (width K q j) v≤(K*y)^4*v at z
    calc
      _ ≤ _:=z
      _ ≤ (K*y)^4*K:=mul_le_mul_of_nonneg_left (by linarith only [major,pc,vc,p1]) (pow_nonneg (mul_pos kp yp).le 4)
      _ = _:=by ring
  have root':W (width K q (j+1)) p≤K*W (width K q j) a*W (width K q j) b+K^4*y^6:=by
    convert root using 1 <;> simp only [width,span_succ,y];ring
  have pay:=threshold_lower k1 q1 j
  change y^2≤threshold K q j at pay
  have k46:K^4≤K^6:=pow_le_pow_right₀ k1 (by decide)
  have enough:K^4*y^6≤K^6*threshold K q j*y^4:=by
    convert mul_le_mul_of_nonneg_right (mul_le_mul k46 pay (sq_nonneg _) (pow_nonneg kp.le 6)) (pow_nonneg yp.le 4) using 1;ring
  have reserve:0≤K^6*threshold K q j*y^4:=mul_nonneg (mul_nonneg (pow_nonneg kp.le 6) ((sq_nonneg _).trans pay)) (pow_nonneg yp.le 4)
  rw [threshold_succ] at heavy
  obtain ⟨left,right,bound⟩:=strongSplit kp.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (cap _ a1 ac) (cap _ b1 bc)
    ((sq_nonneg _).trans pay) root' (by nlinarith only [enough,reserve]) (by nlinarith only [enough,reserve]) heavy
  exact ⟨a,b,a1,b1,ab,ac,bc,left,right,bound⟩

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource.PriceTree

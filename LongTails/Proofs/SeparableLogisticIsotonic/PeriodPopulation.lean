import LongTails.Proofs.SeparableLogisticIsotonic.PeriodTrueMass
namespace LogisticRenewal.Motif.Segments.Choice
noncomputable section
open LogisticRenewal.Period LogisticRenewal.Period.Clock
variable {a:ℕ→ℝ} {T J:ℕ} {A b c Q:ℝ} (X:Choice a T J A b c Q)
lemma sizes {L:ℝ} (b1:1≤b) (bal:A=b^2) (large:4*(c+1)*(J+1)≤L) :
   ((X.fine.N+1:ℕ):ℝ)≤L*b ∧ (X.G.N:ℝ)≤L*b:=by
  have cp:=X.paid.1.trans X.paid.2
  have jn:0≤(J:ℝ):=Nat.cast_nonneg _
  have sz:((X.fine.N+1:ℕ):ℝ)≤(X.nf+1:ℝ)*(J+1):=by exact_mod_cast X.fine.size
  have nf:=X.kept.trans X.smallF
  have bpos:0<b:=zero_lt_one.trans_le b1
  have num:=mul_le_mul_of_nonneg_right large bpos.le
  have kk:=mul_le_mul_of_nonneg_right nf (show 0≤(J:ℝ)+1 by positivity)
  have cc:=mul_le_mul_of_nonneg_left b1 (show 0≤4*(c+1)*(J+1) by positivity)
  constructor
  · nlinarith only [sz,kk,num,cc,b1,jn,mul_nonneg cp (mul_nonneg jn bpos.le),mul_nonneg cp bpos.le,mul_nonneg jn bpos.le,mul_nonneg (sub_nonneg.mpr b1) jn]
  · have eq:c*A/b+c*A/A=c*b+c:=by rw [bal];field_simp
    have h:=X.count.trans_eq eq
    nlinarith only [h,num,cp,mul_nonneg cp (sub_nonneg.mpr b1),mul_nonneg cp (mul_nonneg jn bpos.le),mul_nonneg jn bpos.le,bpos.le]
lemma counts {n m N:ℕ} {z c A L b B:ℝ} (fine:n≤L*b) (outer:m≤L*b)
    (many:256*L*b≤N) (room:2^16*z*L*A≤B*N) (budget:1≤B) (cp:0≤c) (cl:64*(1+c)^2≤L)
    (za:0≤z*A) {sum:ℝ} (mass:sum≤z*(64*c*A)) :
    (n+m:ℝ)+2*sum/B≤N/32:=by
  have bp:0<B:=zero_lt_one.trans_le budget
  have cL:c≤L:=by nlinarith only [cl,sq_nonneg c,cp]
  have hi:=mul_le_mul_of_nonneg_right cL za
  have bound:2*sum/B≤(N:ℝ)/64:=by
    apply (div_le_iff₀ bp).mpr
    nlinarith only [mass,hi,room,mul_nonneg (by linarith only [cL,cp]:0≤L) za]
  linarith only [fine,outer,many,bound]
end
end LogisticRenewal.Motif.Segments.Choice

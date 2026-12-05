import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPair
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodEmpirical
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarInteger
noncomputable section
open CalendarTrace LogisticRenewal.Period.Empirical
open scoped RealInnerProductSpace
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq I] in
lemma used_sum (A:Trace I E) (used:∀i,∃k<A.length,A.event k=i):
    (∑i,A.dose i)≤progress A A.length:=by
  classical
  choose t ht eq using used
  have inj:Function.Injective t:=fun i j h=>(eq i).symm.trans ((congrArg A.event h).trans (eq j))
  let S:=Finset.univ.image t
  have sub:S⊆Finset.range A.length:=by intro k hk;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hk;exact Finset.mem_range.mpr (ht i)
  rw [total A le_rfl]
  calc
    _ = ∑i,A.dose (A.event (t i)):=by simp only [eq]
    _ = ∑k∈S,A.dose (A.event k):=by rw [Finset.sum_image (fun i _ j _ h=>inj h)]
    _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>(A.positive _).le)

omit [Fintype I] [DecidableEq I] in
lemma length_le (A:Trace I E) (big:∀i,1≤A.dose i):
    (A.length:ℝ)≤progress A A.length:=by
  rw [total A le_rfl]
  simpa using Finset.sum_le_sum (s:=Finset.range A.length) (fun i _=>big (A.event i))

structure Population (a:I→ℝ) (n:ℕ) (B:ℝ) where
  m : I→ℕ
  k : ℕ
  total : k+(∑i,m i)+2=n
  positive : ∀i,0<m i
  room : (∑i,(m i:ℝ))+2≤(k:ℝ)/64
  half : (n:ℝ)/2≤k
  below : k≤n
  response : ∀i,B*(m i:ℝ)*Real.sigmoid (-odds B (a i))=a i

omit [DecidableEq I] in
lemma allocate (a:I→ℝ) (n:ℕ) {B:ℝ} (bp:0<B) (ap:∀i,0<a i)
    (labels:256*((Fintype.card I:ℝ)+2)≤n) (fund:512*(∑i,a i)≤B*n) :
    Nonempty (Population a n B):=by
  let m i:=copies B (a i)
  have sum:=count a bp (fun i=>(ap i).le)
  let L:=(∑i,m i)+2
  have bank:(L:ℝ)≤(n:ℝ)/128:=by
    have money:2*(∑i,a i)/B≤(n:ℝ)/256:=by rw [div_le_iff₀ bp];linarith only [fund,mul_comm B (n:ℝ)]
    change (∑i,(m i:ℝ))≤_ at sum
    dsimp only [L];push_cast;linarith only [sum,money,labels]
  have small:L≤n:=by exact_mod_cast (bank.trans (by linarith only [Nat.cast_nonneg n (α:=ℝ)] : (n:ℝ)/128≤n))
  let k:=n-L
  have add:k+L=n:=Nat.sub_add_cancel small
  have tot:(k:ℝ)+(L:ℝ)=n:=by exact_mod_cast add
  have room:(∑i,(m i:ℝ))+2≤(k:ℝ)/64:=by
    have eq:(L:ℝ)=(∑i,(m i:ℝ))+2:=by simp [L]
    linarith only [eq,tot,bank,Nat.cast_nonneg n (α:=ℝ)]
  refine ⟨⟨m,k,by simpa only [L,←Nat.add_assoc] using add,?_,room,by linarith only [tot,bank,Nat.cast_nonneg n (α:=ℝ)],Nat.sub_le ..,fun i=>response bp (ap i)⟩⟩
  intro i
  have pos:0<(m i:ℝ):=(show 0<2*a i/B by have :=ap i; positivity).trans_le (Nat.le_ceil _)
  exact Nat.cast_pos.mp pos

lemma thermal {P G v:ℝ} (p16:16≤P) (lam:1≤v) (g:8*Real.log P≤G) {T q:ℝ}
    (small:T+1≤P) (q0:0≤q) (cap:q≤v*P):
    256*(T+1)*(q*Real.exp (-(v*G)))≤1:=by
  have pp:0<P:=by linarith only [p16]
  have one:1≤G:=by
    have lg:=Real.log_le_log (by norm_num:(0:ℝ)<2) (by linarith only [p16]:2≤P)
    linarith only [g,lg,Real.log_two_gt_d9]
  have lp:=zero_lt_one.trans_le lam
  have logl:=Real.log_le_sub_one_of_pos lp
  have pay:Real.log v+8*Real.log P≤v*G:=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr lam) (sub_nonneg.mpr one),logl,g]
  have exp:=Real.exp_le_exp.mpr pay
  rw [Real.exp_add,Real.exp_log lp,show 8*Real.log P=Real.log (P^8) by rw [Real.log_pow];norm_num,Real.exp_log (pow_pos pp _)] at exp
  rw [Real.exp_neg,←div_eq_mul_inv,←mul_div_assoc,div_le_one (Real.exp_pos _)]
  apply le_trans _ exp
  have sq:256≤P^2:=by nlinarith only [pow_le_pow_left₀ (by norm_num:(0:ℝ)≤16) p16 2]
  have big:256*P^2≤P^8:=by
    have p4:=pow_le_pow_right₀ (by linarith only [p16]:1≤P) (by decide:4≤8)
    nlinarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg P),p4]
  have both:=mul_le_mul small cap q0 pp.le
  nlinarith only [both,mul_le_mul_of_nonneg_left big lp.le]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarInteger

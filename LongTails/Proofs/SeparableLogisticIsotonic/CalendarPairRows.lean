import LongTails.Proofs.SeparableLogisticIsotonic.CalendarShape
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
noncomputable section
open CalendarProduct LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {I J E F:Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (A:Trace I E) (B:Trace J F) {V w K l u r:ℝ} (a:Shape A V w K l u) (b:Shape B V w K l u)
local notation "S" => progress A A.length
local notation "G" => (1/K^6)
local notation "L" => (64*r*S)
include a b in
omit [DecidableEq J] in
lemma uses : ∀i:I⊕J,∃ k:ℕ,k<(A.length+1)*B.length ∧ event A B k=i:=by
  intro i
  cases i with
  | inl i=>
    obtain ⟨k,hk,eq⟩:=a.used i
    have before:k<(A.length+1)*B.length:=by
      have one:1≤B.length:=B.nonempty
      have mul:=Nat.mul_le_mul_left (A.length+1) one
      simpa only [Nat.mul_one] using (show k<(A.length+1)*1 by simpa using Nat.lt_succ_of_lt hk).trans_le mul
    refine ⟨k,before,?_⟩
    simp [event,Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hk),hk,eq]
  | inr j=>
    obtain ⟨k,hk,eq⟩:=b.used j
    let T:=A.length+1
    have before:A.length+T*k<T*B.length:=by
      have endb:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt hk)
      rw [Nat.mul_succ] at endb; omega
    refine ⟨_,before,?_⟩
    have rem: A.length<T:=Nat.lt_succ_self _
    simp [event,←show T=A.length+1 from rfl,Nat.mod_eq_of_lt rem,Nat.div_eq_of_lt rem,T,Nat.add_mul_div_left _ _ (Nat.zero_lt_succ _),eq]

include a b in
lemma macroBounds (k64:64≤K) (r1:1≤r) (w1:1≤w) (u1:u≤1) (j:J):
    let p:=L*B.dose j
    let s:=pitch B G j
    let q:=mass A.axis (A.pos A.length) p s
    p≤2*q ∧ q≤2*p ∧ r*(p-q)≤p/4 ∧ r*(|s| * ‖A.axis‖+‖A.pos A.length‖)≤p/4 :=by
  intro p s q
  have kp:0<K:=by linarith only [k64]
  have k1:1≤K:=by linarith only [k64]
  have s1:=w1.trans a.lower
  have sp:=zero_lt_one.trans_le s1
  have rp:=zero_lt_one.trans_le r1
  have m : s=0 ∨ s=G:=by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using pitch_mem B G j
  have gp:0<G:=by positivity
  have sr:0≤s ∧ s≤G:=by
    rcases m with e|e
    · rw [e];exact ⟨le_rfl,gp.le⟩
    · rw [e];exact ⟨gp.le,le_rfl⟩
  have v:0<L:=by positivity
  have pp:0<p:=mul_pos v (B.positive j)
  have major:L≤p:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left (b.minDose j) v.le
  have enough:S≤r*S:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right r1 sp.le
  have gg:G*K≤1:=by
    calc
      _ ≤ (1/K)*K:=by apply mul_le_mul_of_nonneg_right _ kp.le;exact one_div_le_one_div_of_le kp (by simpa only [pow_one] using pow_le_pow_right₀ k1 (by decide:1≤6))
      _ = 1:=one_div_mul_cancel kp.ne'
  have sax:s*‖A.axis‖^2≤1:=(mul_le_mul sr.2 a.price (sq_nonneg _) gp.le).trans gg
  have nA:‖A.axis‖≤K:=by
    nlinarith only [a.price,k1,norm_nonneg A.axis,mul_nonneg (sub_nonneg.mpr k1) kp.le]
  have sm:s*‖A.axis‖≤1:=(mul_le_mul sr.2 nA (norm_nonneg _) gp.le).trans gg
  have asq:⟪A.axis,A.pos A.length⟫=S:=real_inner_comm ..
  have eq:q=p+s*‖A.axis‖^2-S:=by rw [show q=mass _ _ p s from rfl,mass,asq,real_inner_self_eq_norm_sq]
  have no:0≤s*‖A.axis‖^2:=mul_nonneg sr.1 (sq_nonneg _)
  refine ⟨by nlinarith only [eq,major,enough,no,sp],by linarith only [eq,sax,s1,pp],?_,?_⟩
  · have diff:p-q≤S:=by linarith only [eq,no]
    nlinarith only [mul_le_mul_of_nonneg_left diff rp.le,major,mul_nonneg rp.le sp.le]
  · rw [abs_of_nonneg sr.1]
    have hn:‖A.pos A.length‖≤S:=normPos A (fun i=>(a.norm i).2.trans u1) le_rfl
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add sm hn) rp.le,mul_le_mul_of_nonneg_left s1 rp.le,major,mul_nonneg rp.le sp.le]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace

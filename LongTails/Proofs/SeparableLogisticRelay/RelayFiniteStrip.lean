import LongTails.Proofs.SeparableLogisticRelay.RelayGenericBranch
namespace LogisticUniformRelay
open Real Set LongTails.Proofs.SeparableLogisticPlanarShooting
lemma finite_strip {K:ℕ} {ok:ℝ→Prop} (X:ℕ→ℝ→ℝ) (c:∀i,Continuous (X i)) (r:ℕ→ℝ)
    (rp:∀i,0<r i) (init:span (fun e=>(X 0 e+r 0)/(2*r 0)) ok)
    (flip:∀i<K,∀e,ok e→(∀ j < i,|X j e|≤r j)→
      (X i e= -(r i) → r (i+1)≤X (i+1) e) ∧ (X i e=r i→X (i+1) e≤ -(r (i+1)))):
    span (fun e=>(X K e+r K)/(2*r K)) (fun e=>ok e ∧ ∀ j < K,|X j e|≤r j):=by
  have all (i:ℕ) (hi:i≤K):span (fun e=>(X i e+r i)/(2*r i)) (fun e=>ok e ∧ ∀ j < i,|X j e|≤r j):=by
    induction i with
    | zero=>simpa using init
    | succ i ih=>
      have h:i<K:=by omega
      have pi:0<2*r i:=mul_pos (by norm_num) (rp i)
      have pn:0<2*r (i+1):=mul_pos (by norm_num) (rp _)
      apply transfer (ih h.le) (((c _).add continuous_const).div_const _)
      · intro x w z
        refine ⟨w.1,fun j jh=>?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ jh) with pre|rfl
        · exact w.2 j pre
        · exact abs_le.mpr ⟨by linarith only [(le_div_iff₀ pi).mp z.1],by linarith only [(div_le_iff₀ pi).mp z.2]⟩
      · right;intro x w;obtain ⟨lo,hi⟩:=flip i h x w.1 w.2
        constructor
        · intro z;apply (le_div_iff₀ pn).mpr
          have eq:X i x= -(r i):=by linarith only [(div_eq_iff pi.ne').mp z]
          change 1*(2*r (i+1))≤X (i+1) x+r (i+1)
          linarith only [lo eq]
        · intro z;apply (div_le_iff₀ pn).mpr
          have eq:X i x=r i:=by linarith only [(div_eq_iff pi.ne').mp z]
          change X (i+1) x+r (i+1)≤0*(2*r (i+1))
          linarith only [hi eq]
  exact all K le_rfl
end LogisticUniformRelay

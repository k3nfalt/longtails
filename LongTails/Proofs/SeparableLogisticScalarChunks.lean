import LongTails.Proofs.SeparableLogisticScalarTails

namespace LongTails.Proofs.SeparableLogisticScalarChunks

open SeparableLogisticScalarTails

def mass (a:ℕ→ℝ) (s e:ℕ) := ∑i∈Finset.Ico s e,a i

def Valid (a:ℕ→ℝ) (N:ℕ) (b:ℝ) (s e:ℕ) :=
  s < e ∧ e ≤ N ∧ ((e=s+1 ∧ 256*b < a s) ∨
    ((∀i∈Finset.Ico s e,a i ≤ 256*b) ∧ mass a s e ≤ 1280*b ∧
      (1024*b ≤ mass a s e ∨ e=N ∨ 256*b < a e)))

lemma first (a:ℕ→ℝ) (N:ℕ) {b:ℝ} (bp:0 < b) (s:ℕ) (sn:s < N) :
    ∃e,Valid a N b s e := by
  classical
  by_cases large:256*b < a s
  · exact ⟨s+1,by unfold Valid;exact ⟨by omega,by omega,Or.inl ⟨rfl,large⟩⟩⟩
  have existsE:∃e:ℕ,s < e ∧ (e=N ∨ 256*b < a e ∨ 1024*b ≤ mass a s e):=⟨N,sn,Or.inl rfl⟩
  let e:=Nat.find existsE
  have ended:s < e ∧ (e=N ∨ 256*b < a e ∨ 1024*b ≤ mass a s e):=Nat.find_spec existsE
  have en:e ≤ N:=Nat.find_min' existsE ⟨sn,Or.inl rfl⟩
  have before (i) (si:s < i) (ie:i < e):a i ≤ 256*b ∧ mass a s i < 1024*b := by
    have h:=Nat.find_min existsE (m:=i) ie
    constructor
    · by_contra! g;exact h ⟨si,Or.inr (Or.inl g)⟩
    · by_contra! g;exact h ⟨si,Or.inr (Or.inr g)⟩
  have low i (hi:i∈Finset.Ico s e):a i ≤ 256*b := by
    obtain ⟨lo,lt⟩:=Finset.mem_Ico.mp hi
    by_cases h:s=i
    · simpa [←h] using le_of_not_gt large
    · exact (before i (by omega) lt).1
  have es:s ≤ e-1:=by omega
  have el:e-1 < e:=by omega
  have prev:mass a s (e-1) < 1024*b := by
    rcases eq_or_lt_of_le es with eq|lt
    · rw [←eq,mass,Finset.Ico_self,Finset.sum_empty];positivity
    · exact (before (e-1) lt el).2
  have grow:mass a s e=mass a s (e-1)+a (e-1) := by
    have h:=Finset.sum_Ico_succ_top (f:=a) es
    simpa [mass,show e-1+1=e by omega] using h
  exact ⟨e,ended.1,en,Or.inr ⟨low,by linarith only [grow,prev,low (e-1) (Finset.mem_Ico.mpr ⟨es,el⟩)],by tauto⟩⟩

structure Partition (a:ℕ→ℝ) (N:ℕ) (b:ℝ) where
  stop : ℕ→ℕ
  length : ℕ
  zero : stop 0=0
  last : stop length=N
  inc : StrictMono stop
  valid : ∀j < length,Valid a N b (stop j) (stop (j+1))

noncomputable def construct (a:ℕ→ℝ) (N:ℕ) {b:ℝ} (bp:0 < b) : Partition a N b := by
  classical
  let next:=fun s=>if h:s < N then Classical.choose (first a N bp s h) else s+1
  let f:ℕ→ℕ:=Nat.rec (motive:=fun _=>ℕ) 0 (fun _ s=>next s)
  have step j:f (j+1)=next (f j):=rfl
  have ok s (sn:s < N):Valid a N b s (next s) := by simpa [next,sn] using Classical.choose_spec (first a N bp s sn)
  have inc:StrictMono f:=strictMono_nat_of_lt_succ (fun j=>by rw [step];by_cases h:f j < N
                                                              · exact (ok _ h).1
                                                              · simp [next,h])
  have zero:f 0=0:=rfl
  have ready:∃j:ℕ,f j=N := by
    by_contra! never
    have below (j:ℕ):f j<N := by
      induction j with
      | zero=>have nz:=never 0;rw [zero] at nz ⊢;omega
      | succ j ih=>
        have h:f (j+1)≤N:=(step j).symm ▸ (ok (f j) ih).2.1
        exact lt_of_le_of_ne h (never (j+1))
    exact (Nat.not_lt_of_ge (inc.id_le N)) (below N)
  let n:=Classical.choose ready
  have endAt:f n=N:=Classical.choose_spec ready
  refine ⟨f,n,zero,endAt,inc,fun j jn=>?_⟩
  rw [step]
  exact ok _ ((inc jn).trans_eq endAt)

lemma owner (a:ℕ→ℝ) {N i:ℕ} {b:ℝ} (Q:Partition a N b) (hi:i < N) :
    ∃j < Q.length,Q.stop j ≤ i ∧ i < Q.stop (j+1) := by
  have ex:∃k,i < Q.stop k:=⟨Q.length,(by simpa only [Q.last] using hi)⟩
  let k:ℕ:=Nat.find (p:=fun j:ℕ=>i < Q.stop j) ex
  have top:i < Q.stop k:=Nat.find_spec ex
  have kl:k ≤ Q.length:=Nat.find_min' ex ((by simpa only [Q.last] using hi))
  have kp:0 < k:=by
    by_contra! h
    have eq:k=0:=by omega
    have top2:i < Q.stop 0:=eq ▸ top
    rw [Q.zero] at top2
    omega
  have back:k-1+1=k:=by omega
  exact ⟨k-1,by omega,Nat.le_of_not_gt (Nat.find_min ex (m:=k-1) (by omega)),back ▸ top⟩

lemma classify (a:ℕ→ℝ) {N:ℕ} {b:ℝ} (bp:0 < b) (an:∀i < N,0 ≤ a i) (Q:Partition a N b) {i t j:ℕ}
    (jl:j < Q.length) (own:i∈Finset.Ico (Q.stop j) (Q.stop (j+1))) (it:i < t) (tN:t ≤ N)
    (raw:b ≤ a i ∧ a i < 2*b) :
    (1024*b ≤ mass a (Q.stop j) (Q.stop (j+1)) ∧ Q.stop (j+1) ≤ t ∧ ∀k∈Finset.Ico (Q.stop j) (Q.stop (j+1)),a k ≤ 256*b) ∨
    i∈tail a t b ∨ ∃e < t,256*b < a e ∧ i∈tail a e b := by
  obtain ⟨_,en,case⟩:=Q.valid j jl
  obtain ⟨si,ie⟩:=Finset.mem_Ico.mp own
  rcases case with ⟨eq,big⟩|⟨bound,short,last⟩
  · have id:i=Q.stop j:=by omega
    rw [←id] at big;linarith only [big,raw.2,bp]
  · have membership (u) (iu:i < u) (ue:u ≤ Q.stop (j+1)):i∈tail a u b := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr iu,raw.1,raw.2,?_⟩
      have sub:Finset.Ico i u⊆Finset.Ico (Q.stop j) (Q.stop (j+1)):=Finset.Ico_subset_Ico si ue
      have adj:=Finset.sum_le_sum_of_subset_of_nonneg (f:=a) sub (fun z hz _=>an _ ((Finset.mem_Ico.mp hz).2.trans_le en))
      change mass a i u ≤ 1536*b
      change mass a i u ≤ mass a (Q.stop j) (Q.stop (j+1)) at adj
      linarith only [adj,short,bp]
    by_cases te:t ≤ Q.stop (j+1)
    · exact Or.inr (Or.inl (membership _ it te))
    · rcases last with big|endN|barrier
      · exact Or.inl ⟨big,by omega,bound⟩
      · omega
      · exact Or.inr (Or.inr ⟨Q.stop (j+1),by omega,barrier,membership _ ie le_rfl⟩)

end LongTails.Proofs.SeparableLogisticScalarChunks

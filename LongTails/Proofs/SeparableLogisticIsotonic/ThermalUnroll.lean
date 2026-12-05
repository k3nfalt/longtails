import LongTails.Proofs.SeparableLogisticIsotonic.ThermalDataset
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic

def mean (q : ℕ→ℝ) (n : ℕ) := (∑i∈Finset.range n,q i)/(n:ℝ)

lemma mean_le {a : ℝ} {q : ℕ→ℝ} {n : ℕ} (np : 0<n) (b : ∀i<n,q i≤a) : mean q n≤a:=by
  dsimp only [mean];apply (div_le_iff₀ (by exact_mod_cast np)).mpr
  have z:=Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>b i (Finset.mem_range.mp hi))
  simpa [mul_comm] using z

lemma le_mean {a : ℝ} {q : ℕ→ℝ} {n : ℕ} (np : 0<n) (b : ∀i<n,a≤q i) : a≤mean q n:=by
  dsimp only [mean];apply (le_div_iff₀ (by exact_mod_cast np)).mpr
  have z:=Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>b i (Finset.mem_range.mp hi))
  simpa [mul_comm] using z

lemma jensen (q : ℕ→ℝ) (n : ℕ) (np : 0<n) (a : ℝ) :
    (∑i∈Finset.range n,contact (a*q i))≤n*contact (a*mean q n) :=by
  let z:=mean q n
  have zm : z*(n:ℝ)=∑i∈Finset.range n,q i:=div_mul_cancel₀ _ (by exact_mod_cast np.ne')
  let R:=Finset.range n
  have nn : 0≤∑i∈R,(a*q i-a*z)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have eq i : contact (a*q i)+(a*q i-a*z)^2=contact (a*z)+(2*a-2*a^2*z)*(q i-z):=by unfold contact;ring
  have all:=Finset.sum_congr (s₁:=R) rfl (fun i _=>eq i)
  simp_rw [Finset.sum_add_distrib] at all
  rw [←Finset.mul_sum,Finset.sum_sub_distrib] at all
  simp only [R,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←zm] at all
  have id : (∑i∈Finset.range n,q i)-(n:ℝ)*z=0:=by rw [←zm];ring
  change _≤n*contact (a*z);dsimp only [R] at nn
  linarith only [all,nn,show (2*a-2*a^2*z)*(z*(n:ℝ)-(n:ℝ)*z)=0 by ring]

lemma unroll (k : ℕ→ℕ) (w : ℕ→ℝ) (J : ℕ) {C : ℝ}
    (cert : ∀l≤J,∀v : ℕ→ℝ,(∀j,0<v j) → Monotone v →
      ∑j∈Finset.range l,k j*contact (w j*v j) ≤ C)
    (l : ℕ) (lJ : l<J) (r : ℕ→ℕ) (positive : ∀j,0<r j) (past : ∀j<l,r j=k j) (last : r l≤k l)
    (v : ℕ→ℕ→ℝ) (pos : ∀j,∀i<r j,0<v j i)
    (order : ∀j j',j<j'→∀i<r j,∀i'<r j',v j i≤v j' i') :
    (∑j∈Finset.range (l+1),∑i∈Finset.range (r j),contact (w j*v j i))≤C :=by
  let u j:=mean (v j) (r j)
  have up j : 0<u j:=div_pos (Finset.sum_pos (fun i hi=>pos j i (Finset.mem_range.mp hi))
    ⟨0,Finset.mem_range.mpr (positive j)⟩) (by exact_mod_cast positive j)
  have mon : Monotone u:=by
    intro i j ij;rcases eq_or_lt_of_le ij with eq|lt
    · rw [eq]
    · apply mean_le (positive i);intro a ai;apply le_mean (positive j);exact order i j lt a ai
  have init:=cert l lJ.le u up mon
  have endp:=cert (l+1) lJ u up mon
  rw [Finset.sum_range_succ] at endp
  apply (Finset.sum_le_sum (s:=Finset.range (l+1)) (fun j _=>jensen (v j) _ (positive j) _)).trans
  change (∑j∈Finset.range (l+1),(r j:ℝ)*contact (w j*u j))≤C
  rw [Finset.sum_range_succ]
  have eq : (∑j∈Finset.range l,(r j:ℝ)*contact (w j*u j)) =
      ∑j∈Finset.range l,(k j:ℝ)*contact (w j*u j):=by
    apply Finset.sum_congr rfl;intro j hj;rw [past j (Finset.mem_range.mp hj)]
  rw [eq]
  by_cases nn : 0≤contact (w l*u l)
  · linarith only [endp,mul_le_mul_of_nonneg_right (by exact_mod_cast last : (r l:ℝ)≤(k l:ℝ)) nn]
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge nn))).trans init
end
end LogisticRenewal.Thermal

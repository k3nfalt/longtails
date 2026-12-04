import LongTails.Proofs.SeparableLogisticIsotonic.ThermalReadout
namespace LogisticRenewal.Thermal
noncomputable section

def owner (u : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | i+1 => let j:=owner u i; if u (j+1)≤ i+1 then j+1 else j

lemma owner_succ (u : ℕ→ℕ) (i : ℕ) :
    owner u i≤owner u (i+1) ∧ owner u (i+1)≤owner u i+1 :=by
  simp only [owner];split <;> omega

lemma owner_slot (u : ℕ→ℕ) (z : u 0=0) (inc : StrictMono u) (i : ℕ) :
    u (owner u i)≤ i ∧ i<u (owner u i+1) :=by
  induction i with
  | zero => change u 0≤0 ∧ 0<u 1;exact ⟨z.le,z ▸ inc (by decide : 0<1)⟩
  | succ i ih =>
    simp only [owner];split
    · rename_i h;exact ⟨h,by have p : u (owner u i+1)<u (owner u i+1+1):=inc (Nat.lt_succ_self _);omega⟩
    · rename_i h;omega

lemma owner_at (u : ℕ→ℕ) (z : u 0=0) (inc : StrictMono u) {i j : ℕ}
    (lo : u j≤ i) (hi : i<u (j+1)) : owner u i=j :=by
  have h:=owner_slot u z inc i
  by_contra n
  obtain a|a:=lt_or_gt_of_ne n
  · have h':=inc.monotone (show owner u i+1≤j by omega);omega
  · have h':=inc.monotone (show j+1≤owner u i by omega);omega

lemma cell_slot (u : ℕ→ℕ) (z : u 0=0) (inc : StrictMono u) {J j : ℕ} (jJ : j<J) :
    cells (u J) (owner u) j = Finset.Ico (u j) (u (j+1)) :=by
  ext i;change i∈(Finset.range (u J)).filter _ ↔ _
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
  constructor
  · rintro ⟨_,eq⟩;exact eq ▸ owner_slot u z inc i
  · rintro ⟨lo,hi⟩
    exact ⟨hi.trans_le (inc.monotone jJ),owner_at u z inc lo hi⟩

open scoped RealInnerProductSpace

lemma output {ι E : Type*} (x : ι→E) [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (unit : ∀i,‖x i‖≤1) (z : E) (margin : ∀i,1≤ ⟪z,x i⟫)
    {B b : ℝ} (bp : 0<B) (bl : 65536≤b) (J : ℕ) (u : ℕ→ℕ)
    (start : u 0=0) (step : ∀j,u j+65536≤u (j+1))
    (low : ∀i<u J,1/16 ≤ B*LogisticRenewal.Information.m x B i) (high : ∀i<u J,2*(B*LogisticRenewal.Information.m x B i)≤b)
    (good : ∀j<J,LogisticRenewal.Information.O x B (u j) ≤ 2*LogisticRenewal.Information.m x B (u j)) :
    ∃k : ℕ→ℕ, ∃s : ℕ→ℝ, (∀j<J,0<k j) ∧ (∀j,8≤s j ∧ s j≤2*b) ∧
    (∑i∈Finset.range (u J),B*LogisticRenewal.Information.m x B i)=∑j∈Finset.range J,k j*s j ∧
    (∀h : ℕ→ℝ,(∀j,0<h j) → Antitone h →
      ∑j∈Finset.range J,k j*LogisticRenewal.Isotonic.contact (warp (s j)/warp (h j)) ≤ ‖z‖^2) :=by
  have inc : StrictMono u:=strictMono_nat_of_lt_succ (fun j=>by have h:=step j;omega)
  have under i (lt : i<u J) : owner u i<J:=by
    have h:=owner_slot u start inc i
    exact lt_of_not_ge (fun n=>by have p:=inc.monotone n;omega)
  apply readout x unit z margin bp bl (u J) J (owner u) (owner_succ u) rfl under _ low high
  · intro i lt h;apply (show u (owner u i)=i from ?_) ▸ good _ (under i lt)
    obtain rfl|p:=h
    · exact start
    · cases i with
      | zero => simp at p
      | succ i =>
        have q:=owner_slot u start inc i
        have r:=owner_slot u start inc (i+1)
        simp only [Nat.succ_sub_one] at p
        have bound:=inc.monotone (show owner u i+1≤owner u (i+1) by omega);omega
  · intro j jl;rw [cell_slot u start inc jl,Nat.card_Ico];have h:=step j;omega
end
end LogisticRenewal.Thermal

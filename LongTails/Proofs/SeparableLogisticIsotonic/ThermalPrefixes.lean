import LongTails.Proofs.SeparableLogisticIsotonic.ThermalCalendar
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Information
open scoped RealInnerProductSpace

theorem prefixes {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ι→E) (unit : ∀i,‖x i‖≤1) (z : E) (margin : ∀i,1≤⟪z,x i⟫)
    {B b : ℝ} (bp : 0<B) (bl : 65536≤b) (J : ℕ) (u : ℕ→ℕ)
    (start : u 0=0) (step : ∀j,u j+65536≤u (j+1))
    (low : ∀i<u J,1/16 ≤ B*m x B i) (high : ∀i<u J,2*(B*m x B i)≤b)
    (good : ∀j<J,O x B (u j)≤2*m x B (u j)) :
    ∃k : ℕ→ℕ, ∃s : ℕ→ℝ, (∀j,0<k j ∧ 8≤s j ∧ s j≤2*b) ∧
    (∀j<J, (∑i∈Finset.Ico (u j) (u (j+1)),B*m x B i)=k j*s j) ∧
    (∀l≤J,∀h : ℕ→ℝ,(∀j,0<h j) → Antitone h →
      ∑j∈Finset.range l,k j*contact (warp (s j)/warp (h j)) ≤ ‖z‖^2) :=by
  classical
  have inc : StrictMono u:=strictMono_nat_of_lt_succ (fun j=>by have p:=step j;omega)
  let f j:=Finset.Ico (u j) (u (j+1))
  have specs j : ∃k : ℕ,∃s : ℝ, 0<k ∧ 8≤s ∧ s≤2*b ∧ (j<J→
    (∀i∈f j,B*m x B i≤s) ∧ (∑i∈f j,B*m x B i)=k*s ∧
    ∀h,0<h→k*contact (warp s/warp h)≤∑i∈f j, fee (B*m x B i) h) :=by
    by_cases inside : j<J
    · have stay i (m : i∈f j) : i<u J:=(Finset.mem_Ico.mp m).2.trans_le (inc.monotone inside)
      have size : 65536≤(f j).card:=by dsimp only [f];rw [Nat.card_Ico];have q:=step j;omega
      obtain ⟨k,s,kp,sl,su,sa,p,c⟩:=cell_proxy (fun i=>B*m x B i) bl (f j) size
        (fun i m=>low i (stay i m)) (fun i m=>high i (stay i m))
      exact ⟨k,s,kp,sl,su,fun _=>⟨sa,p,c⟩⟩
    · exact ⟨1,8,by decide,le_rfl,by linarith,fun jJ=>False.elim (inside jJ)⟩
  choose k s kp sl su hspec using specs
  refine ⟨k,s,fun j=>⟨kp j,sl j,su j⟩,fun j jJ=>(hspec j jJ).2.1,?_⟩
  intro l le h hp hm
  have inside i (il : i<u l) : owner u i<l:=by
    have q:=owner_slot u start inc i
    exact lt_of_not_ge (fun n=>by have p:=inc.monotone n;omega)
  apply macro_fee x unit z margin bp (u l) l (owner u) s (fun j=>(k j:ℝ)) h (owner_succ u) rfl inside sl (fun j=>Nat.cast_nonneg _) hp hm
  · intro i il jump
    let j:=owner u i
    have jl : j<l:=inside i il
    have jJ:=jl.trans_le le
    have q:=owner_slot u start inc i
    have smax:=(hspec j jJ).1 i (Finset.mem_Ico.mpr q)
    have anchor : u j=i:=by
      obtain rfl|p:=jump
      · exact start
      · cases i with
        | zero => simp at p
        | succ i =>
          have qi:=owner_slot u start inc i
          simp only [Nat.succ_sub_one] at p
          have bound:=inc.monotone (show owner u i+1≤owner u (i+1) by omega);dsimp only [j];omega
    have at_i:=good j jJ;rw [anchor] at at_i
    change B*O x B i≤2*s j;linarith only [mul_le_mul_of_nonneg_left at_i bp.le,smax]
  · intro j jl t tp
    change _ ≤ ∑i∈cells (u l) (owner u) j,fee (B*m x B i) t
    rw [cell_slot u start inc jl]; exact (hspec j (jl.trans_le le)).2.2 t tp
end
end LogisticRenewal.Thermal

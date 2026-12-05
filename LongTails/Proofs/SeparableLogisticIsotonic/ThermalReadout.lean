import LongTails.Proofs.SeparableLogisticIsotonic.ThermalProxy
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Information
open scoped RealInnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]

def cells (N : ℕ) (g : ℕ→ℕ) (j : ℕ) := (Finset.range N).filter (fun i=>g i=j)

lemma cell_proxy (a : ℕ→ℝ) {b : ℝ} (bl : 65536≤b) (f : Finset ℕ)
    (size : 65536≤f.card) (lo : ∀i∈f,1/16≤a i) (hi : ∀i∈f,2*a i≤b) :
    ∃ k : ℕ, ∃s : ℝ, 0<k ∧ 8≤s ∧ s≤2*b ∧ (∀i∈f,a i≤s) ∧
    (∑i∈f,a i)=k*s ∧ ∀h,0<h → k*contact (warp s/warp h) ≤ ∑i∈f,fee (a i) h := by
  classical
  let : Nonempty (↑f : Type) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega))
  obtain ⟨k,s,kp,sp,su,sa,m,c⟩:=proxy (fun i:f=>a i) (fun i=>lo i i.property)
    (by simpa using size) bl (fun i=>hi i i.property)
  refine ⟨k,s,kp,sp,su,fun i hi=>sa ⟨i,hi⟩,?_,?_⟩
  · simpa [Finset.sum_attach] using m
  · intro h hp;convert c h hp using 1
    exact (Finset.sum_attach f (fun i=>fee (a i) h)).symm

theorem readout (x : ι→E) (unit : ∀i,‖x i‖≤1) (z : E) (margin : ∀i,1≤⟪z,x i⟫)
    {B b : ℝ} (bp : 0<B) (bl : 65536≤b) (N J : ℕ) (g : ℕ→ℕ)
    (interval : ∀i,g i≤g (i+1) ∧ g (i+1)≤g i+1) (initial : g 0=0)
    (under : ∀i<N,g i<J) (full : ∀ j<J, 65536 ≤ (cells N g j).card)
    (low : ∀i<N,1/16 ≤ B*m x B i) (high : ∀i<N,2*(B*m x B i)≤b)
    (good : ∀i<N,i=0 ∨ g (i-1)<g i → O x B i ≤ 2*m x B i) :
    ∃k : ℕ→ℕ, ∃s : ℕ→ℝ, (∀j<J,0<k j) ∧ (∀j,8≤s j ∧ s j≤2*b) ∧
    (∑i∈Finset.range N,B*m x B i)=∑j∈Finset.range J,k j*s j ∧
    (∀h : ℕ→ℝ,(∀j,0<h j) → Antitone h →
      ∑j∈Finset.range J,k j*contact (warp (s j)/warp (h j)) ≤ ‖z‖^2) := by
  classical
  have group (j) : ∃k : ℕ, ∃s : ℝ, 0<k ∧ 8≤s ∧ s≤2*b ∧ (j<J →
      (∀i∈cells N g j,B*m x B i≤s) ∧ (∑i∈cells N g j,B*m x B i)=k*s ∧
       ∀h,0<h→k*contact (warp s/warp h) ≤ ∑i∈cells N g j, fee (B*m x B i) h) := by
    by_cases d : j<J
    · obtain ⟨k,s,count,sl,su,p,mass,charge⟩:=cell_proxy (fun i=>B*m x B i) bl _ (full j d)
        (fun i hi=>low i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
        (fun i hi=>high i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
      exact ⟨k,s,count,sl,su,fun _=>⟨p,mass,charge⟩⟩
    · exact ⟨1,8,by decide,le_rfl,by linarith,fun hj=>False.elim (d hj)⟩
  choose k s kp sl su lemmaGroup using group
  refine ⟨k,s,fun j _=>kp j,fun j=>⟨sl j,su j⟩,?_,?_⟩
  · rw [←Finset.sum_fiberwise_of_maps_to (g:=g) (t:=Finset.range J) (fun i hi=>Finset.mem_range.mpr (under i (Finset.mem_range.mp hi)))]
    apply Finset.sum_congr rfl;intro j hj;exact (lemmaGroup j (Finset.mem_range.mp hj)).2.1
  · intro h hp hm
    apply macro_fee x unit z margin bp N J g s (fun j=>(k j:ℝ)) h interval initial under sl (fun j=>Nat.cast_nonneg _) hp hm
    · intro i il jump;have le:=(lemmaGroup (g i) (under i il)).1 i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr il,rfl⟩)
      linarith only [mul_le_mul_of_nonneg_left (good i il jump) bp.le,le]
    · intro j jl;exact (lemmaGroup j jl).2.2
end
end LogisticRenewal.Thermal

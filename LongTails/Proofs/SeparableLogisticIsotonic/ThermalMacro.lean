import LongTails.Proofs.SeparableLogisticIsotonic.ThermalLocal
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Information
open scoped RealInnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]

def slope (h : ℕ→ℝ) : ℕ→ℝ
  | 0 => 0
  | i+1 => 1/h i

lemma rising (h : ℕ→ℝ) (p : ∀i,0<h i) (m : Antitone h) : Monotone (slope h) := by
  apply monotone_nat_of_le_succ;intro i;cases i with
  | zero => exact (one_div_pos.mpr (p 0)).le
  | succ i => exact one_div_le_one_div_of_le (p _) (m (Nat.le_succ i))

theorem macro_fee (x : ι→E) (unit : ∀i,‖x i‖≤1) (z : E) (margin : ∀i,1≤⟪z,x i⟫)
    {B : ℝ} (bp : 0<B) (N J : ℕ) (g : ℕ→ℕ) (s k h : ℕ→ℝ)
    (contiguous : ∀ i,g i≤g (i+1) ∧ g (i+1)≤g i+1) (initial : g 0=0)
    (under : ∀i<N,g i<J) (sp : ∀ j,8≤s j) (kp : ∀j,0≤k j) (hp : ∀j,0<h j) (down : Antitone h)
    (anchor : ∀ i<N,i=0 ∨ g (i-1)<g i → B*O x B i≤2*s (g i))
    (within : ∀ j<J,∀ t,0<t → k j*contact (warp (s j)/warp t)≤
      ∑i∈(Finset.range N).filter (fun i=>g i=j),fee (B*m x B i) t) :
    ∑j∈Finset.range J,k j*contact (warp (s j)/warp (h j)) ≤ ‖z‖^2 := by
  let H:=clipped s h
  have Hpos j : 0<H j := (hp j).trans_le (clip_mem s h down j).1
  have gmon : Monotone g := monotone_nat_of_le_succ (fun i=>(contiguous i).1)
  let u:=slope (fun i=>H (g i))
  have inc : Monotone u:=rising _ (fun _=>Hpos _) ((clip_down s h).comp_monotone gmon)
  have cond i (il : i<N) (jump : u i<u (i+1)) : B*O x B i*u (i+1)≤2:=by
    have moment : i=0 ∨ g (i-1)<g i := by
      cases i with
      | zero => exact Or.inl rfl
      | succ j =>
        right;change g j<g (j+1)
        apply lt_of_le_of_ne (contiguous j).1
        intro eq;change 1/H (g j)<1/H (g (j+1)) at jump;rw [eq] at jump;exact (lt_irrefl _) jump
    have sh : s (g i)≤H (g i):=by
      apply clip_jump
      rcases moment with eq|lt
      · subst i;exact Or.inl initial
      · right;cases i with
        | zero => omega
        | succ i =>
          change g i<g (i+1) at lt
          have adj:= (contiguous i).2
          have pred : g (i+1)-1=g i :=by omega
          rw [pred];change 1/H (g i)<1/H (g (i+1)) at jump
          exact (one_div_lt_one_div (Hpos _) (Hpos _)).mp jump
    change B*O x B i*(1/H (g i))≤2
    rw [←div_eq_mul_one_div,div_le_iff₀ (Hpos _)]
    linarith only [anchor i il moment,sh]
  have e:=actual x unit z margin bp N u rfl inc cond
  have cv : ∀ i<N,2*u (i+1)*(B*m x B i)-u (i+1)^2*((B*m x B i)^2+
      2*(B*m x B i)*(1+Real.log ((2/(B*m x B i))/u (i+1))))=fee (B*m x B i) (H (g i)) :=by
    intro i _;dsimp only [u,slope,fee];ring
  have pe : ∑i∈Finset.range N,fee (B*m x B i) (H (g i))≤‖z‖^2:=by
    convert e using 1
    exact Finset.sum_congr rfl fun i hi=>(cv i (Finset.mem_range.mp hi)).symm
  have atj j (jl : j<J) : k j * contact (warp (s j)/warp (h j)) ≤
      ∑i∈(Finset.range N).filter (fun i=>g i=j),fee (B*m x B i) (H (g i)) :=by
    calc
      _ ≤ k j * contact (warp (s j)/warp (H j)) := mul_le_mul_of_nonneg_left
        (clip_pay s h down (fun i=>by linarith only [sp i]) hp j) (kp j)
      _ ≤ _ := (within j jl (H j) (Hpos j)).trans_eq (Finset.sum_congr rfl (fun i hi=>by
        rw [(Finset.mem_filter.mp hi).2]))
  apply (Finset.sum_le_sum (s:=Finset.range J) (fun j hj=>atj j (Finset.mem_range.mp hj))).trans
  rw [Finset.sum_fiberwise_of_maps_to (fun i hi=>Finset.mem_range.mpr (under i (Finset.mem_range.mp hi)))]
  exact pe
end
end LogisticRenewal.Thermal

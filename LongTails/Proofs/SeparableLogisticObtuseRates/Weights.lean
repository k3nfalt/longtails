import LongTails.Proofs.SeparableLogisticObtuseRates.Dates
import LongTails.Proofs.SeparableLogisticMarked.Spectrum

namespace LongTails.Proofs.SeparableLogisticObtuseRates

section
open Real Matrix
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticMarked.ObtuseClock
namespace AdaptiveData
noncomputable section
variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [DecidableEq I]
structure Solver (x:I→E) (C:ℝ) (F:Finset I) (a:I→ℝ) : Prop where
  nn: ∀i,0≤a i
  zero: ∀ i ∉ F,a i=0
  cap: ∑i,a i≤C
  eq: ∀ j ∈ F,∑i,a i*⟪x j,x i⟫=1
lemma solver (x:I→E) (off:∀i j,i≠j→⟪x i,x j⟫≤0) (u:E) (un:‖u‖≤1)
    {g:ℝ} (gp:0<g) (hit:∀i,g≤⟪u,x i⟫) (F:Finset I):
    ∃a, Solver x (1/g^2) F a := by
  classical
  let v:=fun i:F=>x i
  let G:=gram ℝ v
  have fo (i j:F) (neq:i≠j) : G i j≤0 := by
    change ⟪x (i:I),x (j:I)⟫≤0
    exact off _ _ (fun eq=>neq (Subtype.ext eq))
  have ep:=marginEnergy v u un g gp.le (fun i=>hit i)
  have pd:=definite G (isHermitian_gram ..) fo g gp ep
  let one:F→ℝ:=fun _=>1
  let α:=G⁻¹ *ᵥ one
  have eq:G *ᵥ α=one:=by dsimp [α];rw [mulVec_mulVec,G.mul_nonsing_inv (isUnit_iff_ne_zero.mpr pd.det_pos.ne'),one_mulVec]
  have nn:=positiveSolve G pd fo α (fun i=>by rw [eq];exact zero_le_one)
  have tm:=inverseMargin G pd fo g gp ep
  have mass:(∑i,α i)≤1/g^2:=by simpa [energy,α,one,dotProduct] using tm
  let a:=fun i:I=> if h:i∈F then α ⟨i,h⟩ else 0
  have reindex (f:I→ℝ) : (∑i,a i*f i)=∑i:F, α i*f i:=by
    calc
      _ = ∑ i ∈ F,a i*f i := (Finset.sum_subset (Finset.subset_univ F) (fun j _ no=>by simp [a,no])).symm
      _ = ∑ i:F,a i*f i := (Finset.sum_coe_sort ..).symm
      _ = ∑ i:F,α i*f i := Finset.sum_congr rfl (fun i _=>by simp [a,i.2])
  refine ⟨a,fun i=>?_,fun i hi=>by simp [a,hi],?_,?_⟩
  · dsimp [a];split
    · exact nn _
    · rfl
  · simpa only [mul_one] using (reindex (fun _=>1)).le.trans (by simpa only [mul_one] using mass)
  · intro j jF
    rw [reindex]
    simpa [Matrix.mulVec,dotProduct,G,v,mul_comm,one] using congrFun eq (⟨j,jF⟩:F)
end
end AdaptiveData
end

section
open Real
open scoped RealInnerProductSpace
namespace AdaptiveData
noncomputable section
variable {I E:Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def levels (C:ℝ):ℕ := ⌊C⌋₊.log2+1
def scalarCharge (x:I→E) (a:Finset I→I→ℝ) (F:Finset I) (i:I): ℝ :=
  max 1 (a F i*‖x i‖^2)
omit [DecidableEq I] in
lemma family (x:I→E) (rad:∀i,‖x i‖≤1) (off:∀i j,i≠j→⟪x i,x j⟫≤0)
    {C:ℝ} (C1:1≤C) (a:Finset I→I→ℝ) (cert:∀F,Solver x C F (a F)) :
    ∃(z:Finset I→I→Fin (levels C))(cap δ:Fin (levels C)→ℝ),
      (∀F,Nonempty (At x C (z F) cap F)) ∧ (∀k,0<δ k) ∧ (∀k,δ k≤1/4) ∧
      (∀k,0≤cap k) ∧ (∑k,cap k*δ k)≤1/4 ∧
      ∀F i,2≤δ (z F i)*(16*(levels C:ℝ)*scalarCharge x a F i) := by
  classical
  let fee := scalarCharge x a
  have fe1 F i : 1≤fee F i := le_max_left ..
  have fit F i : fee F i≤C:=by
    apply max_le C1
    have en:= mul_le_of_le_one_right ((cert F).nn i) (pow_le_one₀ (n:=2) (norm_nonneg _) (rad i))
    exact en.trans ((Finset.single_le_sum (fun k _=>(cert F).nn k) (Finset.mem_univ i)).trans (cert F).cap)
  let z (F:Finset I) (i:I) : Fin (levels C) := ⟨⌊fee F i⌋₊.log2, Nat.lt_succ_of_le (by simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (Nat.floor_le_floor (fit F i)))⟩
  let cap (k:Fin (levels C)):ℝ := 2^(k.val+1)
  let δ (k:Fin (levels C)):ℝ := 1/(4*(levels C:ℝ)*cap k)
  have J:1≤(levels C:ℝ):=by exact_mod_cast (by unfold levels;omega : 1≤levels C)
  have cp k : 1≤cap k := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have capP k : 0<cap k:=zero_lt_one.trans_le (cp k)
  have jp:0<(levels C:ℝ):=zero_lt_one.trans_le J
  have bound F i : fee F i≤cap (z F i) ∧ cap (z F i)≤2*fee F i:=by
    let v:=⌊fee F i⌋₊
    have v1:1≤v:=(Nat.one_le_floor_iff _).mpr (fe1 F i)
    have vlo:2^v.log2≤v:=(Nat.le_log2 (by omega :v≠0)).mp le_rfl
    have vhi:v<2^(v.log2+1):=(Nat.log2_lt (by omega:v≠0)).mp (Nat.lt_succ_self _)
    have lo:(2:ℝ)^v.log2≤v:=by exact_mod_cast vlo
    have hi:(v:ℝ)+1≤(2:ℝ)^(v.log2+1):=by exact_mod_cast vhi
    have fl:(v:ℝ)≤fee F i:=Nat.floor_le ((fe1 F i).trans' zero_le_one)
    change fee F i≤(2:ℝ)^(v.log2+1) ∧ _≤2*fee F i
    exact ⟨(Nat.lt_floor_add_one _).le.trans hi,by change (2:ℝ)^(v.log2+1)≤_;rw [pow_succ];linarith only [lo,fl]⟩
  refine ⟨z,cap,δ,?_,(fun k=>by dsimp [δ];positivity),?_,(fun k=>(cp k).trans' zero_le_one),?_,?_⟩
  · intro F
    constructor
    let part:=fun k i=>if z F i=k then a F i else 0
    have sumP (f:I→ℝ) : (∑k,∑i,part k i*f i)=∑i,a F i*f i:=by
      rw [Finset.sum_comm];simp [part,ite_mul]
    refine ⟨part,fun j=>if j∈F then 0 else 1+C,fun k i=>by dsimp [part];split<;>simp [(cert F).nn],?_,?_,?_,?_,?_,?_⟩
    · intro k i hi
      by_cases m:i∈F
      · refine ⟨m,?_⟩;by_contra no;simp [part,no] at hi
      · simp [part,(cert F).zero i m] at hi
    · simpa only [mul_one] using (sumP (fun _=>1)).le.trans (by simpa only [mul_one] using (cert F).cap)
    · intro j;rw [sumP];by_cases m:j∈F
      · simp [m,(cert F).eq j m]
      · simp only [m,ite_false]
        have lb i : -(a F i)≤a F i*⟪x j,x i⟫:=by
          have t:|⟪x j,x i⟫|≤1 := (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (rad i)).trans (rad j))
          linarith only [mul_le_mul_of_nonneg_left (abs_le.mp t).1 ((cert F).nn i)]
        have sm:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>lb i)
        rw [Finset.sum_neg_distrib] at sm;linarith only [sm,(cert F).cap]
    · intro j mem;simp [mem]
    · intro j;split <;>linarith only [C1]
    · intro k j;rw [Finset.sum_eq_single j]
      · by_cases hj:z F j=k
        · simp only [part,hj,ite_true,real_inner_self_eq_norm_sq,max_eq_right (sq_nonneg _)]
          have cf:= (bound F j).1
          rw [hj] at cf
          exact (le_max_right 1 _).trans cf
        · simp [part,hj,(capP k).le]
      · intro i _ neq;rw [max_eq_left (off j i (Ne.symm neq)),mul_zero]
      · simp
  · intro k;dsimp only [δ];apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith only [mul_le_mul J (cp k) zero_le_one jp.le]
  · have eq k : cap k*δ k=1/(4*(levels C:ℝ)) := by dsimp [δ];field_simp [(capP k).ne']
    simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [jp.ne'];linarith only [jp]
  · intro F i;dsimp only [δ];rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)]
    change 2*(4*(levels C:ℝ)*_)≤16*(levels C:ℝ)*fee F i
    nlinarith only [mul_le_mul_of_nonneg_left (bound F i).2 jp.le]
end
end AdaptiveData
end

end LongTails.Proofs.SeparableLogisticObtuseRates

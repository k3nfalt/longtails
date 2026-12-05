import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousCoverage
import LongTails.Proofs.SeparableLogisticScalarLottery
namespace LogisticRenewal.Simultaneous
open LongTails.Proofs SeparableLogisticScalarCoverage SeparableLogisticScalarChunks SeparableLogisticScalarLottery
noncomputable def markedSet {N J:ℕ} (a v:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (t:ℕ) (p:Fin J×Fin (N+1)) :=
  (light a v cap Q t p.1).filter (fun i=>label (Q p.1) i=p.2)
noncomputable def weight {N J:ℕ} (a v:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (t:ℕ) (p:Fin J×Fin (N+1)) :=
  ∑i∈markedSet a v cap Q t p,(a i*v i)^2
lemma weight_sum {N J:ℕ} (a v:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (t:ℕ) :
    ∑p,weight a v cap Q t p=∑k,∑i∈light a v cap Q t k,(a i*v i)^2:=by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  unfold weight markedSet
  exact Finset.sum_fiberwise (light a v cap Q t k) (label (Q k)) (fun i=>(a i*v i)^2)
lemma weight_cap {N J:ℕ} (a v:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J) (vn:∀i,0≤v i)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (t:ℕ) (p:Fin J×Fin (N+1)) :
    weight a v cap Q t p≤20480:=by
  classical
  let S:=markedSet a v cap Q t p
  let b:ℝ:=(2:ℝ)^p.1.val
  have bp:0<b:=by dsimp [b];positivity
  let L:=Q p.1
  have data i (hi:i∈S) : i<N ∧ usable L i t ∧ b≤a i ∧ a i*v i<4 ∧ cell L i=p.2.val :=by
    obtain ⟨hl,eq⟩:=Finset.mem_filter.mp (show i∈markedSet a v cap Q t p from hi)
    obtain ⟨hu,inh,binEq,hot⟩:=Finset.mem_filter.mp (show i∈light a v cap Q t p.1 from hl)
    have raw:=(bucket_mem a cap ⟨i,inh⟩).1
    rw [binEq] at raw
    exact ⟨inh,(Finset.mem_filter.mp hu).2,raw,hot,congrArg Fin.val eq⟩
  by_cases some:S.Nonempty
  · obtain ⟨i,hi⟩:=some
    obtain ⟨insideN,good,_,_,eq⟩:=data i hi
    have jl:= (inside L insideN).1
    rw [eq] at jl
    have sub:S⊆Finset.Ico (L.stop p.2.val) (L.stop (p.2.val+1)):=fun z hz=>by
      obtain ⟨hn,_,_,_,zc⟩:=data z hz
      simpa only [zc] using (inside L hn).2
    obtain ⟨strict,length,raw⟩:=L.valid _ jl
    have limit:mass a (L.stop p.2.val) (L.stop (p.2.val+1))≤1280*b:=by
      rcases raw with ⟨_,large⟩|⟨_,short,_⟩
      · have low:=good.2.2
        rw [eq] at low
        exact False.elim (not_le_of_gt large (low _ (Finset.mem_Ico.mpr ⟨le_rfl,strict⟩)))
      · exact short
    have kept:=Finset.sum_le_sum_of_subset_of_nonneg (f:=a) sub (fun i h _=>zero_le_one.trans (cap i ((Finset.mem_Ico.mp h).2.trans_le length)).1)
    have minSum:=Finset.sum_le_sum (fun i h=>(data i h).2.2.1)
    change ∑i∈S,a i≤mass a _ _ at kept
    simp only [Finset.sum_const,nsmul_eq_mul] at minSum
    have num:(S.card:ℝ)≤1280:= (le_of_mul_le_mul_right (minSum.trans (kept.trans limit)) bp)
    have w i (h:i∈S):(a i*v i)^2≤16:=by
      have dat:=data i h
      have nn:=mul_nonneg (bp.le.trans dat.2.2.1) (vn i)
      nlinarith only [mul_self_le_mul_self nn dat.2.2.2.1.le]
    have z:=Finset.sum_le_sum w
    simp only [Finset.sum_const,nsmul_eq_mul] at z
    change (∑i∈S,(a i*v i)^2)≤20480
    linarith only [z,num]
  · have eq:=Finset.not_nonempty_iff_eq_empty.mp some
    change (∑i∈S,(a i*v i)^2)≤20480
    rw [eq,Finset.sum_empty];norm_num
end LogisticRenewal.Simultaneous

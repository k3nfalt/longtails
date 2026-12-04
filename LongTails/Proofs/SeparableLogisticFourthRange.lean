import LongTails.Proofs.SeparableLogisticFourthHitting
import LongTails.Proofs.SeparableLogisticSparseJointLower
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LongTails.Proofs.SeparableLogisticFourthRange

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticFourthRate

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (large : (10:ℝ)^6≤p.n) (range : (p.n:ℝ)*((p.R/p.γ)^2-4)≤11/2) (acc : (p.n:ℝ)*p.ε≤1)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let K:=⌈64*((p.n:ℝ)+Real.log (2/p.ε))⌉₊
    0<rate p ∧ ∀ (s : (gd p (rate p)).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p (rate p)) (fun _=>K) s ξ)≤p.ε := by
  intro K
  have n1 : (1:ℝ)≤p.n := by exact_mod_cast p.n.pos
  have np : (0:ℝ)<p.n := by linarith only [n1]
  have ee : p.ε≤1 := by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]
  let L:=Real.log (2/p.ε)
  have lp : 0<L := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [ee]))
  have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num : 0<(3/2:ℝ))
  norm_num at hh
  have log3 : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have offset : Real.log 10≤9 := by have h:=Real.log_le_sub_one_of_pos (by norm_num : 0<(10:ℝ));linarith only [h]
  have num : Real.log (20/p.ε)=L+Real.log 10 := by
    dsimp only [L];rw [←Real.log_mul (by positivity) (by norm_num)];congr 1;ring
  have ratio : Real.log (20/p.ε)/Real.log (3/2)≤3*(L+9) := (div_le_iff₀ log3).mpr (by
    have bound:=mul_le_mul_of_nonneg_right hh (show 0≤3*(L+9) by linarith only [lp])
    linarith only [num,offset,bound])
  have bound := (Nat.floor_le (div_nonneg (Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [ee]))) log3.le)).trans ratio
  have enough : count p≤K := by
    unfold count
    dsimp only
    rw [min_eq_right (by linarith only [acc] : (p.n:ℝ)*p.ε/2≤1/2),
      show 10*(p.n:ℝ)/((p.n:ℝ)*p.ε/2)=20/p.ε by field_simp;ring]
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    change _≤64*((p.n:ℝ)+L)
    linarith only [bound,large,lp]
  obtain ⟨pos,hit⟩:=SeparableLogisticFourthHitting.hit D hγ hε large range
  refine ⟨pos,fun s ξ=>?_⟩
  rw [execute_stopped p D (rate p) O hO]
  exact SeparableLogisticAccuracyRange.stopped_later _ _ enough hit

lemma lower {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (n128 : (128:ℝ)≤p.n) (hc : 16/5≤(p.R/p.γ)^2) (cu : (p.R/p.γ)^2≤10)
    (acc : (p.n:ℝ)*p.ε<Real.log 2) (η : ℝ) (hη : 0<η) :
    ∃ I : Instance p, ∀ j≤⌊((p.n:ℝ)+Real.log (2/p.ε))/2^19⌋₊,
    p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  obtain ⟨hR,_⟩:=SeparableLogisticNormalization.rows_scaled D hγ
  let k:ℕ:=(p.n:ℕ)-2
  have nn : 128≤(p.n:ℕ) := by exact_mod_cast n128
  have hk : 4≤k := by dsimp only [k];omega
  have hn : 2+k=(p.n:ℕ) := by dsimp only [k];omega
  have kr : (126:ℝ)≤k := by exact_mod_cast (show 126≤k by dsimp only [k];omega)
  have den : 0<(k:ℝ)^2-2 := by nlinarith only [sq_nonneg ((k:ℝ)-126),kr]
  have frac : ((k:ℝ)+2)^2/((k:ℝ)^2-2)≤11/10 := (div_le_iff₀ den).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right kr (show (0:ℝ)≤k by positivity),kr])
  obtain ⟨I,miss⟩:=LogisticUniformSparseJointLower.hard_of_angle D hk hn hR hγ hε he acc rfl cu
    (by norm_num : 0<(1/100:ℝ)) (by norm_num) (by linarith only [frac,hc]) η hη
  norm_num only [one_div_div,div_one] at miss
  refine ⟨I,fun j hj=>miss j (hj.trans (Nat.floor_mono ?_))⟩
  have ee : p.ε≤1 := by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]
  have ll : 0≤Real.log (2/p.ε) := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [ee]))
  have cap : Real.log 100≤8 := by
    have a:=Real.log_le_log (by norm_num : 0<(100:ℝ)) (by norm_num : (100:ℝ)≤2^7)
    rw [Real.log_pow] at a
    norm_num only [Nat.cast_ofNat] at a
    linarith only [a,Real.log_le_sub_one_of_pos zero_lt_two]
  have pos : 0<Real.log 100 := Real.log_pos (by norm_num)
  have L : Real.log (2/p.ε)/8≤Real.log (2/p.ε)/Real.log 100 :=
    div_le_div_of_nonneg_left ll pos cap
  change _≤((p.n:ℝ)+Real.log (2/p.ε)/Real.log 100)/65536
  linarith only [L,n128]

end LongTails.Proofs.SeparableLogisticFourthRange

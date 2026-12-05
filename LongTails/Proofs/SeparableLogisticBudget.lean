import LongTails.Proofs.SeparableLogisticTuning

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticUpperExecution

namespace LongTails.Proofs.SeparableLogisticBudget

lemma finite_formula {p : Params} (hR : 0 < p.R) (hγ : 0 < p.γ) (hε : 0 < p.ε) :
    let k := (p.R/p.γ)^2
    let Q := max (p.n : ℝ) (1/p.ε)
    let J := ⌊max (16*(p.n : ℝ)*k) (128*k^2)⌋₊+1
    let K := ⌊Real.log (16*k*Q)/Real.log (1+1/(8*k))⌋₊+2
    count (p.γ/(2*p.R)) (min (1/2) ((p.n : ℝ)*p.ε/2)) p.n p.n =
      1+2*J*K^((p.n : ℕ)-2) := by
  let n := (p.n : ℝ)
  let k := (p.R/p.γ)^2
  let g := p.γ/(2*p.R)
  let m := min (1/2) (n*p.ε/2)
  let U := 2*n/g^2
  have hn : 0 < n := by dsimp [n]; exact_mod_cast p.n.pos
  have hk : 0 < k := sq_pos_of_pos (div_pos hR hγ)
  have hg : 0 < g := by dsimp [g]; positivity
  have hr : g^2 = 1/(4*k) := by dsimp [g,k]; field_simp; ring
  have hu : U = 8*n*k := by dsimp [U]; rw [hr]; field_simp; norm_num
  have hscale := m_scale hn hε
  change n/m = _ at hscale
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  have hM : U/m = 16*k*max n (1/p.ε) := by
    rw [hu,show 8*n*k/m = 8*k*(n/m) by ring,hscale]; ring
  have hJ₁ : U/(1/2) = 16*n*k := by rw [hu]; ring
  have hJ₂ : U/(g^2*n/4) = 128*k^2 := by rw [hu,hr]; field_simp; ring
  have hJ : U/min (1/2) (g^2*n/4) = max (16*n*k) (128*k^2) := by
    rw [← hJ₁,← hJ₂]
    by_cases h : 1/2 ≤ g^2*n/4
    · rw [min_eq_left h,max_eq_left (div_le_div_of_nonneg_left (by rw [hu]; positivity) (by norm_num) h)]
    · rw [min_eq_right (le_of_not_ge h),max_eq_right (div_le_div_of_nonneg_left
        (by rw [hu]; positivity) (by positivity) (le_of_not_ge h))]
  have hden : 1+g^2/2 = 1+1/(8*k) := by rw [hr]; ring
  dsimp only
  change 1+(⌊U/min (1/2) (g^2*n/4)⌋₊+1)*(2*(⌊Real.log (U/m)/Real.log (1+g^2/2)⌋₊+1+1)^_) = _
  rw [hJ,hM,hden]
  dsimp only [n,k]
  congr 1
  exact (Nat.mul_left_comm _ 2 _).trans (Nat.mul_assoc _ _ _).symm

lemma sparse_formula (c n ε : ℝ) :
    let L := Real.log (16*c*max n (1/ε))
    sparseCount (4*c) n ε=⌈16*n*c⌉₊+(⌊L/Real.log (1+1/(256*c))⌋₊+2)^(⌊8*c⌋₊+1)+1 := by
  dsimp only [sparseCount]
  rw [show 4*n*(4*c)=16*n*c by ring,show 4*(4*c)=16*c by ring,
    show 64*(4*c)=256*c by ring,show 2*(4*c)=8*c by ring]

end LongTails.Proofs.SeparableLogisticBudget

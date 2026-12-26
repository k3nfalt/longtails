import LongTails.Proofs.RandomLogisticFamily
import LongTails.Proofs.SeparableLogisticPracticalScale

open LongTails.Setups.RandomStartLogistic
open Real

namespace LongTails.Proofs.RandomLogistic

noncomputable section

variable {p : Params}

def L (p : Params) := log (2/p.ε)
def M (p : Params) := min (p.n:ℝ) (L p / p.ε)

lemma data_bounds (hp : spec.valid p) :
    0 < p.γ ∧ 8*p.γ ≤ p.R ∧ 0 < p.R ∧ 0 < p.ε ∧ p.ε < log 2 ∧
      1 ≤ L p ∧ p.ε < 1 ∧ 0 < M p := by
  obtain ⟨⟨_,hc,ep,eu,gp,gr⟩,_⟩ := hp
  have rp := gp.trans_le gr
  have ⟨hl,he⟩ := SeparableLogisticPracticalScale.logs ep eu
  have ratio : 8 ≤ p.R/p.γ := by nlinarith [div_pos rp gp]
  refine ⟨gp,(le_div_iff₀ gp).mp ratio,rp,ep,eu,hl,he,lt_min ?_ ?_⟩
  · exact_mod_cast p.n.pos
  · exact div_pos (zero_lt_one.trans_le hl) ep

structure Plan (p : Params) where
  G : Groups p
  mass : 1/8 ≤ G.m
  order : G.m ≤ G.β
  rare : p.ε ≤ 16 * G.α * L p
  fine : p.ε ≤ 1/512 → 16*p.ε ≤ G.α*L p
  cost : G.α * M p ≤ 17

lemma plan_exists (hp : spec.valid p) : Nonempty (Plan p) := by
  have ⟨_,_,_,ep,_,hl,eu,mp⟩ := data_bounds hp
  have n5 : 5 ≤ (p.n:ℕ) := hp.1.1
  let n := (p.n:ℕ)
  have hn : 5 ≤ n := n5
  have np : 0 < (n:ℝ) := by exact_mod_cast p.n.pos
  have lp : 0 < L p := zero_lt_one.trans_le hl
  let x := 16*n*p.ε/L p
  let r := min (n/5) ⌈x⌉₊
  have xp : 0 < x := by unfold x; positivity
  have rp : 0 < r := lt_min (by omega) (Nat.ceil_pos.mpr xp)
  have ru : r ≤ n/5 := min_le_left _ _
  let k := (n-r)/3
  have hk : 1 ≤ k := by unfold k; omega
  have kn : n ≤ 8*k := by unfold k; omega
  let G : Groups p := ⟨k,r,n-r-2*k,hk,rp,by unfold k; omega, by
    change k+k+r+(n-r-2*k) = n
    unfold k; omega⟩
  have lo : 1/8 ≤ G.m := by
    change 1/8 ≤ (k:ℝ)/n
    rw [le_div_iff₀ np]; linarith [show (n:ℝ) ≤ 8*k by exact_mod_cast kn]
  have ord : G.m ≤ G.β := by
    apply div_le_div_of_nonneg_right _ np.le
    exact_mod_cast (show k ≤ n-r-2*k by unfold k; omega)
  have hr : p.ε ≤ 16*G.α*L p ∧ (p.ε ≤ 1/512 → 16*p.ε ≤ G.α*L p) := by
    change p.ε ≤ 16*((r:ℝ)/n)*L p ∧ (p.ε ≤ 1/512 → 16*p.ε ≤ (r:ℝ)/n*L p)
    rcases min_choice (n/5) ⌈x⌉₊ with h|h
    · have h₁ : 1/10 ≤ (r:ℝ)/n := by
        rw [le_div_iff₀ np]
        have e : n ≤ 10*r := by unfold r; rw [h]; omega
        linarith [show (n:ℝ) ≤ 10*r by exact_mod_cast e]
      have := mul_le_mul h₁ hl zero_le_one (by linarith)
      constructor
      · linarith
      intro; linarith
    · have e : x ≤ (r:ℝ) := by unfold r; rw [h]; exact Nat.le_ceil _
      have h₁ : 16*p.ε ≤ (r:ℝ)/n*L p := by
        unfold x at e
        rw [div_le_iff₀ lp] at e
        rw [div_mul_eq_mul_div,le_div_iff₀ np]
        linarith
      exact ⟨by linarith, fun _ => h₁⟩
  refine ⟨⟨G,lo,ord,hr.1,hr.2,?_⟩⟩
  have hceil : (r:ℝ) < x+1 :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans_lt (Nat.ceil_lt_add_one xp.le)
  have mn : M p ≤ (n:ℝ) := min_le_left _ _
  have ml : M p*p.ε ≤ L p := (le_div_iff₀ ep).mp (min_le_right _ _)
  have hx : x*M p ≤ 16*n := by
    unfold x
    rw [div_mul_eq_mul_div, div_le_iff₀ lp]
    linarith only [mul_le_mul_of_nonneg_left ml np.le]
  change (r:ℝ)/n*M p ≤ 17
  rw [div_mul_eq_mul_div, div_le_iff₀ np]
  linarith only [hx,mn,mul_le_mul_of_nonneg_right hceil.le mp.le]

def depth (p : Params) :=
  ⌈(p.R/p.γ)^2 * (log 2-p.ε) * M p / 2^100⌉₊

lemma short (hp : spec.valid p) {t : ℕ} (ht : t < depth p) :
    (t:ℝ)*(p.γ/p.R)^2 < (log 2-p.ε)*M p / 2^100 := by
  have ⟨gp,_,rp,_⟩ := data_bounds hp
  have h := (Nat.lt_ceil.mp ht)
  apply (mul_lt_mul_of_pos_right h (sq_pos_of_pos (div_pos gp rp))).trans_eq
  field_simp

lemma work (hp : spec.valid p) (P : Plan p) {t : ℕ} (ht : t < depth p) :
    (t:ℝ)*P.G.α*(p.γ/p.R)^2 ≤ 1/2^60 := by
  have h := short hp ht
  have ap : 0 < P.G.α := by
    have := P.G.rp
    have := p.n.pos
    unfold Groups.α; positivity
  have ⟨_,_,_,ep,eu,_,_,mp⟩ := data_bounds hp
  have u : log 2-p.ε ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith only [mul_le_mul_of_nonneg_right h.le ap.le,P.cost,
    mul_le_mul_of_nonneg_right u (mul_pos ap mp).le]

end

end LongTails.Proofs.RandomLogistic

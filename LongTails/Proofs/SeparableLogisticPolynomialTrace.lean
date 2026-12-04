import LongTails.Proofs.SeparableLogisticPairParameters
import LongTails.Proofs.SeparableLogisticPairReference

open LongTails.Proofs.SeparableLogisticPairFrame
open LongTails.Proofs.SeparableLogisticPairParameters
open LongTails.Proofs.SeparableLogisticPairScale
open LongTails.Proofs.SeparableLogisticPairSchedule
open LongTails.Proofs.SeparableLogisticPairDepth
open LongTails.Proofs.SeparableLogisticGramTrace
open LongTails.Proofs.SeparableLogisticPairReference

namespace LongTails.Proofs.SeparableLogisticPolynomialTrace

noncomputable def terminal (g : ℝ) (i : Site) : ℝ := if i=(0,false) then g^2/4 else 0

lemma witness {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^128) (hB : 1 ≤ B*g^11) :
    let l := nested (turns g) levels
    ∃ P : Site → ℝ, (∀ i,0 ≤ P i) ∧ (∑ i,P i) ≤ g^2 ∧
      Walk (cross g) B (cut g) (noise B) (slack g B) l (terminal g) P := by
  let J := turns g
  let l := nested J levels
  let T := (l.length : ℝ)+1
  let A := fun n : ℕ => (g^2/4)*(g^2/8)^(4-n)
  let U := slack g B + T*noise B
  obtain ⟨h4,hE₀,hE,hD,hk⟩ := controls hg hg' hB
  have hs := pow_le_pow_left₀ hg.le hg' 2
  have hgp : g ≤ 1/128 := by linarith
  have hg1 : g ≤ 1 := by linarith
  have hg2 : g^2 ≤ 1 := by linarith
  have hpos : 0 < T := by dsimp only [T]; positivity
  have hlen : T*g^8 ≤ 1 := horizon hg hgp
  have hTD : T*noise B ≤ g^14 := by
    have hh := mul_le_mul_of_nonneg_left hD hpos.le
    nlinarith only [hh,mul_le_mul_of_nonneg_right hlen (pow_nonneg hg.le 14)]
  have hU : U ≤ g^10/65536 := by
    have hG := pow_le_pow_of_le_one hg.le hg1 (show 1 ≤ 4 by decide)
    norm_num at hG
    have hh := mul_le_mul_of_nonneg_right (hG.trans hg') (pow_nonneg hg.le 10)
    dsimp only [U]; nlinarith only [hE,hTD,hh,pow_nonneg hg.le 10]
  have hU₀ : 0 ≤ U := add_nonneg hE₀ (mul_nonneg hpos.le hk.error)
  have hJ := Nat.floor_le (show 0 ≤ 1/(256*g^2) by positivity)
  change (J : ℝ) ≤ 1/(256*g^2) at hJ
  have hJU : (J : ℝ)*U ≤ g^8/65536 := by
    have hh := mul_le_mul hJ hU hU₀ (by positivity : 0 ≤ 1/(256*g^2))
    have he : 1/(256*g^2)*(g^10/65536)=g^8/(256*65536) := by field_simp
    rw [he] at hh; linarith [pow_nonneg hg.le 8]
  have hA (n : ℕ) (hn : 0 < n) : g^8/2048 ≤ A n := by
    have hh := pow_le_pow_of_le_one (by positivity : 0 ≤ g^2/8) (by linarith : g^2/8 ≤ 1)
      (show 4-n ≤ 3 by omega)
    have h' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ g^2/4)
    dsimp only [A]; nlinarith only [h']
  have hp (i : Site) : 0 ≤ terminal g i := by unfold terminal; split <;> positivity
  have hsP : (∑ i,terminal g i)=g^2/4 := by simp [terminal,Finset.sum_ite_eq']
  have hv : Feasible (terminal g) := ⟨hp,by rw [hsP]; linarith⟩
  obtain ⟨hb,hb',hpow⟩ := geometry hg hg'
  have hpair (i : Fin 4) (x : Bool) : 1-38*g^2 ≤ cross g (i,!x) (i,x) := by cases x <;> simp [cross]
  dsimp only
  obtain ⟨P,walk,hP⟩ := construct hk J levels (by decide) A hb hb' hpow hpair (le_refl U) hU₀ hE₀
    (by
      intro n hn _
      have hh := hA n hn
      dsimp only [cut]
      exact ⟨(by positivity : 0 < g^8/2048).trans_le hh,by linarith [pow_nonneg hg.le 8],by linarith [pow_nonneg hg.le 8]⟩)
    (by
      intro n hn hn'
      change n<4 at hn'
      have ht : 4-n=4-(n+1)+1 := by omega
      have hnext : 8*A n=g^2*A (n+1) := by dsimp only [A]; rw [ht,pow_succ]; ring
      have h₁ : noise B ≤ g^8/65536 := by
        have hlow := pow_le_pow_of_le_one hg.le hg1 (show 1 ≤ 14 by decide)
        norm_num at hlow
        nlinarith only [hD,mul_le_mul_of_nonneg_right (hlow.trans hg') (pow_nonneg hg.le 8),pow_nonneg hg.le 8]
      have h₂ : g^2*slack g B ≤ g^8/65536 := by
        have hp' := mul_le_mul_of_nonneg_left hE (sq_nonneg g)
        have hh := pow_le_pow_of_le_one hg.le hg1 (show 8 ≤ 12 by decide)
        nlinarith only [hp',hh,pow_nonneg hg.le 8]
      linarith only [hnext,hA n hn,h₁,h₂,pow_nonneg hg.le 8])
    (terminal g) hv (by
      intro i t hi; simp [levels] at hi
      obtain ⟨rfl,rfl⟩ := hi
      simp [A,levels,terminal])
  have hh := (on_walk hk walk).2.2 0 (Nat.zero_le _)
  simp only [Function.iterate_zero_apply,hsP] at hh
  exact ⟨P,hP.1,by linarith [sq_nonneg g],walk⟩

end LongTails.Proofs.SeparableLogisticPolynomialTrace

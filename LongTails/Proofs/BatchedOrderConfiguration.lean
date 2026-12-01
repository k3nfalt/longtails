import LongTails.Proofs.BatchedOrderDesign
import LongTails.Proofs.BatchedOrderStage
import LongTails.Algorithms.BatchedOrderTuning

open OracleTemplate Finset
open LongTails.Setups.BatchedOrderConvex
open LongTails.Algorithms.BatchedOrderSearch LongTails.Algorithms.BatchedOrderTuning
open scoped RealInnerProductSpace Classical

namespace LongTails.Proofs.BatchedOrderConfiguration

open BatchedOrderDesign BatchedOrderStage

lemma levels_le {x : ℝ} (hx : 0 < x) : x ≤ (2 : ℝ)^(levels x) := by
  apply (Real.log_le_log_iff hx (by positivity)).mp
  rw [Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ)<2))).mp (Nat.le_ceil _)

lemma stage_pos (p : Params) : 0 < stages p := by unfold stages; positivity

lemma decision_pos (p : Params) : 0 < decisions p := by
  have := stage_pos p
  unfold decisions
  positivity

lemma distortion_one (p : Params) (hd : 0 < p.d) : 1 ≤ distortion p := by
  unfold distortion
  split
  · exact Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  · norm_num

lemma configuration (p : Params) (hp : regular p) (hsmall : p.ε < p.L*p.R) :
    ∃ (s : ℕ) (c : Config p s), 0 < s ∧ s ≤ directions p ∧ c.k = precision p ∧
      Tuned (gridSize p) c (tolerance p) ∧
      p.d*(2*p.L*c.h) ≤ gridSize p*(2*(tolerance p/p.d)*c.h)*risk p ∧
      (∀ x ∈ c.mesh, ‖x‖ ≤ p.R) ∧ c.mesh.card < 2^(3*p.d*meshDepth p+1) ∧
      ∀ z : Ball p, ∃ x ∈ c.mesh, p.L*‖x-z.val‖ ≤ p.ε/8 := by
  obtain ⟨hd,hR,hL,_,_,_,hε,hδ,_⟩ := hp
  have hR' : (0 : ℝ) < p.R := hR
  have hκ := distortion_one p hd
  have hκ' : 0 < distortion p := zero_lt_one.trans_le hκ
  have hg : 0 < tolerance p := div_pos hε (by positivity)
  have hρ : 0 < radius p := div_pos hε (by positivity)
  have hη : 0 < risk p := div_pos hδ (by have hm := decision_pos p; positivity)
  have hJ : 0 < gridSize p := Nat.succ_pos _
  have hh : 0 < spacing p := div_pos hρ (by positivity)
  have hρeq : 64*p.L*radius p = p.ε := by
    dsimp [radius]; field_simp
  have hγeq : 32768*distortion p*tolerance p*p.R = p.ε := by
    dsimp [tolerance]; field_simp
  have hρR : radius p ≤ p.R := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_pos hL hR'])
  have hspace : spacing p *((p.d+1 : ℝ)*(gridSize p+2 : ℝ)) = radius p := div_mul_cancel₀ _ (by positivity)
  have hs : p.d*(spacing p*(gridSize p+1 : ℕ))+spacing p ≤ radius p := by
    push_cast
    nlinarith only [hspace,hh.le,mul_nonneg hh.le (Nat.cast_nonneg p.d),mul_nonneg hh.le (Nat.cast_nonneg (gridSize p))]
  have hgrid : p.d*(2*p.L*spacing p) ≤ gridSize p*(2*(tolerance p/p.d)*spacing p)*risk p := by
    have hceil : (p.d:ℝ)^2*p.L/(tolerance p*risk p) ≤ gridSize p := by
      apply (Nat.le_ceil _).trans
      unfold gridSize
      exact Nat.cast_le.mpr (Nat.le_succ _)
    have ht := (div_le_iff₀ (mul_pos hg hη)).mp hceil
    have hd' : (0 : ℝ) < p.d := Nat.cast_pos.mpr hd
    apply le_of_mul_le_mul_right _ hd'
    have he : (gridSize p*(2*(tolerance p/p.d)*spacing p)*risk p)*p.d =
        gridSize p*(2*tolerance p*spacing p)*risk p := by field_simp
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right ht hh.le]
  have hprec : 2048*distortion p*p.L*p.R ≤ p.ε*(2:ℝ)^precision p := by
    exact ((div_le_iff₀ hε).mp (levels_le (by positivity : 0 < 2048*distortion p*p.L*p.R/p.ε))).trans_eq (mul_comm _ _)
  obtain ⟨V,hV,hnorm⟩ : ∃ V : Finset (Point p), V.card ≤ directions p ∧ Norming V (distortion p) := by
    by_cases h : axisCase p
    · simpa [directions,distortion,h] using axis_frame hd
    · simpa [directions,distortion,h] using net_frame p.d
  obtain ⟨S,hS,hinside,hcover⟩ := BatchedOrderNet.ball_candidates (E := Point p) hR' (meshDepth p)
  let s := Fintype.card (↥V)
  let e : Fin s ≃ ↥V := (Fintype.equivFin ↥V).symm
  let c : Config p s := ⟨fun i => (e i).val,S,distortion p,radius p,spacing p,precision p⟩
  obtain ⟨v,hv,_⟩ := hnorm.2.2 0
  have hspos : 0 < s := Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
  refine ⟨s,c,hspos,by simpa [s] using hV,rfl,?_,hgrid,hinside,?_,?_⟩
  · refine ⟨hd,hR,hL,hε,hsmall,hγeq.le,hg,hκ,hρeq.le,hρ.le,hρR,hh,hs,hprec,
      fun i => hnorm.1 _ (e i).property,?_,?_⟩
    · intro i
      let v : ↥V := ⟨-(e i).val,hnorm.2.1 _ (e i).property⟩
      exact ⟨e.symm v,by simp [c,v]⟩
    · intro x
      obtain ⟨v,hv,hh⟩ := hnorm.2.2 x
      exact ⟨e.symm ⟨v,hv⟩,by simpa [c] using hh⟩
  · have hS' : c.mesh.card ≤ 5^(p.d*meshDepth p) := by simpa [c,pow_mul] using hS
    have he : (5 : ℕ)^(p.d*meshDepth p) ≤ (2^3)^(p.d*meshDepth p) :=
      Nat.pow_le_pow_left (by norm_num) _
    rw [←pow_mul,←Nat.mul_assoc] at he
    exact (hS'.trans he).trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos (3*p.d*meshDepth p); omega)
  · intro z
    obtain ⟨x,hx,hxz⟩ := hcover z.val (mem_closedBall_zero_iff.mp z.property)
    have hstep := (div_le_iff₀ hε).mp (levels_le (by positivity : 0 < 16*p.L*p.R/p.ε))
    have hmesh : p.L*(2*p.R/(2:ℝ)^meshDepth p) ≤ p.ε/8 := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
      change 16*p.L*p.R ≤ (2 : ℝ)^meshDepth p*p.ε at hstep
      linarith
    rw [norm_sub_rev] at hxz
    exact ⟨x,hx,(mul_le_mul_of_nonneg_left hxz hL.le).trans hmesh⟩

end LongTails.Proofs.BatchedOrderConfiguration

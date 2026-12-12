import LongTails.Proofs.CorruptedSharpEpoch

open OracleTemplate OracleTemplate.ComponentEnvelope
open LongTails.Setups.CorruptedSharpConvex LongTails.Algorithms.CorruptedSharpRestart
open LongTails.Proofs.CorruptedSharpTranscript LongTails.Proofs.CorruptedSharpTraining
open LongTails.Proofs.CorruptedSharpEpoch LongTails.Proofs.CorruptedSharpPotential

namespace LongTails.Proofs.CorruptedSharpRate

variable {p : Params} {f : Space p.d → ℝ}

lemma search_bound (hμ : 0 < p.μ) (hG : 0 < p.L) (hκ : 1 ≤ p.L/p.μ)
    (hl : ∀ x y, |f x-f y| ≤ p.L*‖x-y‖) (hc : ConvexOn ℝ Set.univ f)
    {z : Space p.d} (hz : IsMinOn f Set.univ z)
    (hs : ∀ x, ∃ w, IsMinOn f Set.univ w ∧ p.μ*‖x-w‖ ≤ f x-f w)
    (j : ℕ) {c r n e x} (hr : 0 < r) (hp : Path f (search p j c r) n e x) :
    n = 2*(batch p)^2*j ∧ f x-f z ≤
      Real.exp (2*(e:ℝ)/(p.L/p.μ)-(j:ℝ)/20) * energy (f c-f z) (p.μ*r) := by
  induction j generalizing c r n e x with
  | zero => cases hp; simpa using dominates (d := f c-f z) (mul_pos hμ hr)
  | succ j ih =>
    obtain ⟨y,m,u,n',e',ht,htail,hn,he⟩ := bind_path hp
    obtain ⟨t,m',v,n'',e'',hv,htail',hn',he'⟩ := bind_path htail
    obtain ⟨hm,hm',hbound⟩ := epoch_bound hr hμ hG hκ hl hc hz hs ht hv
    let c' := if t ≤ -(p.μ*r)/4 then y else c
    let r' := if t ≤ -(p.μ*r)/4 then 2*r else r/2
    have hr' : 0 < r' := by dsimp [r']; split <;> positivity
    have hrec : Path f (search p j c' r') n'' e'' x := by
      dsimp [c',r']
      split_ifs with h <;> simpa [h] using htail'
    obtain ⟨hlength,hvalue⟩ := ih hr' hrec
    have henergy : energy (f c'-f z) (p.μ*r') ≤ Real.exp (2*((u+v:ℕ):ℝ)/(p.L/p.μ)-1/20) * energy (f c-f z) (p.μ*r) := by
      dsimp [c',r']; split_ifs with h <;> simpa [h] using hbound
    refine ⟨by rw [hn, hn',hm,hm',hlength]; ring, hvalue.trans ?_⟩
    apply (mul_le_mul_of_nonneg_left henergy (Real.exp_pos _).le).trans
    rw [← mul_assoc, ← Real.exp_add, he, he']
    apply le_of_eq
    congr 2
    push_cast
    ring

lemma plan_bound (p : Params) (hp : spec.valid p) (f : Space p.d → ℝ)
    (hc : ConvexOn ℝ Set.univ f) (hl : ∀ x y, |f x-f y| ≤ p.L*‖x-y‖)
    (hs : ∀ x, ∃ w, IsMinOn f Set.univ w ∧ p.μ*‖x-w‖ ≤ f x-f w)
    {z : Space p.d} (hz : IsMinOn f Set.univ z) (hzD : ‖p.x0-z‖ ≤ p.D)
    {n e x} (ht : Path f (plan p) n e x) (he : e ≤ p.k) :
    n = (batch p)^2*(1+2*phases p) ∧ f x-f z ≤ p.ε := by
  obtain ⟨hμ, hμL, hD, hε⟩ := hp
  have hL := hμ.trans_le hμL
  have hκ := (one_le_div hμ).mpr hμL
  obtain ⟨y,m,u,n',v,hw,htail,hn,hfault⟩ := bind_path ht
  obtain ⟨hm,_,hinit⟩ := scaled_trial hD hμ hL hκ hl hc hw
  have hb := hinit z (by rwa [norm_sub_rev])
  have hy := initial_bound (mul_pos hμ hD) (sub_nonneg.mpr (isMinOn_univ_iff.mp hz y))
    (by positivity) hb
  obtain ⟨hn',hout⟩ := search_bound hμ hL hκ hl hc hz hs (phases p) hD htail
  refine ⟨by rw [hn,hm,hn']; ring, hout.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le).trans
  rw [mul_left_comm, ← Real.exp_add]
  let t := p.μ*p.D/p.ε
  have hpos : 0 < t := by dsimp [t]; positivity
  have hT := Nat.le_ceil (20*Real.log (1+t)+40*p.k/(p.L/p.μ))
  change _ ≤ (phases p : ℝ) at hT
  have he' : (u:ℝ)+v ≤ p.k := by exact_mod_cast (hfault ▸ he : u+v ≤ p.k)
  have hratio := div_le_div_of_nonneg_right he' (show 0 ≤ p.L/p.μ by positivity)
  have hex : 2*(v:ℝ)/(p.L/p.μ) - (phases p:ℝ)/20 + 2*((u:ℝ)/(p.L/p.μ)) ≤
      -Real.log t := by
    have hlog := Real.log_le_log hpos (by linarith : t ≤ 1+t)
    simp only [div_eq_mul_inv] at hT hratio ⊢
    linarith only [hT, hlog, hratio]
  have hh := Real.exp_le_exp.mpr hex
  rw [Real.exp_neg, Real.exp_log hpos] at hh
  apply (mul_le_mul_of_nonneg_left hh (mul_pos hμ hD).le).trans
  dsimp [t]
  field_simp
  norm_num

lemma call_count (p : Params) (hp : spec.valid p) :
    (batch p)^2*(1+2*phases p) ≤
      ⌈2^19 * ((p.L/p.μ)^2*(1+Real.log (1+p.μ*p.D/p.ε)) + (p.L/p.μ)*p.k)⌉₊ := by
  obtain ⟨hμ,hμL,hD,hε⟩ := hp
  have hL := hμ.trans_le hμL
  let κ := p.L/p.μ
  let l := Real.log (1+p.μ*p.D/p.ε)
  have hk : 1 ≤ κ := (one_le_div hμ).mpr hμL
  have hk' : 0 < κ := by linarith
  have hl : 0 ≤ l := Real.log_nonneg (by have := div_pos (mul_pos hμ hD) hε; linarith)
  have hm : (batch p:ℝ) ≤ 65*κ := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 64*p.L/p.μ by positivity)
    change (batch p:ℝ) < _ at hh
    rw [mul_div_assoc] at hh
    dsimp [κ] at *
    linarith
  have hT : (phases p:ℝ) ≤ 20*l+40*p.k/κ+1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ 20*l+40*p.k/κ by positivity)).le
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_trans _ (Nat.le_ceil _)
  push_cast
  have h1 := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2)
    (show 1+2*(phases p:ℝ) ≤ 1+2*(20*l+40*p.k/κ+1) by linarith) (by positivity) (sq_nonneg _)
  change _ ≤ 2^19*(κ^2*(1+l)+κ*p.k)
  apply h1.trans
  field_simp
  nlinarith [mul_nonneg (pow_nonneg hk'.le 3) hl, mul_nonneg (sq_nonneg κ) (Nat.cast_nonneg p.k),
    pow_nonneg hk'.le 3]

end LongTails.Proofs.CorruptedSharpRate

import LongTails.Proofs.PreferenceLocalCosts

open LongTails.Setups.FlatPreferenceConvex LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Proofs.PreferenceLocalCosts LongTails.Proofs.PreferenceSearchCosts

namespace LongTails.Proofs.PreferenceGlobalCosts

lemma growth_rescale (p : Params) (E z : ℝ) :
    growthCost p (E*z) = growthCost p E/(z^(p.k+1))^2 := by
  unfold growthCost
  rw [mul_pow E z]
  ring

lemma post_rescale (p : Params) (E z : ℝ) :
    descentCost p (E*z) = descentCost p E/(z^(p.k+1))^2 := by
  change (postAmplitude p*p.d/(p.c*(E*z)^(p.k+1)))^2 = (postAmplitude p*p.d/(p.c*E^(p.k+1)))^2/_
  rw [mul_pow E z]
  ring

lemma stage_factor {q : ℕ} (hq : 1≤q) {a b U L : ℝ} (ha : 0≤a) (hb : 0≤b) (hU : 1≤U) (hL : 1≤L) (t : ℕ) :
    a/(((2:ℝ)^t)^q)^2*U*(L+t*Real.log 2+Real.log U) + b/(((2:ℝ)^t)^q)^2*(L+t*Real.log 2) ≤
    (a*U*(L+Real.log U)+b*L)*(((t:ℝ)+1)^2/2^t) := by
  let D := (((2:ℝ)^t)^q)^2
  have hD : (2:ℝ)^t ≤ D := by
    dsimp only [D]; rw [← pow_mul,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith only [Nat.mul_le_mul_left t hq,Nat.zero_le (t*q)]
  have hn : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log U := Real.log_nonneg hU
  have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hpos := zero_le_one.trans hL
  have hL' : 0 ≤ L+t*Real.log 2 := add_nonneg hpos (mul_nonneg hn (Real.log_nonneg (by norm_num)))
  have hnum (x : ℝ) (hx : 0≤x) : L+t*Real.log 2+x ≤ (L+x)*(((t:ℝ)+1)^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hl2 hn,mul_le_mul_of_nonneg_right hL hn,
      mul_nonneg hpos (sq_nonneg (t:ℝ)),mul_nonneg hx hn,mul_nonneg hx (sq_nonneg (t:ℝ))]
  have h1 := mul_le_mul_of_nonneg_left (hnum (Real.log U) hlog) (mul_nonneg ha (zero_le_one.trans hU))
  have h2 := mul_le_mul_of_nonneg_left (hnum 0 le_rfl) hb
  have he : a/D*U*(L+t*Real.log 2+Real.log U)+b/D*(L+t*Real.log 2) =
    (a*U*(L+t*Real.log 2+Real.log U)+b*(L+t*Real.log 2))/D := by ring
  rw [he,← mul_div_assoc]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (2:ℝ)^t) hD).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [h1,h2]

lemma search_cost {p : Params} (hv : spec.valid p) :
    let ρ := min 1 (p.r/(2*p.G))
    let K := ⌈2/ρ⌉₊
    let L := Real.log (256*(K:ℝ)/p.δ)
    let E := ρ*p.ε/2
    ((search p).calls:ℝ) ≤ (2:ℝ)^24*K*(growthCost p E*weight p*(L+Real.log (weight p))+descentCost p E*L) := by
  intro ρ K L E
  obtain ⟨hk,hG,hc,hC,hr,hwindow,hε,hδ,hδ'⟩ := hv
  let n := Nat.clog 2 ⌈(p.G:ℝ)/p.ε⌉₊
  have hg : 0<(p.G:ℝ) := hG
  have hρ : 0<ρ := lt_min zero_lt_one (by positivity)
  have hK : 0<K := Nat.ceil_pos.mpr (by positivity)
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hKp : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hL : 1 ≤ L := (PreferenceBudgetScales.log_large hδ hδ'.le).trans (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by linarith only [hKr] : 16≤256*(K:ℝ)) hδ.le))
  have hW : 1 ≤ weight p := by unfold weight; split <;> simp
  have hE : 0<E := by dsimp only [E]; positivity
  have ha : 0 ≤ growthCost p E := by unfold growthCost; positivity
  have hb : 0 ≤ descentCost p E := sq_nonneg _
  let X := growthCost p E*weight p*(L+Real.log (weight p))+descentCost p E*L
  have hX : 0 ≤ X := add_nonneg (mul_nonneg (mul_nonneg ha (zero_le_one.trans hW)) (add_nonneg (zero_le_one.trans hL) (Real.log_nonneg hW)))
    (mul_nonneg hb (zero_le_one.trans hL))
  have hRG : 2*(ρ*p.G) ≤ p.r := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(p.G:ℝ))).mp (min_le_right (1:ℝ) (p.r/(2*p.G)))
    dsimp only [ρ]; linarith only [hh]
  let phase := fun j : ℕ => Block.iterate (fun _ => atCenter (localSearch p (ρ*p.G)
    (ρ*(p.ε*(2:ℝ)^(n-j))/4) (p.δ/((K:ℝ)*2^(n-j)))) ρ) K
  change ((Block.iterate phase n).calls:ℝ) ≤ _
  rw [iterate_calls,Nat.cast_sum]
  have hstep (j) (hj : j ∈ Finset.range n) : ((phase j).calls:ℝ) ≤
      (2^20*(K:ℝ)*X)*(((((n-1-j:ℕ):ℝ)+1)^2)/(2:ℝ)^(n-1-j)) := by
    have hj' := Finset.mem_range.mp hj
    let t := n-1-j
    let z := (2:ℝ)^t
    let β := E*z
    let η := p.δ/((K:ℝ)*(2*z))
    have hn : n-j=t+1 := by dsimp only [t]; omega
    have hz : 1 ≤ z := one_le_pow₀ (by norm_num)
    have hz' := zero_lt_one.trans_le hz
    have hβ : 0 < β := mul_pos hE hz'
    have he : ρ*(p.ε*(2:ℝ)^(n-j))/4 = β := by rw [hn,pow_succ]; dsimp only [β,E,z]; ring
    have heη : p.δ/((K:ℝ)*(2:ℝ)^(n-j)) = η := by rw [hn,pow_succ]; dsimp only [η,z]; ring
    have hη : 0<η := div_pos hδ (by positivity)
    have hden : 1 ≤ (K:ℝ)*(2*z) := one_le_mul_of_one_le_of_one_le hKr (by linarith only [hz])
    have hη' : η≤1 := (div_le_one (zero_lt_one.trans_le hden)).mpr (hδ'.le.trans hden)
    have hGε : 1 ≤ (p.G:ℝ)/p.ε := by
      by_contra! hh
      have hc' : ⌈(p.G:ℝ)/p.ε⌉₊ ≤ 2^0 := Nat.ceil_le.mpr (by norm_num; exact hh.le)
      have hj0 : n ≤ 0 := Nat.clog_le_of_le_pow hc'
      omega
    have hβ' : β ≤ ρ*p.G := by
      have hi := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.sub_le n j)).trans (dyadic_cover hGε).2
      rw [← he]
      have h := (mul_le_mul_of_nonneg_right hi hε.le)
      rw [show 2*((p.G:ℝ)/p.ε)*p.ε = 2*p.G by field_simp] at h
      nlinarith only [mul_le_mul_of_nonneg_left h hρ.le,mul_nonneg hρ.le hg.le]
    have hw := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤2*(ρ*p.G)) hRG _) hc.le).trans hwindow
    have hlocal := local_cost hk hc hC hβ hβ' hη hη' hw
    have hlog : Real.log (128/η) = L+t*Real.log 2 := by
      have heq : 128/η = (256*(K:ℝ)/p.δ)*2^t := by dsimp only [η,z]; rw [div_div_eq_mul_div]; ring
      rw [heq,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    rw [hlog,growth_rescale p E z,post_rescale p E z] at hlocal
    have hf := stage_factor (q := p.k+1) (by omega) ha hb hW hL t
    change _ ≤ X*((((t:ℝ)+1)^2)/2^t) at hf
    have htot := mul_le_mul_of_nonneg_left (hlocal.trans (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ)≤2^20))) hKp.le
    have hh : (phase j).calls = K*(localSearch p (ρ*p.G) β η).calls := by
      dsimp only [phase]; rw [iterate_calls,he,heη]
      simp [atCenter]
    rw [hh,Nat.cast_mul]
    exact htot.trans_eq (by ring)
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_reflect (fun t => (((t:ℝ)+1)^2)/2^t)]
  have hh := mul_le_mul_of_nonneg_left (powers_with_linear_weight n) (show 0≤2^20*(K:ℝ)*X by positivity)
  change _ ≤ 2^24*(K:ℝ)*X
  linarith only [hh,mul_nonneg hKp.le hX]

lemma coefficients {p : Params} (hk : 0 < p.k) (hc : 0 < p.c) (hC : p.c ≤ p.C) :
    let q := p.k+1
    let κ := 1+p.C/p.c
    multiplier p*8192^(p.k-1) ≤ (2:ℝ)^(30*q)*((q:ℝ)*κ^3) ∧
      postAmplitude p = (2:ℝ)^(13*q+22)*((q:ℝ)*κ^3)*(forecast p)^(2*(q-1)) := by
  intro q κ
  have he1 : (2:ℝ)^(q+20)*65536^q*8192^(p.k-1) = 2^(q+20+16*q+13*(p.k-1)) := by
    rw [show (65536:ℝ)=2^16 by norm_num,show (8192:ℝ)=2^13 by norm_num,← pow_mul,← pow_mul,pow_add (2:ℝ) (q+20+16*q),pow_add (2:ℝ) (q+20)]
  have he2 : (2:ℝ)^(q+20)*256*512^q*8^(p.k-1) = 2^(13*q+22) := by
    rw [show (256:ℝ)=2^8 by norm_num,show (512:ℝ)=2^9 by norm_num,show (8:ℝ)=2^3 by norm_num,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    congr 1
    dsimp only [q]; omega
  have he3 : (forecast p)^q*(forecast p)^(p.k-1) = (forecast p)^(2*(q-1)) := by
    rw [← pow_add]; congr 1; dsimp only [q]; omega
  constructor
  · have hκ : 0 ≤ κ := by dsimp only [κ]; positivity [hc.le.trans hC]
    have hq := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show q+20+16*q+13*(p.k-1) ≤ 30*q by dsimp only [q]; omega)
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right hq (show 0 ≤ (q:ℝ)*κ^3 by positivity))
    rw [← he1]
    change 2^(q+20)*κ*(65536^q*(q:ℝ)*κ^2)*8192^(p.k-1) = _
    ring
  · change 2^(q+20)*κ*(256*(512*forecast p)^q*(q:ℝ)*κ^2)*(8*forecast p)^(p.k-1) = _
    rw [← he2,← he3,mul_pow,mul_pow]
    ring

lemma dimension_weight (p : Params) :
    weight p ≤ (if p.k+1=2 then 10+Real.log p.d else 1) := by
  by_cases h : p.k=1
  · let a := Nat.clog 2 ⌈128*Real.sqrt p.d⌉₊
    have hd : (1:ℝ) ≤ p.d := by exact_mod_cast NeZero.pos p.d
    have hs := Real.one_le_sqrt.mpr hd
    have hp := (dyadic_cover (by linarith only [hs] : 1 ≤ 128*Real.sqrt p.d)).2
    change (2:ℝ)^a ≤ 2*(128*Real.sqrt p.d) at hp
    have hl := Real.log_le_log (by positivity : 0<(2:ℝ)^a) hp
    rw [show 2*(128*Real.sqrt (p.d:ℝ))=(2:ℝ)^8*Real.sqrt p.d by ring,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_sqrt (zero_le_one.trans hd)] at hl
    have hhalf : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog := mul_le_mul_of_nonneg_right hhalf (Real.log_nonneg hd)
    have ha : (a:ℝ) ≤ 8+Real.log p.d := le_of_mul_le_mul_right (by push_cast at hl; linarith only [hl,hlog] : (a:ℝ)*Real.log 2 ≤ (8+Real.log p.d)*Real.log 2) (by linarith only [hhalf])
    simp only [weight,h,ite_true,levels,show 1+1=2 by decide,Nat.cast_add,Nat.cast_one]
    change (a:ℝ)+1+1 ≤ _
    linarith only [ha]
  · simp only [weight,h,ite_false,show p.k+1≠2 by omega,le_refl]

lemma zero_cost {p : Params} (he : 0<p.ε) (h : (p.G:ℝ) ≤ p.ε) : (search p).calls = 0 := by
  have hl : ⌈(p.G:ℝ)/p.ε⌉₊ ≤ 2^0 := Nat.ceil_le.mpr (by simpa only [pow_zero,Nat.cast_one] using (div_le_one he).mpr h)
  have hz := Nat.eq_zero_of_le_zero (Nat.clog_le_of_le_pow hl)
  unfold search
  simp only [hz,Block.adapt,Block.iterate,Block.pure,Block.draw]

lemma simplified_cost {p : Params} (hv : spec.valid p) :
    let q := p.k+1
    let R := max 1 (2*p.G/p.r)
    let κ := 1+p.C/p.c
    let F := (65536:ℝ)^q*q*κ^2
    let U := if q=2 then 10+Real.log p.d else 1
    let L := Real.log (1024*R/p.δ)
    (search p).calls ≤ ⌈(2:ℝ)^26*R*((q:ℝ)*κ^3/p.c*(2*R/p.ε)^q)^2*
      (((2:ℝ)^60*p.d)^q*U*(L+Real.log U) + ((2:ℝ)^(13*q+22)*F^(2*(q-1))*p.d)^2*L)⌉₊ := by
  intro q R κ F U L
  have hcost := search_cost hv
  obtain ⟨hk,hG,hc,hC,hr,_,hε,hδ,hδ'⟩ := hv
  let ρ := min 1 (p.r/(2*p.G))
  let K := ⌈2/ρ⌉₊
  let E := ρ*p.ε/2
  let l := Real.log (256*(K:ℝ)/p.δ)
  let B := (q:ℝ)*κ^3/p.c*(2*R/p.ε)^q
  let a := ((2:ℝ)^60*p.d)^q
  let b := ((2:ℝ)^(13*q+22)*F^(2*(q-1))*p.d)^2
  have hg : (0:ℝ) < p.G := hG
  have hρ : 0<ρ := lt_min zero_lt_one (by positivity)
  have hR : 1 ≤ R := le_max_left _ _
  have hRp := zero_lt_one.trans_le hR
  have hE : 0 < E := by dsimp only [E]; positivity
  have hrec : R=1/ρ := by
    by_cases hh : p.r ≤ 2*p.G
    · dsimp only [R,ρ]; rw [min_eq_right ((div_le_one (by positivity)).mpr hh),max_eq_right ((one_le_div hr).mpr hh),div_div_eq_mul_div,one_mul]
    · dsimp only [R,ρ]; rw [min_eq_left ((one_le_div (by positivity)).mpr (le_of_not_ge hh)),max_eq_left ((div_le_one hr).mpr (le_of_not_ge hh)),div_one]
  have hK : 0<K := Nat.ceil_pos.mpr (by positivity)
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hK' : (K:ℝ) ≤ 3*R := by
    have h := Nat.ceil_lt_add_one (show 0≤2/ρ by positivity)
    change (K:ℝ) < 2/ρ+1 at h
    rw [show 2/ρ=2*R by rw [hrec]; ring] at h
    linarith only [h,hR]
  have hl : l ≤ L := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith only [hK',hRp] : 256*(K:ℝ) ≤ 1024*R) hδ.le)
  have hl0 : 0 ≤ l := Real.log_nonneg ((one_le_div hδ).mpr (by linarith only [hδ',hKr]))
  have hL := hl0.trans hl
  have hW : 1 ≤ weight p := by unfold weight; split <;> simp
  have hWU : weight p ≤ U := dimension_weight p
  have hU := hW.trans hWU
  have hlog := Real.log_le_log (zero_lt_one.trans_le hW) hWU
  have hκ : 0 ≤ κ := by dsimp only [κ]; linarith only [div_nonneg (hc.le.trans hC) hc.le]
  have hB : B = (q:ℝ)*κ^3/(p.c*E^q) := by
    have he : 2*R/p.ε=1/E := by rw [hrec]; dsimp only [E]; field_simp
    dsimp only [B]; rw [he,div_pow,one_pow]; ring
  have hcoeff := coefficients hk hc hC
  have ha : growthCost p E ≤ B^2*a := by
    have hpos : 0 ≤ multiplier p*8192^(p.k-1) := by
      have hm := multiplier_large hc hC hk
      exact mul_nonneg ((by positivity : 0≤(2:ℝ)^52*(p.k+1:ℕ)).trans hm) (by positivity)
    have hh := pow_le_pow_left₀ hpos hcoeff.1 2
    rw [hB]
    unfold growthCost
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (p.d:ℝ)^(p.k+1))) (sq_nonneg _)).trans_eq ?_
    change ((2:ℝ)^(30*q)*((q:ℝ)*κ^3))^2*(p.d:ℝ)^q/(p.c*E^q)^2 = ((q:ℝ)*κ^3/(p.c*E^q))^2*((2:ℝ)^60*p.d)^q
    rw [mul_pow (2^60:ℝ) (p.d:ℝ),mul_pow ((2:ℝ)^(30*q)),← pow_mul (2:ℝ),show 30*q*2=60*q by omega,pow_mul (2:ℝ) 60 q]
    ring
  have hb : descentCost p E = B^2*b := by
    change (postAmplitude p*p.d/(p.c*E^q))^2 = _
    rw [hcoeff.2,hB]
    change ((2:ℝ)^(13*q+22)*((q:ℝ)*κ^3)*F^(2*(q-1))*p.d/(p.c*E^q))^2 = _*(((2:ℝ)^(13*q+22)*F^(2*(q-1))*p.d)^2)
    ring
  have hgr : 0≤growthCost p E := by unfold growthCost; positivity
  have hBL : 0≤B^2*b := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₁ := mul_le_mul (mul_le_mul ha hWU (zero_le_one.trans hW) (hgr.trans ha)) (add_le_add hl hlog)
    (add_nonneg hl0 (Real.log_nonneg hW)) (mul_nonneg (hgr.trans ha) (zero_le_one.trans hU))
  have h₂ := mul_le_mul_of_nonneg_left hl hBL
  change ((search p).calls:ℝ) ≤ 2^24*(K:ℝ)*(growthCost p E*weight p*(l+Real.log (weight p))+descentCost p E*l) at hcost
  rw [hb] at hcost
  have houter : (2:ℝ)^24*K ≤ 2^26*R := by linarith only [hK',hRp]
  have H := hcost.trans (mul_le_mul houter (add_le_add h₁ h₂)
    (add_nonneg (mul_nonneg (mul_nonneg hgr (zero_le_one.trans hW)) (add_nonneg hl0 (Real.log_nonneg hW))) (mul_nonneg hBL hl0))
    (show 0≤(2:ℝ)^26*R by positivity))
  apply (Nat.cast_le (α := ℝ)).mp
  refine H.trans (le_trans (le_of_eq ?_) (Nat.le_ceil _))
  change _ = 2^26*R*B^2*(a*U*(L+Real.log U)+b*L)
  ring

end LongTails.Proofs.PreferenceGlobalCosts

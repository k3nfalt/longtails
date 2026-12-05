import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticCeilingCount

lemma step {g Λ l f l' : ℝ} (g0 : 0 < g) (g1 : g < 1) (Λ1 : 1 ≤ Λ) (fp : 0 < f) (fl : f ≤ l)
    (deep : Real.log (l/f) ≤ Λ) (rise : l - g*f ≤ l'*(1-g)) :
    Real.log (l'/f) ≤ (1+2*Λ/g)*Real.log (l'/l) := by
  have lp : 0 < l := fp.trans_le fl
  have og : 0 < 1-g := by linarith only [g1]
  have l'l : l ≤ l' := by nlinarith only [rise,fl,g0,og,lp]
  have l'p : 0 < l' := lp.trans_le l'l
  have y0 : 0 ≤ Real.log (l'/l) := Real.log_nonneg ((one_le_div lp).mpr l'l)
  have split : Real.log (l'/f) = Real.log (l'/l)+Real.log (l/f) := by
    rw [Real.log_div l'p.ne' fp.ne',Real.log_div l'p.ne' lp.ne',Real.log_div lp.ne' fp.ne']; ring
  have x0 : 0 ≤ Real.log (l/f) := Real.log_nonneg ((one_le_div fp).mpr fl)
  have key : g*Real.log (l/f) ≤ 2*Λ*Real.log (l'/l) := by
    have ylow : 1-l/l' ≤ Real.log (l'/l) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos l'p lp)
      rwa [inv_div] at this
    by_cases big : 2*f ≤ l
    · have a1 : l*(1-g/2) ≤ l'*(1-g) := by nlinarith only [rise,big,g0]
      have a2 : l*(1-g) ≤ l*(1-g/2)*(1-g/2) := by nlinarith only [lp,sq_nonneg g]
      have a3 : l*(1-g/2)*(1-g/2) ≤ l'*(1-g)*(1-g/2) :=
        mul_le_mul_of_nonneg_right a1 (by linarith only [g1])
      have a4 : l ≤ l'*(1-g/2) := by
        have : l*(1-g) ≤ l'*(1-g/2)*(1-g) := by linarith only [a2,a3]
        exact le_of_mul_le_mul_right this og
      have h1 : g/2 ≤ 1-l/l' := by
        have : l/l' ≤ 1-g/2 := by rw [div_le_iff₀ l'p]; linarith only [a4]
        linarith only [this]
      nlinarith only [h1,ylow,deep,x0,Λ1,g0,y0]
    · push Not at big
      have xle : Real.log (l/f) ≤ l/f-1 := Real.log_le_sub_one_of_pos (div_pos lp fp)
      obtain ⟨r,hr⟩ : ∃ r, r = l/f-1 := ⟨_,rfl⟩
      have lr : l = f*(1+r) := by
        have q : l/f*f = l := div_mul_cancel₀ l fp.ne'
        rw [hr]; linarith only [q]
      have r0 : 0 ≤ r := by rw [hr,le_sub_iff_add_le,zero_add,one_le_div fp]; exact fl
      have r1 : r < 1 := by rw [hr,sub_lt_iff_lt_add,div_lt_iff₀ fp]; linarith only [big]
      have pos : 0 < 1-g*r/2 := by nlinarith only [g0,g1,r0,r1]
      have b1 : f*(1-g+r) ≤ l'*(1-g) := by rw [lr] at rise; linarith only [rise]
      have b2 : f*(1-g+r)*(1-g*r/2) ≤ l'*(1-g)*(1-g*r/2) := mul_le_mul_of_nonneg_right b1 pos.le
      have b3 : f*(1+r)*(1-g) ≤ f*(1-g+r)*(1-g*r/2) := by
        have e : f*(1-g+r)*(1-g*r/2)-f*(1+r)*(1-g) = f*(g*r*(1+g-r)/2) := by ring
        have n : 0 ≤ f*(g*r*(1+g-r)/2) :=
          mul_nonneg fp.le (by nlinarith only [mul_nonneg g0.le r0,g0,r1,mul_nonneg (mul_nonneg g0.le r0) (by linarith only [g0,r1] : (0:ℝ) ≤ 1+g-r)])
        linarith only [e,n]
      have b4 : l ≤ l'*(1-g*r/2) := by
        have : l*(1-g) ≤ l'*(1-g*r/2)*(1-g) := by rw [lr]; linarith only [b2,b3]
        exact le_of_mul_le_mul_right this og
      have h1 : g*r/2 ≤ 1-l/l' := by
        have : l/l' ≤ 1-g*r/2 := by rw [div_le_iff₀ l'p]; linarith only [b4]
        linarith only [this]
      rw [← hr] at xle
      nlinarith only [h1,ylow,xle,x0,Λ1,g0,y0,mul_nonneg g0.le r0]
  rw [split]
  have : Real.log (l/f) ≤ 2*Λ/g*Real.log (l'/l) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ g0]; linarith only [key]
  linarith only [this]

lemma rounds {g Λ : ℝ} (g0 : 0 < g) (g1 : g < 1) (Λ1 : 1 ≤ Λ) (l f : ℕ → ℝ) (E : ℕ)
    (fp : ∀ e < E, 0 < f e) (fl : ∀ e < E, f e ≤ l e)
    (deep : ∀ e < E, Real.log (l e/f e) ≤ Λ)
    (rise : ∀ e < E, l e - g*f e ≤ l (e+1)*(1-g)) :
    ∑ e ∈ Finset.range E, Real.log (l (e+1)/f e) ≤ (1+2*Λ/g)*Real.log (l E/l 0) := by
  induction E with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    by_cases h : l 0 = 0
    · simp [h]
    · rw [div_self h,Real.log_one,mul_zero]
  | succ E ih =>
    have prev := ih (fun e he => fp e (by omega)) (fun e he => fl e (by omega))
      (fun e he => deep e (by omega)) (fun e he => rise e (by omega))
    have one := step g0 g1 Λ1 (fp E (by omega)) (fl E (by omega)) (deep E (by omega))
      (rise E (by omega))
    rw [Finset.sum_range_succ]
    have lE : 0 < l E := (fp E (by omega)).trans_le (fl E (by omega))
    have up (e : ℕ) (he : e < E+1) : l e ≤ l (e+1) := by
      have a := rise e he
      have b := fl e he
      have c := fp e he
      nlinarith only [a,b,c,g0,g1]
    have l0 : 0 < l 0 := by
      cases E with
      | zero => exact lE
      | succ n => exact (fp 0 (by omega)).trans_le (fl 0 (by omega))
    have lS : 0 < l (E+1) := lE.trans_le (up E (by omega))
    have join : Real.log (l (E+1)/l 0) = Real.log (l E/l 0)+Real.log (l (E+1)/l E) := by
      rw [Real.log_div lS.ne' l0.ne',Real.log_div lE.ne' l0.ne',Real.log_div lS.ne' lE.ne']; ring
    rw [join,mul_add]
    linarith only [prev,one]

lemma run {δ : ℝ} (d0 : 0 ≤ δ) (d2 : δ ≤ 2) (S : ℕ → ℝ) (k : ℕ) (start : 0 < S 0)
    (grow : ∀ j < k, (1+δ/4)*S j ≤ S (j+1)) :
    δ*k ≤ 8*Real.log (S k/S 0) := by
  have unit : δ/8 ≤ Real.log (1+δ/4) := by
    have h := Real.one_sub_inv_le_log_of_pos (by linarith only [d0] : (0:ℝ) < 1+δ/4)
    have e : 1-(1+δ/4)⁻¹ = δ/4/(1+δ/4) := by field_simp; ring
    rw [e] at h
    refine le_trans ?_ h
    rw [le_div_iff₀ (by linarith only [d0])]
    nlinarith only [d0,d2]
  have main (j : ℕ) (hj : j ≤ k) : 0 < S j ∧ δ*j ≤ 8*Real.log (S j/S 0) := by
    induction j with
    | zero => simp [start,div_self start.ne']
    | succ j ih =>
      obtain ⟨p,q⟩ := ih (by omega)
      have g := grow j (by omega)
      have next : 0 < S (j+1) := lt_of_lt_of_le (by nlinarith only [p,d0]) g
      refine ⟨next,?_⟩
      have ratio : Real.log (1+δ/4) ≤ Real.log (S (j+1)/S j) :=
        Real.log_le_log (by linarith only [d0]) ((le_div_iff₀ p).mpr g)
      have join : Real.log (S (j+1)/S 0) = Real.log (S j/S 0)+Real.log (S (j+1)/S j) := by
        rw [Real.log_div next.ne' start.ne',Real.log_div p.ne' start.ne',Real.log_div next.ne' p.ne']
        ring
      push_cast
      rw [join]
      linarith only [q,ratio,unit]
  exact (main k le_rfl).2

lemma dichotomy {g a κ l f l' : ℝ} (g0 : 0 < g) (g1 : g < 1) (lp : 0 < l) (k0 : 0 ≤ κ)
    (ka : 2*κ ≤ a) (kg : 2*κ ≤ g) (push : l+a*f ≤ l') (rise : l - g*f ≤ l'*(1-g)) :
    (1+κ)*l ≤ l' := by
  by_cases big : l ≤ 2*f
  · have fp : 0 ≤ f := by linarith only [big,lp]
    have h1 : κ*l ≤ κ*(2*f) := mul_le_mul_of_nonneg_left big k0
    have h2 : 2*κ*f ≤ a*f := mul_le_mul_of_nonneg_right ka fp
    linarith only [push,h1,h2]
  · push Not at big
    have a1 : l*(1-g/2) ≤ l'*(1-g) := by nlinarith only [rise,big,g0]
    have a2 : (1+κ)*l*(1-g) ≤ l*(1-g/2) := by
      have : (1+g/2)*(1-g) ≤ 1-g/2 := by nlinarith only [sq_nonneg g]
      have step : (1+κ)*(1-g) ≤ (1+g/2)*(1-g) :=
        mul_le_mul_of_nonneg_right (by linarith only [kg]) (by linarith only [g1])
      nlinarith only [this,step,lp]
    exact le_of_mul_le_mul_right (a2.trans a1) (by linarith only [g1])

lemma window {g a κ Λ δ ρ : ℝ} (g0 : 0 < g) (g1 : g < 1) (Λ1 : 1 ≤ Λ) (k0 : 0 < κ) (k2 : κ ≤ 1/2)
    (ka : 2*κ ≤ a) (kg : 2*κ ≤ g) (ρ1 : 1 ≤ ρ) (l f : ℕ → ℝ) (k : ℕ → ℕ) (E : ℕ)
    (fp : ∀ e < E, 0 < f e) (fl : ∀ e < E, f e ≤ l e)
    (deep : ∀ e < E, Real.log (l e/f e) ≤ Λ)
    (rise : ∀ e < E, l e - g*f e ≤ l (e+1)*(1-g))
    (push : ∀ e < E, l e+a*f e ≤ l (e+1))
    (len : ∀ e < E, δ*k e ≤ 8*(Real.log ρ+Real.log (l (e+1)/f e))) (start : 0 < l 0) :
    δ*∑ e ∈ Finset.range E, (k e : ℝ) ≤
      8*(2*Real.log ρ/κ+1+2*Λ/g)*Real.log (l E/l 0) := by
  have lpos (e : ℕ) (he : e ≤ E) : 0 < l e := by
    cases e with
    | zero => exact start
    | succ n => exact (fp n (by omega)).trans_le ((fl n (by omega)).trans (by
        have := push n (by omega)
        have := fp n (by omega)
        nlinarith only [push n (by omega),fp n (by omega),ka,k0]))
  have grow (e : ℕ) (he : e < E) : (1+4*κ/4)*l e ≤ l (e+1) := by
    have := dichotomy g0 g1 (lpos e (by omega)) k0.le ka kg (push e he) (rise e he)
    linarith only [this]
  have count := run (δ:=4*κ) (by linarith only [k0]) (by linarith only [k2]) l E start grow
  have total := rounds g0 g1 Λ1 l f E fp fl deep rise
  have logρ := Real.log_nonneg ρ1
  have sum : δ*∑ e ∈ Finset.range E, (k e : ℝ) ≤
      8*((E:ℝ)*Real.log ρ+∑ e ∈ Finset.range E, Real.log (l (e+1)/f e)) := by
    rw [Finset.mul_sum]
    calc ∑ e ∈ Finset.range E, δ*(k e : ℝ)
        ≤ ∑ e ∈ Finset.range E, 8*(Real.log ρ+Real.log (l (e+1)/f e)) :=
          Finset.sum_le_sum fun e he => len e (Finset.mem_range.mp he)
      _ = 8*((E:ℝ)*Real.log ρ+∑ e ∈ Finset.range E, Real.log (l (e+1)/f e)) := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
            nsmul_eq_mul]
  have Eb : (E:ℝ)*Real.log ρ ≤ 2*Real.log ρ/κ*Real.log (l E/l 0) := by
    have : (E:ℝ) ≤ 2/κ*Real.log (l E/l 0) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ k0]; linarith only [count]
    calc (E:ℝ)*Real.log ρ ≤ 2/κ*Real.log (l E/l 0)*Real.log ρ :=
          mul_le_mul_of_nonneg_right this logρ
      _ = 2*Real.log ρ/κ*Real.log (l E/l 0) := by ring
  nlinarith only [sum,Eb,total]

lemma epoch {ψ ψ' ℓ N D L : ℝ} (ψp : 0 < ψ) (ℓ0 : 0 ≤ ℓ) (N0 : 0 ≤ N) (ND : N ≤ D) (L1 : 1 ≤ L)
    (gain : ψ*(1+min ℓ N/D) ≤ ψ') (cap : ℓ ≤ N*L) :
    ℓ ≤ 2*D*L*Real.log (ψ'/ψ) := by
  have y0 : 0 ≤ min ℓ N := le_min ℓ0 N0
  rcases N0.eq_or_lt with zero|Np
  · rw [← zero,zero_mul] at cap
    have Dn : 0 ≤ D := zero ▸ ND
    have : 0 ≤ Real.log (ψ'/ψ) := Real.log_nonneg (by
      rw [le_div_iff₀ ψp,one_mul]
      nlinarith only [gain,ψp,div_nonneg y0 Dn])
    nlinarith only [cap,ℓ0,this,Dn,L1,mul_nonneg Dn this]
  have Dp : 0 < D := Np.trans_le ND
  have y1 : min ℓ N/D ≤ 1 := (div_le_one Dp).mpr ((min_le_right _ _).trans ND)
  have yq : 0 ≤ min ℓ N/D := div_nonneg y0 Dp.le
  have low : min ℓ N/D/2 ≤ Real.log (ψ'/ψ) := by
    have one : min ℓ N/D/2 ≤ Real.log (1+min ℓ N/D) := by
      have h := Real.one_sub_inv_le_log_of_pos (by linarith only [yq] : (0:ℝ) < 1+min ℓ N/D)
      have e : 1-(1+min ℓ N/D)⁻¹ = min ℓ N/D/(1+min ℓ N/D) := by field_simp; ring
      rw [e] at h
      refine le_trans ?_ h
      rw [le_div_iff₀ (by linarith only [yq])]
      nlinarith only [yq,y1]
    exact one.trans (Real.log_le_log (by linarith only [yq]) ((le_div_iff₀ ψp).mpr (by linarith only [gain])))
  have lg0 : 0 ≤ Real.log (ψ'/ψ) := le_trans (by linarith only [yq]) low
  have key : min ℓ N ≤ 2*D*Real.log (ψ'/ψ) := by
    have := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp low
    have := (div_le_iff₀ Dp).mp this
    linarith only [this]
  rcases le_total ℓ N with h|h
  · rw [min_eq_left h] at key
    nlinarith only [key,L1,lg0,Dp,mul_nonneg Dp.le lg0]
  · rw [min_eq_right h] at key
    have : N*L ≤ 2*D*Real.log (ψ'/ψ)*L := mul_le_mul_of_nonneg_right key (by linarith only [L1])
    linarith only [cap,this]

end LongTails.Proofs.SeparableLogisticCeilingCount

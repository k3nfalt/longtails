import LongTails.Proofs.HolderNoiseLevelAllocation

namespace OracleTemplate.LevelAllocation

open HolderNoise

private lemma geometric (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    ∑ j ∈ Finset.range n, r^j ≤ 1/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr h1)).2
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hr n]

private lemma level_product {J j : ℕ} (hj : j < J) (α : ℝ) :
    (multiplicity J j : ℝ) * ((2:ℝ)^j)^α =
      ((2:ℝ)^J/2) * ((2:ℝ)^(α-1))^j := by
  unfold multiplicity
  push_cast
  rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_natCast 2 (J-1-j), ← Real.rpow_add (by norm_num)]
  have he : ((J-1-j : ℕ) : ℝ) = J - 1 - j := by
    rw [Nat.cast_sub (by omega : j ≤ J-1), Nat.cast_sub (by omega : 1 ≤ J)]
    simp
  rw [he, ← Real.rpow_natCast 2 J, show (2:ℝ)^ (J:ℝ) / 2 = 2^((J:ℝ)-1) by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one], ← Real.rpow_add (by norm_num)]
  congr 1
  ring

private lemma power_bound {J j : ℕ} (hj : j < J) {η M ν V : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M) (hV : V ≤ M*(2^j*η)^(2*ν)) :
    weight (multiplicity J j) V ≤
      Real.sqrt ((2:ℝ)^J/2 * M * η^(2*ν)) * ((2:ℝ)^(ν-1/2))^j := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm j, pow_mul,
    ← Real.rpow_mul_natCast (by norm_num), show (ν-1/2)*(2:ℕ) = 2*ν-1 by push_cast; ring]
  apply le_trans (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _))
  rw [Real.mul_rpow (by positivity) hη]
  nlinarith only [congrArg (fun z => z * M * η^(2*ν)) (level_product hj (2*ν))]

private lemma steps_bound {L Δ ε : ℝ} (hJ : depth L Δ ε ≠ 0) :
    (2:ℝ)^(depth L Δ ε) ≤ 32*(L*Δ/ε^2) := by
  let J := depth L Δ ε
  have hl : J-1 < Nat.clog 2 ⌈16*(L*Δ/ε^2)⌉₊ := by change J-1 < J; change J ≠ 0 at hJ; omega
  have h := Nat.lt_ceil.mp (Nat.pow_lt_of_lt_clog (b := 2) hl)
  push_cast at h
  change (2:ℝ)^J ≤ _
  rw [show J = J-1+1 by change J ≠ 0 at hJ; omega, pow_succ]
  linarith

lemma low_calls {L M ν σ Δ ε : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hν : 0 < ν)
    (hhalf : ν < 1/2) (hσ : 0 ≤ σ) (hΔ : 0 ≤ Δ) (hε : 0 < ε) :
    let D := L*Δ/ε^2
    let A := σ^2/ε^2
    let B := Δ*M*(L/ε)^(1-2*ν)/ε^3
    (calls (config L M ν σ Δ ε) : ℝ) ≤ 1 + 32*D + 32*A +
      512 * (1 - (2:ℝ)^(ν-1/2))⁻¹^2 * B := by
  intro D A B
  let J := depth L Δ ε
  let η := ε/(4*L)
  let T := (2:ℝ)^J
  let r := (2:ℝ)^(ν-1/2)
  let c := (1-r)⁻¹
  let Z := totalWeight J η M ν σ
  have hbase := calls_bound (ν := ν) (σ := σ) (Δ := Δ) hL hM hε
  change _ ≤ T + Z^2/(ε^2/16) at hbase
  have ha : weight 1 (σ^2) = σ := by simp [weight, Real.sqrt_sq hσ]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  by_cases hJ : J = 0
  · have hz : Z = σ := by simp [Z,totalWeight,hJ,ha]
    have ht : T = 1 := by simp [T,hJ]
    rw [hz,ht] at hbase
    have hterm : 0 ≤ 512*c^2*B := by positivity
    change _ ≤ 1+32*D+32*A+512*c^2*B
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have he : σ^2/(ε^2/16) = 16*A := by dsimp [A]; ring
    linarith
  have ht : T ≤ 32*D := steps_bound hJ
  have hη : 0 < η := by dsimp [η]; positivity
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let U := Real.sqrt (T/2*M*η^(2*ν))
  have hs := Finset.sum_le_sum (s := Finset.range J) (fun j hj =>
    power_bound (ν := ν) (V := variance η M ν σ j) (Finset.mem_range.mp hj) hη.le hM (min_le_left _ _))
  rw [← Finset.mul_sum] at hs
  have hz : Z ≤ σ + U*c := by
    dsimp only [Z,totalWeight]
    rw [ha]
    exact add_le_add_right (hs.trans (mul_le_mul_of_nonneg_left (show ∑ j ∈ Finset.range J, r^j ≤ c by simpa [c,one_div] using geometric J (by dsimp [r]; positivity : 0 ≤ r) hr)
      (Real.sqrt_nonneg _))) _
  have hU : U^2 = T/2*M*η^(2*ν) := Real.sq_sqrt (by dsimp [T]; positivity)
  have hZ : Z^2 ≤ 2*σ^2 + T*M*η^(2*ν)*c^2 := by
    have h := pow_le_pow_left₀ (total_nonneg ..) hz 2
    nlinarith only [h, sq_nonneg (σ-U*c), congrArg (fun z => z*c^2) hU]
  have hηpow : η^(2*ν) ≤ (ε/L)^(2*ν) := by
    apply Real.rpow_le_rpow hη.le _ (by linarith)
    dsimp [η]
    field_simp
    linarith
  have heq : D * (ε/L)^(2*ν) / ε^2 = Δ*(L/ε)^(1-2*ν)/ε^3 := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, show ε/L = (L/ε)⁻¹ by simp,
      Real.inv_rpow (by positivity)]
    dsimp [D]
    ring_nf
  have hscale : T*M*η^(2*ν)*c^2 ≤ 32*D*M*(ε/L)^(2*ν)*c^2 := by gcongr
  have hc := hZ.trans (add_le_add_right hscale _)
  apply hbase.trans
  apply le_trans (add_le_add ht (div_le_div_of_nonneg_right hc (by positivity)))
  change _ ≤ 1 + 32*D + 32*A + 512*c^2*B
  dsimp only [A,B]
  calc _ = 32*D + 32*(σ^2/ε^2) + 512*c^2*M*(D*(ε/L)^(2*ν)/ε^2) := by ring
       _ ≤ _ := by rw [heq]; ring_nf; linarith

private lemma small_increasing (n : ℕ) {a r P : ℝ} (ha : 0 ≤ a) (hr : 1 < r) (hP : 0 ≤ P) :
    ∑ j ∈ Finset.range n, (if a*r^j ≤ P then a*r^j else 0) ≤ P*r/(r-1) := by
  induction n with
  | zero => simpa using div_nonneg (mul_nonneg hP (by linarith)) (by linarith : 0 ≤ r-1)
  | succ n ih =>
    by_cases hn : a*r^n ≤ P
    · apply le_trans (Finset.sum_le_sum (s := Finset.range (n+1)) (fun j _ =>
        show (if a*r^j ≤ P then a*r^j else 0) ≤ a*r^j by split <;> first | rfl | positivity))
      rw [← Finset.mul_sum, le_div_iff₀ (by linarith), mul_assoc, geom_sum_mul, pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ r by linarith),ha]
    · simpa [Finset.sum_range_succ,hn] using ih

private lemma small_decreasing (n : ℕ) {a r P : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (h1 : r < 1) (hP : 0 ≤ P) :
    ∑ j ∈ Finset.range n, (if a*r^j ≤ P then a*r^j else 0) ≤ P/(1-r) := by
  induction n generalizing a with
  | zero => simpa using div_nonneg hP (by linarith : 0 ≤ 1-r)
  | succ n ih =>
    by_cases h : a ≤ P
    · apply le_trans (Finset.sum_le_sum (s := Finset.range (n+1)) (fun j _ =>
        show (if a*r^j ≤ P then a*r^j else 0) ≤ a*r^j by split <;> first | rfl | positivity))
      rw [← Finset.mul_sum]
      calc _ ≤ a*(1/(1-r)) := mul_le_mul_of_nonneg_left (geometric _ hr h1) ha
           _ ≤ _ := by rw [mul_one_div]; gcongr
    · rw [Finset.sum_range_succ']
      simpa [pow_succ', ← mul_assoc,h] using ih (mul_nonneg ha hr)


private lemma peak_sum (J : ℕ) {a d ν : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hh : 1/2 < ν) :
    let r := (2:ℝ)^(ν-1/2)
    let s := (2:ℝ)^(-(1/2:ℝ))
    let t := 1/(2*ν)
    let P := a^t*d^(1-t)
    ∑ j ∈ Finset.range J, min (a*r^j) (d*s^j) ≤
      ((1-(2:ℝ)^(1/2-ν))⁻¹+(1-s)⁻¹)*P := by
  intro r s t P
  have hν : 0 < ν := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : 0 ≤ 1-t := by dsimp [t]; have := (div_le_one (by positivity : 0 < 2*ν)).2 (by linarith : 1 ≤ 2*ν); linarith
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hd _)
  have hp (j : ℕ) : min (a*r^j) (d*s^j) ≤ P := by
    let x := a*r^j
    let y := d*s^j
    have hx : 0 ≤ x := mul_nonneg ha (pow_nonneg (by linarith) _)
    have hy : 0 ≤ y := mul_nonneg hd (pow_nonneg hs.le _)
    have hm := le_min hx hy
    have hxy : min x y ≤ x^t*y^(1-t) := calc
      _ = (min x y)^t*(min x y)^(1-t) := by rw [← Real.rpow_add_of_nonneg hm ht ht1]; simp
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hm (min_le_left ..) ht)
        (Real.rpow_le_rpow hm (min_le_right ..) ht1) (Real.rpow_nonneg hm _) (Real.rpow_nonneg hx _)
    apply hxy.trans_eq
    dsimp only [x,y,r,s,P]
    rw [Real.mul_rpow ha (by positivity), Real.mul_rpow hd (by positivity),
      ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    have e : (ν-1/2)*(j:ℝ)*t + -(1/2)*(j:ℝ)*(1-t) = 0 := by dsimp [t]; field_simp; ring
    calc _ = a^t*d^(1-t)*((2:ℝ)^((ν-1/2)*(j:ℝ)*t) * 2^(-(1/2)*(j:ℝ)*(1-t))) := by ring
         _ = _ := by rw [← Real.rpow_add (by norm_num), e, Real.rpow_zero, mul_one]
  have hb (j : ℕ) : min (a*r^j) (d*s^j) ≤
      (if a*r^j ≤ P then a*r^j else 0) + (if d*s^j ≤ P then d*s^j else 0) := by
    have h := hp j
    split_ifs <;> rcases min_cases (a*r^j) (d*s^j) with h'|h' <;>
      have h0 := mul_nonneg ha (pow_nonneg (show 0 ≤ r by linarith) j) <;>
      have h2 := mul_nonneg hd (pow_nonneg hs.le j) <;> linarith
  apply (Finset.sum_le_sum (fun i _ => hb i)).trans
  rw [Finset.sum_add_distrib]
  apply (add_le_add (small_increasing J ha hr hP) (small_decreasing J hd hs.le hs1 hP)).trans_eq
  rw [show (2:ℝ)^(1/2-ν) = r⁻¹ by dsimp [r]; rw [← Real.rpow_neg (by norm_num)]; congr 1; ring]
  field_simp [hr.ne', (by linarith : r ≠ 0), (by linarith : 1-r ≠ 0), (by linarith : r-1 ≠ 0),
    (by linarith : 1-s ≠ 0)]

lemma high_calls {L M ν σ Δ ε : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hh : 1/2 < ν)
    (hν1 : ν ≤ 1) (hσ : 0 ≤ σ) (hΔ : 0 ≤ Δ) (hε : 0 < ε) :
    let D := L*Δ/ε^2
    let A := σ^2/ε^2
    let B := Δ*M^(1/(2*ν))*σ^(2-1/ν)/ε^3
    let G := (1-(2:ℝ)^(1/2-ν))⁻¹ + (1-(2:ℝ)^(-(1/2:ℝ)))⁻¹
    (calls (config L M ν σ Δ ε) : ℝ) ≤ 1+32*D+32*A+256*G^2*B := by
  intro D A B G
  let J := depth L Δ ε
  let η := ε/(4*L)
  let T := (2:ℝ)^J
  let Z := totalWeight J η M ν σ
  let K := Real.sqrt (T/2)
  let a := Real.sqrt M * η^ν
  let d := 2*σ
  let t := 1/(2*ν)
  let P := a^t*d^(1-t)
  let r := (2:ℝ)^(ν-1/2)
  let s := (2:ℝ)^(-(1/2:ℝ))
  have ha : weight 1 (σ^2) = σ := by simp [weight, Real.sqrt_sq hσ]
  have hbase := calls_bound (ν := ν) (σ := σ) (Δ := Δ) hL hM hε
  change _ ≤ T + Z^2/(ε^2/16) at hbase
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  by_cases hJ : J = 0
  · have hz : Z = σ := by simp [Z,totalWeight,hJ,ha]
    have ht : T = 1 := by simp [T,hJ]
    rw [hz,ht] at hbase
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have he : σ^2/(ε^2/16) = 16*A := by dsimp [A]; ring
    linarith [show 0 ≤ 256*G^2*B by positivity]
  have ht : T ≤ 32*D := steps_bound hJ
  have hη : 0 < η := by dsimp [η]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hν : 0 < ν := by linarith
  have hsqr : Real.sqrt (η^(2*ν)) = η^ν := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hη.le]; congr 1; ring
  have hw (j) (hj : j ∈ Finset.range J) : weight (multiplicity J j) (variance η M ν σ j) ≤
      K * min (a*r^j) (d*s^j) := by
    rw [mul_min_of_nonneg _ _ hK]
    apply le_min
    · apply (power_bound (ν := ν) (Finset.mem_range.mp hj) hη.le hM (min_le_left _ _)).trans_eq
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hsqr]
      dsimp only [K,T,a,r]; ring
    · apply (power_bound (ν := 0) (η := η) (M := 4*σ^2) (Finset.mem_range.mp hj) hη.le
        (by positivity) (by simp [variance])).trans_eq
      have hd : Real.sqrt (4*σ^2) = 2*σ := by rw [show 4*σ^2 = (2*σ)^2 by ring, Real.sqrt_sq (by positivity)]
      simp [K,T,d,s,Real.sqrt_mul (show 0 ≤ (2:ℝ)^J/2 by positivity),hd,mul_assoc]
  have hsum := Finset.sum_le_sum hw
  rw [← Finset.mul_sum] at hsum
  have hz : Z ≤ σ + K*(G*P) := by
    dsimp only [Z,totalWeight]
    rw [ha]
    exact add_le_add_right (hsum.trans (mul_le_mul_of_nonneg_left
      (peak_sum J (by dsimp [a]; positivity) (by dsimp [d]; positivity) hh) hK)) _
  have hk2 : K^2 = T/2 := Real.sq_sqrt (by positivity)
  have hz2 : Z^2 ≤ 2*σ^2 + T*G^2*P^2 := by
    have h := pow_le_pow_left₀ (total_nonneg ..) hz 2
    nlinarith only [h, sq_nonneg (σ-K*(G*P)), congrArg (fun z => z*(G*P)^2) hk2]
  have hp2 : P^2 = M^t*η*(2*σ)^(2-1/ν) := by
    dsimp only [P,a,d]
    rw [mul_pow, Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg hη.le _), mul_pow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
      ← Real.rpow_mul_natCast (Real.rpow_nonneg hη.le _), ← Real.rpow_mul hη.le,
      ← Real.rpow_mul_natCast (by positivity)]
    have e1 : (1/2:ℝ)*(t*(2:ℕ)) = t := by push_cast; ring
    have e2 : ν*(t*(2:ℕ)) = 1 := by dsimp [t]; field_simp
    have e3 : (1-t)*(2:ℕ) = 2-1/ν := by dsimp [t]; field_simp
    rw [e1,e2,e3,Real.rpow_one]
  have h2 : (2:ℝ)^(2-1/ν) ≤ 2 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 2-1/ν ≤ 1 by have := (one_le_div hν).2 hν1; linarith)).trans_eq
    exact Real.rpow_one _
  have hscale : T*G^2*P^2 ≤ (32*D)*G^2*(M^t*η*(2*σ^(2-1/ν))) := by
    rw [hp2,Real.mul_rpow (by norm_num) hσ]
    gcongr
  apply hbase.trans
  apply le_trans (add_le_add ht (div_le_div_of_nonneg_right (hz2.trans (add_le_add_right hscale _)) (by positivity)))
  have heq : D*η/ε^2 = Δ/(4*ε^3) := by dsimp [D,η]; field_simp
  calc _ = 32*D + 32*A + 1024*G^2*M^t*σ^(2-1/ν)*(D*η/ε^2) := by dsimp [A]; ring
       _ ≤ _ := by rw [heq]; dsimp [B,t]; ring_nf; linarith

end OracleTemplate.LevelAllocation

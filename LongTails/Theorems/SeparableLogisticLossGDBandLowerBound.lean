import LongTails.Theorems.SeparableLogisticLossGDStaircaseLowerBound

open LongTails.Setups.SeparableLogisticLossGD

namespace OracleTemplate.SeparableLogisticLossGDBandLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let n : ℝ := p.n
  let c := (p.R/p.γ)^2
  let K := ⌊c⌋₊-1
  let k : ℝ := K
  let C := k+n^2/((n-k)^2-k)
  let x := Real.log (1/(2*n*p.ε))/Real.log (4/(c-C))
  if 6<c ∧ 2^30*k^4≤n ∧ C<c ∧ c≤C+1/(128*n) then ⌊x/(1600*k)⌋₊^(K-1) else 0

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  intro p hp A hA b hb
  refine OracleTemplate.SeparableLogisticLossGDStaircaseLowerBound.result p hp A hA b
    (fun i=>(hb i).trans ?_)
  let n : ℝ := p.n
  let c := (p.R/p.γ)^2
  let K := ⌊c⌋₊-1
  let k : ℝ := K
  let C := k+n^2/((n-k)^2-k)
  let q := c-C
  let L := Real.log (1/(2*n*p.ε))
  let x := L/Real.log (4/q)
  by_cases h : 6<c ∧ 2^30*k^4≤n ∧ C<c ∧ c≤C+1/(128*n)
  swap
  · exact (ite_eq_right h : budget p i=0).le.trans (Nat.zero_le _)
  obtain ⟨cp,large,low,near⟩:=h
  have fl : 6≤⌊c⌋₊ := (Nat.le_floor_iff (by linarith only [cp])).mpr (by norm_num;linarith only [cp])
  have K5 : 5≤K := by dsimp only [K];omega
  have h5 : ((5:ℕ):ℝ)≤(K:ℝ) := Nat.cast_le.mpr K5
  have k5 : (5:ℝ)≤k := by rw [Nat.cast_ofNat] at h5;exact h5
  have ck : c<k+2 := by
    have hi:=Nat.lt_floor_add_one c
    have e : k=(⌊c⌋₊:ℝ)-1 := by dsimp only [k,K];rw [Nat.cast_sub (by omega)];norm_num
    linarith only [hi,e]
  have ksq : 25≤k^2 := by nlinarith only [k5]
  have k4a : 25*k^2≤k^4 := by nlinarith only [ksq,sq_nonneg k]
  have k4 : 125*k≤k^4 := by nlinarith only [k4a,k5,ksq]
  have k2 : k*(k+2)≤k^4 := by nlinarith only [k4a,k4,k5,ksq]
  have kp : 0<k := by linarith only [k5]
  have np : 0<n := by nlinarith only [large,k4,kp]
  have kn : k<n := by nlinarith only [large,k4,kp]
  have Kn : K<(p.n:ℕ) := by
    have z : (K:ℝ)<((p.n:ℕ):ℝ) := kn
    exact_mod_cast z
  have qp : 0<q := sub_pos.mpr low
  have qs : q≤1/(128*n) := by dsimp only [q];linarith only [near]
  have q1 : q<1 := qs.trans_lt ((div_lt_one (by positivity)).mpr (by nlinarith only [large,k4,kp,k5]))
  have lq : 0<Real.log (4/q) := Real.log_pos ((one_lt_div qp).mpr (by linarith only [q1]))
  have term : ⌊x/(1600*k)⌋₊^(K-1)≤
      (⌊L/(100*(max 4 ⌈4*c/(n-k)⌉₊:ℕ)*k*Real.log (2^22*k*c/min 1 q))⌋₊-1)^(K-1) := by
    apply Nat.pow_le_pow_left
    have M4 : max 4 ⌈4*c/(n-k)⌉₊=4 := max_eq_left (Nat.ceil_le.mpr (by
      rw [div_le_iff₀ (by linarith only [kn])]
      push_cast
      nlinarith only [ck,large,k4,kp,k5]))
    rw [M4,min_eq_right q1.le]
    by_cases t1 : x/(1600*k)<1
    · rw [Nat.floor_eq_zero.mpr t1];exact Nat.zero_le _
    have t1' : 1≤x/(1600*k) := not_lt.mp t1
    have xpos : 0<x := by
      have := (le_div_iff₀ (by positivity)).mp t1'
      linarith only [this,kp]
    have Lp : 0<L := by
      by_contra neg
      have : x≤0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp neg) lq.le
      linarith only [this,xpos]
    have arg : 2^22*k*c/q≤(4/q)^2 := by
      rw [div_pow,div_le_div_iff₀ qp (sq_pos_of_pos qp)]
      have kc : k*c≤k^4 := (mul_le_mul_of_nonneg_left ck.le kp.le).trans k2
      have nq : n*q≤1/128 := by
        have := mul_le_mul_of_nonneg_left qs np.le
        rwa [show n*(1/(128*n))=1/128 by field_simp] at this
      nlinarith only [kc,nq,large,qp,mul_le_mul_of_nonneg_right (show 2^22*(k*c)≤n/256 by linarith only [kc,large]) qp.le]
    have lg : Real.log (2^22*k*c/q)≤2*Real.log (4/q) := by
      have := Real.log_le_log (by positivity) arg
      rwa [Real.log_pow,Nat.cast_ofNat] at this
    have lpos : 0<Real.log (2^22*k*c/q) := Real.log_pos (by
      rw [one_lt_div qp]
      nlinarith only [q1,k5,cp])
    have Dle : 100*((4:ℕ):ℝ)*k*Real.log (2^22*k*c/q)≤800*k*Real.log (4/q) := by
      push_cast;nlinarith only [mul_le_mul_of_nonneg_left lg kp.le]
    have Dpos : 0<100*((4:ℕ):ℝ)*k*Real.log (2^22*k*c/q) := by positivity
    have big : 2*(x/(1600*k))≤L/(100*((4:ℕ):ℝ)*k*Real.log (2^22*k*c/q)) := by
      have e : 2*(x/(1600*k))=L/(800*k*Real.log (4/q)) := by dsimp only [x];field_simp;ring
      rw [e]
      exact div_le_div_of_nonneg_left Lp.le Dpos Dle
    have fl2 : ⌊x/(1600*k)⌋₊+1≤⌊L/(100*((4:ℕ):ℝ)*k*Real.log (2^22*k*c/q))⌋₊ := by
      apply Nat.le_floor
      push_cast
      have := Nat.floor_le (show 0≤x/(1600*k) by positivity)
      linarith only [this,big,t1']
    omega
  have cond : 2≤K ∧ (K:ℝ)≤(p.n:ℝ)-K ∧ (K:ℝ)+(p.n:ℝ)^2/(((p.n:ℝ)-K)^2-K)<(p.R/p.γ)^2 :=
    ⟨by omega,by change k≤n-k;nlinarith only [large,k4,kp],low⟩
  have sup:=Finset.le_sup (f:=fun r : ℕ=>
    let C := r+(p.n : ℝ)^2/(((p.n : ℝ)-r)^2-r)
    let q := min 1 ((p.R/p.γ)^2-C)
    let M := max 4 ⌈4*(p.R/p.γ)^2/((p.n : ℝ)-r)⌉₊
    if 2 ≤ r ∧ (r : ℝ) ≤ (p.n : ℝ)-r ∧ C < (p.R/p.γ)^2 then
      (⌊Real.log (1/(2*(p.n : ℝ)*p.ε))/(100*M*r*Real.log (2^22*r*(p.R/p.γ)^2/q))⌋₊-1)^(r-1)
    else 0) (Finset.mem_range.mpr Kn)
  have val : budget p i=⌊x/(1600*k)⌋₊^(K-1) := ite_eq_left ⟨cp,large,low,near⟩
  rw [val]
  refine (term.trans_eq ?_).trans sup
  exact (ite_eq_left cond).symm

end OracleTemplate.SeparableLogisticLossGDBandLowerBound

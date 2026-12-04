import LongTails.Proofs.SeparableLogisticIsotonic.CutGap

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutWidth

open LogisticRenewal.Thermal CutSlide CutDyadic CutGap

lemma dyadic_cover {x:ℝ} (xp:1≤x) :
    let j:=⌈Real.log x / Real.log 2⌉₊
    x≤(2:ℝ)^j ∧ (2:ℝ)^j≤2*x ∧ (j:ℝ)≤2*Real.log x+1 := by
  intro j
  have x0:=zero_lt_one.trans_le xp
  have lg:=Real.log_nonneg xp
  have l2:1/2≤Real.log 2:=by linarith only [Real.log_two_gt_d9]
  have lp:0<Real.log 2:=by linarith
  have one:=Nat.le_ceil (Real.log x/Real.log 2)
  have two:=Nat.ceil_lt_add_one (div_nonneg lg lp.le)
  change _≤(j:ℝ) at one
  change (j:ℝ)<_ at two
  have lo:Real.log x≤(j:ℝ)*Real.log 2:=(div_le_iff₀ lp).mp one
  have hi:=mul_le_mul_of_nonneg_right two.le lp.le
  rw [add_mul,div_mul_cancel₀ _ lp.ne',one_mul] at hi
  have pp:0<(2:ℝ)^j:=by positivity
  refine ⟨?_,?_,?_⟩
  · apply (Real.log_le_log_iff x0 pp).mp; simpa only [Real.log_pow] using lo
  · apply (Real.log_le_log_iff pp (by positivity)).mp
    rw [Real.log_pow,Real.log_mul (by norm_num) x0.ne'];linarith only [hi]
  · have sg:=mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg j (α:=ℝ))
    have dj: (j:ℝ)≤Real.log x/Real.log 2+1:=two.le
    have a:Real.log x/Real.log 2≤2*Real.log x:=by
      rw [div_le_iff₀ lp];nlinarith only [mul_le_mul_of_nonneg_left l2 lg]
    linarith only [dj,a]

lemma width {n ε t C E Y u:ℝ} (np:1≤n) (ep:0<ε) (tp:1≤t) (c1:1≤C) (ce:C≤E)
    (one:1≤Y) (pos:0<u) (room:Y*(1+1/u)^2≤C) :
    let h:=(2:ℝ)^(idx n ε t E)*n
    2*Real.log (262144*h*E)+1≤Y →
    (idx n ε t C:ℝ)-(idx n ε t E:ℝ) ≤ 2*Real.log (4*E)+2*Y*u+1 := by
  intro h ymax
  have np0:=zero_lt_one.trans_le np
  have h1:1≤h:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) np
  have e1:=c1.trans ce
  have hp:=zero_lt_one.trans_le h1
  have e0:=zero_lt_one.trans_le e1
  let x:=262144*h*E
  let j:=⌈Real.log x/Real.log 2⌉₊
  have xe:1≤x:=by dsimp [x];nlinarith only [one_le_mul_of_one_le_of_one_le h1 e1]
  obtain ⟨jlo,jhi,jd⟩:=dyadic_cover xe
  have jy:(j:ℝ)≤Y:=jd.trans ymax
  have b:2<2*Real.exp u:=by nlinarith only [Real.add_one_le_exp u,pos]
  have width: u≤2*Real.exp u-2:=by linarith only [Real.add_one_le_exp u,pos]
  have spend:(j:ℝ)*(1+1/(2*Real.exp u-2))^2≤C:=by
    apply le_trans _ room
    gcongr
  let s:=4*E*Real.exp (Y*u)
  have sf:1≤s:=by
    have ex:=Real.one_le_exp (show 0≤Y*u by positivity)
    dsimp only [s];nlinarith only [mul_le_mul e1 ex (by norm_num) e0.le]
  let k:=⌈Real.log s/Real.log 2⌉₊
  obtain ⟨klo,_,kl⟩:=dyadic_cover sf
  have cnt:131072*h*E≤(2:ℝ)^j-1:=by dsimp only [x] at jlo;linarith only [xe,jlo,one_le_mul_of_one_le_of_one_le h1 e1]
  have amp:(2*Real.exp u)^j≤131072*((2:ℝ)^k*h):=by
    rw [mul_pow,←Real.exp_nat_mul]
    have ex:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right jy pos.le)
    have a:=mul_le_mul jhi ex (Real.exp_pos _).le (by positivity)
    change 4*E*Real.exp (Y*u)≤(2:ℝ)^k at klo
    have m:=mul_le_mul_of_nonneg_right klo hp.le
    dsimp only [x] at a
    nlinarith only [a,m]
  have p:=supply_gap np ep tp c1 ce j k b spend cnt amp
  have cast:(idx n ε t C:ℝ)≤(idx n ε t E:ℝ)+(k:ℝ):=by exact_mod_cast p
  have log:Real.log s=Real.log (4*E)+Y*u:=by rw [show s=4*E*Real.exp (Y*u) from rfl,Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp]
  change (k:ℝ)≤2*Real.log s+1 at kl
  rw [log] at kl
  linarith only [cast,kl]

end LongTails.Proofs.SeparableLogisticIsotonic.CutWidth

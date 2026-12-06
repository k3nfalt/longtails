import LongTails.Proofs.SeparableLogisticRepeatedRank.Rank

open Real
namespace LongTails.Proofs.SeparableLogisticRepeatedRank

noncomputable def rank (u:ℝ):ℕ:=⌊u-2*(u^(1/3:ℝ))^2-2⌋₊

lemma calibrate (n:ℕ){c:ℝ}(large:1000≤min (n:ℝ) c):
    let u:=min (n:ℝ) c
    let v:=u^(1/3:ℝ)/2
    let r:=rank u
    let k:=n-r
    2≤r ∧ r<n ∧ u-2*(u^(1/3:ℝ))^2-3≤(r:ℝ) ∧ (r:ℝ)+4≤c ∧ 1≤v ∧
    (r:ℝ)≤v*(k:ℝ) ∧ 16*v^2≤c ∧ (r:ℝ)+8*v^2+1≤c:=by
  intro u v r k
  let a:=u^(1/3:ℝ)
  have up:0<u:=by linarith only [large]
  have ap:0<a:=rpow_pos_of_pos up _
  have au:a^3=u:=by
    dsimp only [a]
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul up.le]
    norm_num
  have a10:10≤a:=by
    by_contra! h
    have t:=pow_lt_pow_left₀ h ap.le (by decide:(3:ℕ)≠0)
    norm_num at t
    linarith only [t,au,large]
  have a2:100≤a^2:=by nlinarith only [pow_le_pow_left₀ (by norm_num:0≤(10:ℝ)) a10 2]
  have a3:10*a^2≤u:=by nlinarith only [au,mul_le_mul_of_nonneg_right a10 (sq_nonneg a)]
  have pos:0≤u-2*a^2-2:=by linarith only [a2,a3]
  have f:(r:ℝ)≤u-2*a^2-2:=Nat.floor_le pos
  have back:u-2*a^2-2<(r:ℝ)+1:=Nat.lt_floor_add_one _
  have r2:2≤r:=Nat.le_floor (by change (2:ℝ)≤u-2*a^2-2;linarith only [a3,a2])
  have un:u≤(n:ℝ):=min_le_left ..
  have uc:u≤c:=min_le_right ..
  have rn':(r:ℝ)<(n:ℝ):=by linarith only [un,f,a2]
  have rn:r<n:=by exact_mod_cast rn'
  have kd:(k:ℝ)=(n:ℝ)-(r:ℝ):=by dsimp only [k];rw [Nat.cast_sub rn.le]
  have ks:2*a^2≤(k:ℝ):=by linarith only [kd,un,f]
  have prod:=mul_le_mul_of_nonneg_left ks ap.le
  change 2≤r ∧ r<n ∧ u-2*a^2-3≤(r:ℝ) ∧ (r:ℝ)+4≤c ∧ 1≤a/2 ∧
    (r:ℝ)≤a/2*(k:ℝ) ∧ 16*(a/2)^2≤c ∧ (r:ℝ)+8*(a/2)^2+1≤c
  exact ⟨r2,rn,by linarith only [back],by linarith only [f,uc,a2],by linarith only [a10],
    by nlinarith only [prod,au,f,a2],by nlinarith only [a3,uc,a2],by nlinarith only [f,uc]⟩

lemma proportional (n:ℕ){c v:ℝ}(v1:1≤v)(large:16*v^2+16≤c)(excess:c+c/v≤(n:ℝ)):
    let r:=⌊c-8*v^2-2⌋₊
    let k:=n-r
    2≤r ∧ r<n ∧ c-8*v^2-3≤(r:ℝ) ∧ (r:ℝ)+4≤c ∧
    (r:ℝ)≤v*(k:ℝ) ∧ 16*v^2≤c ∧ (r:ℝ)+8*v^2+1≤c:=by
  intro r k
  have vv:=one_le_pow₀ v1 (n:=2)
  have vp:0<v:=zero_lt_one.trans_le v1
  have cp:0<c:=by linarith only [large,vv]
  have f:(r:ℝ)≤c-8*v^2-2:=Nat.floor_le (by linarith only [large,vv])
  have fl:c-8*v^2-2<(r:ℝ)+1:=Nat.lt_floor_add_one _
  have r2:2≤r:=Nat.le_floor (by change (2:ℝ)≤c-8*v^2-2;linarith only [large,vv])
  have rn':(r:ℝ)<(n:ℝ):=by linarith only [excess,f,div_pos cp vp,vv]
  have rn:r<n:=by exact_mod_cast rn'
  have kd:(k:ℝ)=(n:ℝ)-(r:ℝ):=by dsimp only [k];rw [Nat.cast_sub rn.le]
  have gap:c/v≤(k:ℝ):=by linarith only [excess,f,kd,vv]
  have cash: c≤(k:ℝ)*v:=(div_le_iff₀ vp).mp gap
  exact ⟨r2,rn,by linarith only [fl],by linarith only [f,vv],
    by nlinarith only [cash,f,vv],by linarith only [large],by linarith only [f]⟩

end LongTails.Proofs.SeparableLogisticRepeatedRank

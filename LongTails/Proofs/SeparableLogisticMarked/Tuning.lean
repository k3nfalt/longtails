import LongTails.Proofs.SeparableLogisticMarked.MarkedRecursion

namespace LongTails.Proofs.SeparableLogisticMarked
namespace RankThermal
noncomputable section

def scale (n:ℕ)(g m:ℝ):ℝ:=10^12*((n:ℝ)+1)/(g^2*m)
def stepB (n:ℕ)(g m:ℝ):ℝ:=(scale n g m)^(32*(n+1))
def logQ (n:ℕ)(g m:ℝ):ℝ:=128*((n:ℝ)+1)*Real.log (scale n g m)
def clock (n:ℕ)(g q:ℝ):ℕ:=
  ⌈(10000*((n:ℝ)+1)*(q+1))^n/((g/2)^2*(2-(g/2)^2))^(n/2)⌉₊+⌈4*(n:ℝ)/g^2⌉₊

lemma size (n:ℕ){v g q:ℝ}(big:10^12*((n:ℝ)+1)≤v)(gp:0<g)(gu:g≤1)(ig:1/g^2≤v)(qh:1≤q)
    (qu:q≤128*((n:ℝ)+1)*v):
    (clock n g q:ℝ)≤v^(32*(n+1)):=by
  have nr:0≤(n:ℝ):=by positivity
  have v1:1≤v:=by linarith only [big,nr]
  have vp:=zero_lt_one.trans_le v1
  have nv:(n:ℝ)+1≤v:=by linarith only [nr,big]
  have aa:10000*((n:ℝ)+1)*(q+1)≤v^4:=by
    have q2:q+1≤v^3:=by
      nlinarith only [qu,mul_le_mul_of_nonneg_right nv vp.le,mul_le_mul_of_nonneg_right (show 129≤v by linarith only [big,nr]) (sq_nonneg v),one_le_pow₀ v1 (n:=2)]
    nlinarith only [mul_le_mul (show 10000*((n:ℝ)+1)≤v by linarith only [big,nr]) q2 (by linarith only [qh]) vp.le]
  have ax:(10000*((n:ℝ)+1)*(q+1))^n≤v^(4*n):=by
    rw [pow_mul];exact pow_le_pow_left₀ (by positivity) aa n
  have inv:1/(g/2)^2≤v^2:=by
    have h:1/(g/2)^2=4*(1/g^2):=by field_simp;norm_num
    rw [h];nlinarith only [ig,mul_le_mul_of_nonneg_right (show 4≤v by linarith only [big,nr]) vp.le]
  have hh:1≤2-(g/2)^2:=by nlinarith only [mul_self_le_mul_self gp.le gu]
  have pos:0<(g/2)^2*(2-(g/2)^2):=mul_pos (by positivity) (zero_lt_one.trans_le hh)
  have sub:1/((g/2)^2*(2-(g/2)^2))≤v^2:=(one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (sq_nonneg _) hh)).trans inv
  have hdiv:(1/((g/2)^2*(2-(g/2)^2)))^(n/2)≤v^(2*n):=by
    rw [pow_mul];exact (pow_le_pow_left₀ (one_div_pos.mpr pos).le sub (n/2)).trans (pow_le_pow_right₀ (one_le_pow₀ v1) (Nat.div_le_self ..))
  let A:=(10000*((n:ℝ)+1)*(q+1))^n/((g/2)^2*(2-(g/2)^2))^(n/2)
  have an:0≤A:=by dsimp [A];positivity
  have al:A≤v^(6*n):=by
    rw [div_pow,one_pow] at hdiv
    have z:=mul_le_mul ax hdiv (one_div_nonneg.mpr (pow_nonneg pos.le _)) (by positivity)
    calc A=_:=show A=_ from (div_eq_mul_one_div ..)
         _≤_:=z
         _=v^(6*n):=by rw [←pow_add];congr 1;omega
  have bl:4*(n:ℝ)/g^2≤v^2:=by
    have h:4*(n:ℝ)/g^2=(4*(n:ℝ))*(1/g^2):=by ring
    rw [h,pow_two v];exact mul_le_mul (by linarith only [big,nr]) ig (by positivity) vp.le
  have sum:(clock n g q:ℝ)≤v^(6*n)+v^2+2:=by
    change ((⌈A⌉₊+⌈4*(n:ℝ)/g^2⌉₊:ℕ):ℝ)≤_;rw [Nat.cast_add]
    linarith only [Nat.ceil_lt_add_one an,Nat.ceil_lt_add_one (show 0≤4*(n:ℝ)/g^2 by positivity),bl,al]
  have a:v^(6*n)≤v^(6*n+2):=pow_le_pow_right₀ v1 (by omega)
  have b:v^2≤v^(6*n+2):=pow_le_pow_right₀ v1 (by omega)
  have k:1≤v^(6*n+2):=one_le_pow₀ v1
  have more:=mul_le_mul_of_nonneg_right (show 4≤v by linarith only [big,nr]) (pow_nonneg vp.le (6*n+2))
  rw [←pow_succ'] at more
  exact (show (clock n g q:ℝ)≤v^(6*n+2+1) by linarith only [sum,a,b,k,more]).trans (pow_le_pow_right₀ v1 (by omega))

lemma tune (n:ℕ){g m:ℝ}(gp:0<g)(gu:g≤1)(mp:0<m)(mu:m≤1):
    let B:=stepB n g m
    let q:=logQ n g m
    let θ:=1/B^3
    let S:=2*(n:ℝ)/g^2
    0<B ∧ 1≤q ∧ 64*q≤B*m*g^2 ∧ 2≤B*m ∧ -Real.log θ≤q ∧ Real.log (1+S*B)≤q ∧
      (n:ℝ)*(clock n g q:ℝ)*θ≤q/B ∧ (n:ℝ)*θ<m:=by
  intro B q θ S
  let v:=scale n g m
  let d:=32*(n+1)
  have nr:0≤(n:ℝ):=by positivity
  have g2:=sq_pos_of_pos gp
  have prod:=mul_pos g2 mp
  have one:g^2*m≤1:=(mul_le_of_le_one_right g2.le mu).trans (pow_le_one₀ gp.le gu)
  have eq:v*(g^2*m)=10^12*((n:ℝ)+1):=div_mul_cancel₀ _ prod.ne'
  have vp:0<v:=div_pos (by positivity) prod
  have big:10^12*((n:ℝ)+1)≤v:=by linarith only [eq,mul_le_of_le_one_right vp.le one]
  have v1:1≤v:=by linarith only [big,nr]
  have bp:0<B:=pow_pos vp d
  have b1:1≤B:=one_le_pow₀ v1
  have vb:v≤B:=le_self_pow₀ v1 (by dsimp only [d];omega : d≠0)
  have nv:(n:ℝ)≤B:=by linarith only [vb,big,nr]
  have lg:1/2≤Real.log v:=by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos vp)
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ vp];linarith only [big,nr]
  have qh:1≤q:=by change 1≤128*((n:ℝ)+1)*Real.log v;nlinarith only [lg,mul_nonneg nr (by linarith only [lg]:0≤Real.log v)]
  have qu:q≤128*((n:ℝ)+1)*v:=by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [Real.log_le_sub_one_of_pos vp]
  have inv:1/g^2≤v:=by rw [div_le_iff₀ g2];nlinarith only [eq,nr,mul_le_of_le_one_right (mul_nonneg vp.le g2.le) mu]
  have B2:v^2≤B:=pow_le_pow_right₀ v1 (show 2≤d by dsimp only [d];omega)
  have t:=mul_le_mul_of_nonneg_right B2 prod.le
  have ee:=congrArg (fun y:ℝ=>v*y) eq
  have warm:64*q≤B*m*g^2:=by nlinarith only [ee,t,qu,mul_nonneg nr vp.le,vp]
  have mass:2≤B*m:=by
    have h:=mul_le_of_le_one_right (mul_nonneg bp.le mp.le) (pow_le_one₀ gp.le gu (n:=2))
    linarith only [h,warm,qh]
  have s:S≤v^2:=by change 2*(n:ℝ)/g^2≤_;rw [div_eq_mul_one_div,pow_two v];exact mul_le_mul (by linarith only [big,nr]) inv (by positivity) vp.le
  have logBound:1+S*B≤v^(d+3):=by
    have z:=mul_le_mul_of_nonneg_right s bp.le
    change S*B≤v^2*v^d at z;rw [←pow_add,Nat.add_comm 2 d] at z
    have grow:=mul_le_mul_of_nonneg_right (show 2≤v by linarith only [big,nr]) (pow_nonneg vp.le (d+2))
    rw [←pow_succ'] at grow
    nlinarith only [z,grow,one_le_pow₀ v1 (n:=d+2)]
  have raw:=Real.log_le_log (show 0<1+S*B by dsimp only [S];positivity) logBound
  rw [Real.log_pow] at raw
  have dp:(d:ℝ)=32*((n:ℝ)+1):=by dsimp only [d];push_cast;ring
  have logs:Real.log (1+S*B)≤q:=by
    change _≤128*((n:ℝ)+1)*Real.log v
    push_cast at raw;rw [dp] at raw;nlinarith only [raw,lg,mul_nonneg nr (by linarith only [lg]:0≤Real.log v)]
  have heat:-Real.log θ≤q:=by
    change -Real.log (1/(v^d)^3)≤128*((n:ℝ)+1)*Real.log v
    rw [one_div,Real.log_inv,neg_neg,Real.log_pow,Real.log_pow,dp]
    norm_num;nlinarith only [lg,mul_nonneg nr (by linarith only [lg]:0≤Real.log v)]
  have tbound:(clock n g q:ℝ)≤B:=size n big gp gu inv qh qu
  have dust:(n:ℝ)*(clock n g q:ℝ)*θ≤q/B:=by
    dsimp only [θ];rw [mul_one_div,div_le_div_iff₀ (pow_pos bp _) bp]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul nv tbound (by positivity) bp.le) bp.le,mul_le_mul_of_nonneg_right qh (pow_nonneg bp.le 3)]
  have tiny:(n:ℝ)*θ<m:=by
    dsimp only [θ];rw [mul_one_div,div_lt_iff₀ (pow_pos bp _)]
    nlinarith only [mul_le_mul_of_nonneg_right mass (sq_nonneg B),nv,b1,mul_le_mul_of_nonneg_right b1 bp.le]
  exact ⟨bp,qh,warm,mass,heat,logs,dust,tiny⟩
end
end RankThermal

end LongTails.Proofs.SeparableLogisticMarked

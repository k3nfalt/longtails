import LongTails.Proofs.SeparableLogisticDimer.Choice
open Real
open LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison (box)
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section

def wanted (u c S:ℝ):ℝ:=min S (u*(1+log (c/u)+log (1+S/u)))

def horizon (u c S:ℝ):ℕ:=
  let k:=rank u c S
  min (⌊exp S⌋₊-4) ((clock c S k+(k-1)).choose (k-1))

lemma gain {u c S:ℝ}(uu:1024≤u)(uc:u≤c)(warm:2048*(1+log (256*c))≤S):
    wanted u c S≤512*log ((horizon u c S:ℝ)+5):=by
  let R:=rent c S
  let A:=capacity u c S
  let k:=rank u c S
  let d:=k-1
  let j:=clock c S k
  let X:=32*(c/A)*(S/A)
  obtain ⟨r1,ab,up,low,_,_,_,_,floor⟩:=choose uu uc warm
  change 1≤R at r1
  change 1024≤A at ab
  change 128*(k:ℝ)≤A at up
  change A≤256*(k:ℝ) at low
  change c*S≤512*(j:ℝ)*k at floor
  have cpos:0<c:=by linarith
  have upos:0<u:=by linarith
  have abp:0<A:=by linarith
  have rpos:0<R:=by linarith
  have kp:2≤k:=by exact_mod_cast (by linarith only [ab,low]:2≤(k:ℝ))
  have dcast:(d:ℝ)=(k:ℝ)-1:=by dsimp [d];rw [Nat.cast_sub (show 1≤k by omega)];simp
  have dr:0<(d:ℝ):=by exact_mod_cast (show 0<d by dsimp only [d];omega)
  have len:A≤512*(d:ℝ):=by
    rw [dcast]
    have h:2≤(k:ℝ):=by exact_mod_cast kp
    linarith only [low,h]
  have s1:4≤S:=by linarith only [warm,log_nonneg (show 1≤256*c by linarith only [uu,uc])]
  have sp:0<S:=by linarith
  have xp:0<X:=by dsimp [X];positivity
  have ks:(k:ℝ)≤(A/128):=by linarith only [up]
  have js:X*(d:ℝ)≤j:=by
    dsimp only [X];rw [show 32*(c/A)*(S/A)*(d:ℝ)=(32*(d:ℝ)*(c*S))/A^2 by ring]
    apply (div_le_iff₀ (sq_pos_of_pos abp)).mpr
    have f:=mul_le_mul_of_nonneg_left floor (show 0≤32*(d:ℝ) by positivity)
    have sq:=pow_le_pow_left₀ (show 0≤128*(k:ℝ) by positivity) up 2
    have z:=mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg j)
    have a0:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg k)
    rw [dcast] at f ⊢
    nlinarith only [f,z,a0]
  have big:=box (d:=d) xp.le js
  let N:ℕ:=(j+d).choose d
  have Np:0<(N:ℝ):=(pow_pos xp d).trans_le big
  have lg: (d:ℝ)*log X≤log (N:ℝ):=by simpa only [log_pow] using log_le_log (pow_pos xp d) big
  have budget:wanted u c S≤512*((d:ℝ)*log X):=by
    by_cases v:u≤S/R
    · have eqA:A=u:=min_eq_left v
      have one:u*R≤S:=(le_div_iff₀ rpos).mp v
      have sy:1≤S/u:=(one_le_div upos).mpr ((le_mul_of_one_le_right upos.le r1).trans one)
      have bigX:exp 1*(c/u)*(1+S/u)≤X:=by
        have e:exp 1≤3:=le_of_lt (lt_trans exp_one_lt_d9 (by norm_num))
        dsimp only [X];rw [eqA]
        have sum:1+S/u≤2*(S/u):=by linarith only [sy]
        nlinarith only [mul_le_mul e sum (show 0≤1+S/u by positivity) (by norm_num:0≤(3:ℝ))
          |> (fun h=>mul_le_mul_of_nonneg_left h (show 0≤c/u by positivity)),mul_nonneg (show 0≤c/u by positivity) (show 0≤S/u by positivity)]
      have logX:=log_le_log (by positivity) bigX
      rw [log_mul (by positivity) (by positivity),log_mul (exp_pos _).ne' (div_pos cpos upos).ne',log_exp] at logX
      have nn:0≤1+log (c/u)+log (1+S/u):=by
        linarith only [log_nonneg ((one_le_div upos).mpr uc),log_nonneg (show 1≤1+S/u by linarith only [sy])]
      apply (min_le_right ..).trans
      nlinarith only [mul_le_mul_of_nonneg_right (eqA ▸ len : u≤512*(d:ℝ)) nn,mul_le_mul_of_nonneg_left logX dr.le]
    · have eqA:A=S/R:=min_eq_right (le_of_not_ge v)
      have au:A≤u:=min_le_left ..
      have sc:S≤c:=by
        by_contra! bad
        have l:log (c/S)≤0:=log_nonpos (div_nonneg cpos.le sp.le) ((div_le_one sp).mpr bad.le)
        have eR:R=1:=by dsimp [R,rent];rw [max_eq_left l];ring
        rw [eR,div_one] at eqA;linarith only [eqA,au,uc,bad]
      have frac:(c/S)≥1:=(one_le_div sp).mpr sc
      have eqR:R=1+log (c/S):=by dsimp [R,rent];rw [max_eq_right (log_nonneg frac)]
      have eX:3*(c/S)≤X:=by
        dsimp only [X];rw [eqA]
        have rr:=one_le_pow₀ r1 (n:=2)
        have z:=mul_le_mul_of_nonneg_right rr (show 0≤c/S by positivity)
        field_simp [sp.ne',rpos.ne'] at z ⊢
        nlinarith only [z,frac,mul_nonneg cpos.le (sq_nonneg R),cpos]
      have cX:(exp 1)*(c/S)≤X:=(mul_le_mul_of_nonneg_right (exp_one_lt_d9.le.trans (by norm_num)) (by positivity)).trans eX
      have lX:=log_le_log (by positivity) cX
      rw [log_mul (exp_pos _).ne' (div_pos cpos sp).ne',log_exp,←eqR] at lX
      apply (min_le_left ..).trans
      have eq:S=A*R:=by rw [eqA];field_simp
      nlinarith only [eq,mul_le_mul_of_nonneg_right len rpos.le,mul_le_mul_of_nonneg_left lX dr.le]
  have target:wanted u c S≤512*log (N:ℝ):=by linarith only [lg,budget]
  change wanted u c S≤512*log (((min (⌊exp S⌋₊-4) N:ℕ):ℝ)+5)
  rcases le_total (⌊exp S⌋₊-4) N with h|h
  · rw [min_eq_left h]
    have ege:4≤exp S:=by linarith only [add_one_le_exp S,s1]
    have fl:4≤⌊exp S⌋₊:=Nat.le_floor (by exact_mod_cast ege)
    have z:exp S≤((⌊exp S⌋₊-4:ℕ):ℝ)+5:=by
      rw [Nat.cast_sub fl];push_cast;linarith only [Nat.lt_floor_add_one (exp S)]
    have low:=log_le_log (exp_pos S) z
    rw [log_exp] at low
    have w:wanted u c S≤S:=min_le_left ..
    linarith only [low,s1,w]
  · rw [min_eq_right h]
    have lh:=log_le_log Np (show (N:ℝ)≤N+5 by linarith)
    linarith only [target,lh]
end
end LongTails.Proofs.SeparableLogisticDimer

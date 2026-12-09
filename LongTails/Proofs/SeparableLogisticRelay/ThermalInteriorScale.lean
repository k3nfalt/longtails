import LongTails.Proofs.SeparableLogisticRelay.RelayTrancheScale

namespace LogisticUniformCollision.ShortSeed

open Real

lemma scaling {H c B:ℝ} (hb:10^120≤H) (deep:10^10*exp (2*10^31)≤log H)
    (hc:H≤c) (cap:c≤H^4) (cold:c≤10^28*B) (hot:10^34*B≤c*log H) :
    let δ:=10^28/c;let j:=Nat.log 2 ⌊(H/10^30)/10^6⌋₊;let T:ℝ:=2^j;let M:=⌊c/10000⌋₊
    80≤j ∧ 10^80≤B ∧ 1≤B*δ ∧ 1000*(B*δ)≤log T ∧ 1000*log B≤T ∧
    10^6*(B*δ)*T≤B ∧ 10^8≤c*δ ∧ 10^7*exp (1800*c*δ)≤log B ∧
    (M:ℝ)≤c/10000 ∧ ⌊c*H/10^42⌋₊≤M*2^j ∧ 3*(1+100*((B*δ)*T))<H^2 :=by
  intro δ j T M
  have hp:0<H:=by linarith only [hb]
  have cp:0<c:=hp.trans_le hc
  have bp:0<B:=by linarith only [cold,cp]
  have n1:0<(10:ℝ)^28:=by norm_num
  have two:2^120≤H/10^30:=by norm_num at hb ⊢;linarith only [hb]
  have coarse:10^25*(H/10^30)≤c:=by linarith only [hc,hp]
  obtain ⟨j0,jt,m0,mhard,_⟩:=LogisticUniformRelay.pick two le_rfl coarse
  change 10^6*T≤H/10^30 at jt
  change ⌊c*(H/10^30)/10^12⌋₊≤M*2^j at mhard
  have tp:0<T:=by dsimp only [T];positivity
  have T1:1≤T:=one_le_pow₀ (by norm_num)
  have scaledδ:c*δ=10^28:=by dsimp only [δ];field_simp
  have bt:1≤B*δ:=by apply (mul_le_mul_iff_left₀ cp).mp;nlinarith only [cold,congrArg (fun z:ℝ=>z*B) scaledδ]
  have band:10^6*(B*δ)≤log H:=by
    apply (mul_le_mul_iff_left₀ cp).mp;nlinarith only [hot,congrArg (fun z:ℝ=>z*B) scaledδ]
  have tu:T≤H/10^36:=by linarith only [jt]
  let n:=⌊(H/10^30)/10^6⌋₊
  have nr:(n:ℝ)<2*T:=by
    have g:n<2^(j+1):=Nat.lt_pow_succ_log_self (by decide) n
    rw [pow_succ,mul_comm] at g;change (n:ℝ)<2*(2:ℝ)^j;exact_mod_cast g
  have nf:H/10^36<(n:ℝ)+1:=by
    have z:=Nat.lt_floor_add_one ((H/10^30)/10^6)
    change (H/10^30)/10^6<(n:ℝ)+1 at z;linarith only [z]
  have tl:H/10^37≤T:=by linarith only [nf,nr,T1]
  have lh:1000≤log H:=by linarith only [deep,Real.add_one_le_exp (2*(10:ℝ)^31)]
  have ten:=log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
  have tlog:=log_le_log (div_pos hp (by norm_num)) tl
  rw [log_div hp.ne' (by norm_num),log_pow] at tlog
  have bbase:H/10^28≤B:=(div_le_iff₀ n1).mpr (by linarith only [cold,hc])
  have blog:=log_le_log (div_pos hp n1) bbase
  rw [log_div hp.ne' (by norm_num),log_pow] at blog
  have Hwide:10^42*log H≤H:=by
    have z:=log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ)<10^43))
    rw [log_div hp.ne' (by norm_num),log_pow] at z
    norm_num only [Nat.cast_ofNat] at z
    linarith only [z,ten,hb]
  have Blim:B≤c*H:=by nlinarith only [hot,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) cp.le,bp,cp]
  have ub:=log_le_log bp Blim
  rw [log_mul cp.ne' hp.ne'] at ub
  have clog:=log_le_log cp cap
  rw [log_pow] at clog
  have btL:log B≤5*log H:=by norm_num only [Nat.cast_ofNat] at clog;linarith only [clog,ub]
  have deep':exp (1800*c*δ)≤exp (2*10^31):=exp_le_exp.mpr (by nlinarith only [scaledδ])
  have Hnorm:10^36*T≤c:=by linarith only [tu,hc]
  have dT:10^6*δ*T≤1:=by
    apply (mul_le_mul_iff_left₀ cp).mp
    nlinarith only [congrArg (fun z:ℝ=>z*T) scaledδ,Hnorm,tp]
  have price:c*H/10^42=c*(H/10^30)/10^12:=by ring
  have bt0:0≤B*δ:=by linarith only [bt]
  have bl:B*δ≤H/1000:=by linarith only [band,Hwide,lh,hp]
  have H1:T≤H:=by linarith only [tu,hp]
  have prod:3*(1+100*((B*δ)*T))<H^2:=by
    nlinarith only [mul_le_mul bl H1 tp.le (by linarith only [hp]:0≤H/1000),
      mul_self_le_mul_self (by norm_num : (0:ℝ)≤100) (show 100≤H by linarith only [hb])]
  norm_num only [Nat.cast_ofNat] at blog tlog
  refine ⟨j0,by linarith only [bbase,hb],bt,by linarith only [band,tlog,ten,lh],
    by linarith only [btL,Hwide,tl,hp],by nlinarith only [mul_le_mul_of_nonneg_left dT bp.le],
    by linarith only [scaledδ],by linarith only [deep',deep,blog,ten,Real.exp_pos (1800*c*δ),Real.add_one_le_exp (2*(10:ℝ)^31)],
    m0,price ▸ mhard,prod⟩

end LogisticUniformCollision.ShortSeed

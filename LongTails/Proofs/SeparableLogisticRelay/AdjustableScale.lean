import LongTails.Proofs.SeparableLogisticRelay.AdjustableDyadic
import LongTails.Proofs.SeparableLogisticRelay.AdjustableFromZero
namespace LogisticUniformCollision.Adjustable
open Real Set
noncomputable def equipment:ℝ:=10^40
noncomputable def thermostat (H v:ℝ):=log H/(100*v)
lemma budget {B c H:ℝ} (ln:10^6≤log H) (hh:0<H) (hc:H≤c) (cu:c≤H^2)
    (av:2000*log H≤B*(equipment/c)) (hv:(200*(B*(equipment/c)))^2000≤H):
    Numerics H c B equipment (thermostat H (B*(equipment/c))) (depth H) (rounds c):=by
  let A:=equipment;let v:=B*(A/c);let κ:=thermostat H v;let j:=depth H;let T:ℝ:=2^j
  change Numerics H c B A κ j (rounds c)
  have cp:0<c:=hh.trans_le hc
  have ap:0<A:=by norm_num [A,equipment]
  have vp:2000≤v:=by change 2000*log H≤v at av;linarith only [av,ln]
  have pos:0<v:=by linarith only [vp]
  have bp:0<B:=pos_of_mul_pos_left pos (div_nonneg ap.le cp.le)
  have id:v*c=B*A:=by dsimp only [v];field_simp
  have eq: v*κ=log H/100:=by dsimp only [κ,thermostat];field_simp
  have kpos:0<κ:=div_pos (by linarith only [ln]) (by positivity)
  have ku:κ≤1/100:=by dsimp only [κ,thermostat];apply (div_le_iff₀ (by positivity)).mpr;linarith only [av,ln]
  obtain ⟨power,logs⟩:=power_budget (by linarith only [vp]:1≤v) hv
  have pv (k:ℕ) (bound:k≤30):(10:ℝ)^160*v^k≤H:=(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [vp]:1≤v) bound) (by positivity)).trans power
  have big:10^160≤H:=by simpa only [pow_zero,mul_one] using pv 0 (by decide)
  have v1:10^160*v≤H:=by simpa only [pow_one] using pv 1 (by decide)
  have cpv:10^160*v≤c:=v1.trans hc
  have A1000:10^8≤A:=by norm_num [A,equipment]
  have AA:A=10^40:=rfl
  have room:10^6*A≤c:=by rw [AA];linarith only [big,hc]
  have bc:c≤B*A:=by nlinarith only [id,mul_le_mul_of_nonneg_right vp cp.le,cp]
  have BB:10^50≤B:=by rw [AA] at bc;linarith only [big,hc,bc]
  have cap:B≤H^3:=by
    have vH:v≤H:=by nlinarith only [v1,pos]
    have b1:B≤v*c:=by rw [id,AA];nlinarith only [bp]
    exact b1.trans (by nlinarith only [mul_le_mul vH cu cp.le hh.le])
  obtain ⟨j0,tlo,tu,mu,dur⟩:=dice big hc
  change H/(3*10^90)≤T at tlo;change T≤H/10^90 at tu
  have tp:0<T:=by dsimp only [T];positivity
  have ti:=LogisticUniformRelay.adjustable_index_square j j0
  change (j:ℝ)^2≤T/10^10 at ti
  have jt:80≤(j:ℝ):=by exact_mod_cast j0
  have Uterm (k:ℕ) (sm:k≤30):(10:ℝ)^68*v^k≤T:=by linarith only [pv k sm,tlo,pow_nonneg pos.le k]
  have Jd:2*v*(j:ℝ)≤T/10^10:=by
    have vsize:=Uterm 2 (by decide)
    nlinarith only [sq_nonneg (2*10^5*v-(j:ℝ)/10^5),ti,vsize,sq_nonneg (j:ℝ)]
  have sumEq:v*(A*B) = v^2*c:=by rw [mul_comm A B,←id];ring
  have un:10^6*(2*v)*T≤B:=by
    apply (mul_le_mul_iff_left₀ ap).mp
    have upper:=mul_le_mul_of_nonneg_left (tu.trans (div_le_div_of_nonneg_right hc (by norm_num) : H/10^90≤c/10^90)) pos.le
    rw [←id,AA]
    nlinarith only [upper,mul_nonneg pos.le cp.le]
  have stiff:2≤total (periods c A)*κ:=by
    let M:=total (periods c A)
    have mass:c/12≤M*A:=(phase_size A1000 room).2.1
    have mpos:0≤M:=by dsimp only [M,total];positivity
    have scale:2*v≤M:=by rw [AA] at mass;nlinarith only [mass,cpv,pos]
    have kk:1≤v*κ:=by linarith only [eq,ln]
    change 2≤M*κ
    nlinarith only [mul_le_mul_of_nonneg_right scale kpos.le,kk]
  have lres:residue v≤1/10:=by
    have ll:=log_le_sub_one_of_pos (div_pos pos (by norm_num : (0:ℝ)<100))
    rw [log_div pos.ne' (by norm_num)] at ll
    change 4*log v/v≤1/10;apply (div_le_iff₀ pos).mpr
    have log100:log 100≤10:=by rw [show (100:ℝ)=10^2 by norm_num,log_pow];norm_num only [Nat.cast_ofNat];have e:=log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2);have l:=log_le_log (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ)≤2^4);rw [log_pow] at l;norm_num only [Nat.cast_ofNat] at l;linarith only [l,e]
    linarith only [ll,log100,vp]
  have clear:T+10*log B≤B*(1/(20*A)):=by
    have logB:=log_le_log bp cap
    rw [log_pow] at logB;norm_num only [Nat.cast_ofNat] at logB
    have x:T+10*log B≤c/10^85:=by linarith only [tu,logB,av,v1,hc,hh,pos]
    apply x.trans;rw [AA]
    nlinarith only [bc,AA,id,cp]
  have size:200000*A≤c:=by rw [AA];linarith only [big,hc]
  have hpay:(rounds c:ℝ)*(50/c)≤2/100:=by
    rw [← mul_div_assoc,div_le_iff₀ cp];linarith only [mu,cp]
  have uh:8*(v*κ)≤log (T/160):=by
    have cT:H≤(3*10^90)*T:=by linarith only [tlo]
    have logt:=log_le_log hh cT
    rw [log_mul (by norm_num) tp.ne'] at logt
    have log10:log (10:ℝ)≤9:=by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    have log3:log (3:ℝ)≤2:=by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    have log160:log (160:ℝ)≤159:=by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<160)]
    rw [log_mul (by norm_num) (by norm_num),log_pow] at logt
    rw [log_div tp.ne' (by norm_num)];norm_num only [Nat.cast_ofNat] at logt
    linarith only [eq,ln,log10,log3,log160,logt]
  have maxδ:(2*A/c)*(1+T)≤1:=by rw [div_mul_eq_mul_div,div_le_one cp,AA];nlinarith only [tu,hc,big]
  have bnoise:exp (-B/1000)≤κ/128:=by
    rw [neg_div,exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    have ek:=add_one_le_exp (B/1000)
    have Bv:1000*v≤B:=by
      apply (mul_le_mul_iff_left₀ ap).mp
      rw [←id]
      have q:1000*A≤c:=by linarith only [room,ap]
      nlinarith only [mul_le_mul_of_nonneg_right q pos.le]
    nlinarith only [mul_le_mul_of_nonneg_right ek kpos.le,mul_le_mul_of_nonneg_right Bv kpos.le,eq,ln,kpos]
  have available:1≤(κ/128)*(T/300):=by
    have sz:=Uterm 1 (by decide);rw [pow_one] at sz
    nlinarith only [mul_le_mul_of_nonneg_right sz kpos.le,eq,ln]
  exact ⟨by linarith only [big],A1000,room,stiff,⟨kpos,ku⟩,cu,BB,cap,av,lres,j0,
    Jd,un,by nlinarith only [Uterm 9 (by decide),pow_pos pos 9],clear,size,hpay,by linarith only [eq,ln],
    by linarith only [eq,logs,ln],uh,maxδ,bnoise,available⟩
end LogisticUniformCollision.Adjustable

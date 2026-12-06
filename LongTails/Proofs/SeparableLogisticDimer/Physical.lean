import LongTails.Proofs.SeparableLogisticDimer.Bank
import LongTails.Proofs.SeparableLogisticDimer.Rows
import LongTails.Proofs.SeparableLogisticPairedClock.Temperature
import LongTails.Proofs.SeparableLogisticPairedClock.Rows
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Proofs.SeparableLogisticPairedClock
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section

lemma physical {p:Params}{k N t j:ℕ} (kp:0<k)(hn:2*k+N=(p.n:ℕ))(hnn:2*k≤N)
    {c g Q:ℝ}(cp:64≤c)(space:16*(k:ℝ)≤c)(gp:0<g)(price:c*g^2=1)
    (margin:p.R*g=p.γ)(rp:0<p.R)(ep:0<p.ε)(eu:p.ε<Real.log 2)
    (q0:1024≤Q)(qc:c≤Q)(risk:(p.n:ℝ)*p.ε*Q^12≤1)(tq:(t:ℝ)+4≤Q)
    (count:t≤(j+(k-1)).choose (k-1))
    (paid:4*(1/Q^2)≤((1-8*(k:ℝ)/c)^2)^j*((k:ℝ)/c)^(k-1)*(1/(64*c)))
    (B:ℝ)(bp:0<B):
    ∃D:Instance p,∀z≤t,p.ε<loss D.val ((stoppedStep D.val (B*(p.n:ℝ)/p.R^2))^[z] 0):=by
  classical
  let :NeZero k:=⟨kp.ne'⟩
  let r:=2*k
  let e:=index r k rfl
  let M:=mate r k rfl
  let T:=fun i=>e (flip (e.symm i))
  let G:=rows M T c
  let P:=1-4*(r:ℝ)/c
  let a:=(r:ℝ)/c
  let D:=1/(64*c)
  let A:=fun i:ℕ=>e ((Fin.ofNat k i),false)
  let U:=fun i:ℕ=>e ((Fin.ofNat k i),true)
  have cp':0<c:=by linarith
  have kre:1≤(k:ℝ):=by exact_mod_cast kp
  have rk:2≤(r:ℝ):=by dsimp only [r];push_cast;linarith only [kre]
  have space':8*(r:ℝ)≤c:=by dsimp only [r];push_cast;linarith only [space]
  have p0:1/2≤P:=by dsimp only [P];have z:4*(r:ℝ)/c≤1/2:=(div_le_iff₀ cp').mpr (by linarith only [space']);linarith only [z]
  have p1:P≤1:=by dsimp only [P];linarith only [div_nonneg (show 0≤4*(r:ℝ) by positivity) cp'.le]
  have an:0≤a:=by dsimp [a];positivity
  have au:a≤P:=by apply le_trans _ p0;dsimp only [a];rw [div_le_iff₀ cp'];linarith only [space',rk]
  have ti:Function.Involutive T:=by intro i;dsimp only [T];rw [e.symm_apply_apply,flip_inv,e.apply_symm_apply]
  have tn i:T i≠i:=fun eq=>flip_ne (e.symm i) (by simpa only [T,e.symm_apply_apply] using congrArg e.symm eq)
  obtain ⟨net,strong,weak⟩:=network M T (involutive r k rfl) ti (different r k rfl) tn (c:=c) (by linarith only [rk]) space'
  have se i:G (A i) (U i)≤ -P:=by
    simpa only [A,U,G,M,e,P,mate_tag] using strong (A i)
  have we i:G (U i) (A (i+1))≤ -a:=by
    have zz:Fin.ofNat k i+1=Fin.ofNat k (i+1):=by
      apply Fin.ext;change (i%k+(1%k))%k=(i+1)%k;exact (Nat.add_mod ..).symm
    simpa only [G,U,A,T,flip,a,e.symm_apply_apply,zz] using weak (U i)
  let pos:=fun i:Fin r=>(e.symm i).1.val
  have pa i (hi:i≤k-1):pos (A i)=i:=by simp [pos,A,Fin.ofNat,Nat.mod_eq_of_lt (show i<k by omega)]
  have pb i (hi:i≤k-1):pos (U i)=i:=by simp [pos,U,Fin.ofNat,Nat.mod_eq_of_lt (show i<k by omega)]
  let v:=fun i:Fin r=>if i=A 0 then D/2 else 0
  have vn i:0≤v i:=by dsimp only [v,D];split <;> positivity
  obtain ⟨l,ll,_,good⟩:=bank net (by linarith only [p0] : 0≤P) p1 an au A U se we net.symmetric pos pa pb (k-1) j 0 (by omega) v vn
  have tak:(l.take t).length=t:=by simp [List.length_take,count.trans ll]
  have hp:(k:ℝ)/c≤P*a:=by
    have z:=mul_le_mul_of_nonneg_right p0 an
    dsimp only [a,r] at z ⊢;push_cast at z ⊢;convert z using 1;ring
  have vk:v (A 0)=D/2:=by simp [v]
  have price':2*(1/Q^2)≤(P^2)^j*(P*a)^(k-1)*v (A 0):=by
    rw [vk]
    have eq:P=1-8*(k:ℝ)/c:=by dsimp [P,r];push_cast;ring
    rw [←eq] at paid
    have z:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp (k-1)) (pow_nonneg (sq_nonneg P) j)
    have zz:=mul_le_mul_of_nonneg_right z (show 0≤D by dsimp [D];positivity)
    change 4*(1/Q^2)≤_*D at paid
    linarith only [zz,paid]
  have q1:1≤Q:=by linarith only [q0]
  have qp:=zero_lt_one.trans_le q1
  have nu:1≤N:=by omega
  have npos:0<(N:ℝ):=by exact_mod_cast nu
  have nr:(r:ℝ)≤N:=by exact_mod_cast hnn
  have ratio:2*(r:ℝ)/(N:ℝ)≤2:=(div_le_iff₀ npos).mpr (by linarith only [nr])
  have help:1+(1+2*(r:ℝ)/(N:ℝ))^2≤c:=by
    have z:=pow_le_pow_left₀ (by positivity:0≤1+2*(r:ℝ)/(N:ℝ)) (show 1+2*(r:ℝ)/(N:ℝ)≤3 by linarith only [ratio]) 2
    linarith only [z,cp]
  obtain ⟨s1,gap,fit,ds,d1,d0,room⟩:=Geometry.geometry rk (by exact_mod_cast nu) price
    (show 3*(r:ℝ)-1≤c by linarith only [space',rk]) help (show 1/Q^2≤1 from (div_le_one (sq_pos_of_pos qp)).mpr (one_le_pow₀ q1))
  have geo:=Geometry.allStep hn (show 2≤2*k by omega) nu net (A 0) (l.take t) (pivots_take _ (pivots_mono _ price' _ _ good)) gp
    ((le_div_iff₀ (by norm_num:0<(64:ℝ))).mpr (by nlinarith only [price,mul_le_mul_of_nonneg_right cp (sq_nonneg g)]))
    s1 gap fit ds d1 d0 margin rp ep eu q0
    (show 1≤(1/c)*Q by rw [one_div_mul_eq_div];exact (one_le_div cp').mpr qc)
    (show 1/c≤1 from (div_le_one cp').mpr (by linarith only [cp])) (by simpa only [tak] using tq)
    risk (by nlinarith only [space',qc,q0,sq_nonneg (Q-1)])
    (by rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)];nlinarith only [qc,mul_le_mul_of_nonneg_right q0 qp.le]) room B bp
  simpa only [tak] using geo
end
end LongTails.Proofs.SeparableLogisticDimer

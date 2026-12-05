import LongTails.Proofs.SeparableLogisticNestedPair.FiveRows
import LongTails.Proofs.SeparableLogisticShiftedShape

namespace LongTails.Proofs.SeparableLogisticNestedPair.FiveGram
open LongTails.Proofs.SeparableLogisticMixedEpoch
open LongTails.Proofs.SeparableLogisticShiftedShape (Scale)
open LongTails.Proofs.SeparableLogisticShiftedScale (frame)
open LongTails.Setups.SeparableLogisticLossGD
noncomputable section

lemma sourceParameters {N y z : ℝ} (N0:100≤N) (ys:y∈Set.Icc (0:ℝ) (1/64))
    (zs:z∈Set.Icc (0:ℝ) (1/64)) :
    let v:=32/(95*N-8+8*(y+z))
    1/(4*N)≤v ∧ v≤1/N ∧ 0<v ∧ v≤1/100 ∧
      |v*(y-z)/N|≤1/64 := by
  intro v
  have np:0<N:=by linarith
  have den:0<95*N-8+8*(y+z):=by linarith only [N0,ys.1,zs.1]
  have hi:v≤1/N:=by dsimp only [v];rw [div_le_div_iff₀ den np];linarith only [N0,ys.1,zs.1]
  have lo:1/(4*N)≤v:=by dsimp only [v];rw [div_le_div_iff₀ (by positivity) den];linarith only [ys.2,zs.2,N0]
  have vn:0<v:=div_pos (by norm_num) den
  have vs:v≤1/100:=hi.trans (one_div_le_one_div_of_le (by norm_num) N0)
  have dif:|y-z|≤1/64:=abs_le.mpr ⟨by linarith only [ys.1,zs.2],by linarith only [ys.2,zs.1]⟩
  refine ⟨lo,hi,vn,vs,?_⟩
  rw [abs_div,abs_mul,abs_of_nonneg vn.le,abs_of_nonneg np.le,div_le_iff₀ np]
  nlinarith only [mul_le_mul_of_nonneg_left dif vn.le,vs,N0]

lemma frameRoom {δ r a β κ : ℝ} (S:Scale δ r a) (hb:|β|≤1) (hk:|κ|≤1) :
    (frame δ r β κ).z ≤ 1-δ/4 := by
  have dist:=S.lip hb hk (by norm_num : |(0:ℝ)|≤1) (by norm_num : |(0:ℝ)|≤1)
    zero_le_one (by simpa using hb) (by simpa using hk)
  have z:=S.base_diag.2
  have s:δ^2≤δ/10000000:=by nlinarith only [mul_le_mul_of_nonneg_left S.tiny S.pos.le]
  nlinarith only [(abs_le.mp dist.diag).2,z,s]

lemma feeBounds {δ r a β κ v : ℝ} (S:Scale δ r a) (hb:|β|≤1) (hk:|κ|≤1)
    (vn:0≤v) (vmax:v≤1/100) :
    let f:=frame δ r β κ
    let u:=-2+25*v/8
    let A:=weighted f (1+v) (1-u)
    0≤A ∧ A≤11/δ := by
  intro f u A
  have kind := (S.bounds hb hk).1
  change LongTails.Proofs.SeparableLogisticMixedGates.Box f δ at kind
  have dist:=S.lip hb hk (by norm_num : |(0:ℝ)|≤1) (by norm_num : |(0:ℝ)|≤1)
    zero_le_one (by simpa using hb) (by simpa using hk)
  have ss : 99*δ≤f.s:=by
    have low:=S.base_schur.1
    have sq:δ^2≤δ/10000000:=by nlinarith only [mul_le_mul_of_nonneg_left S.tiny S.pos.le]
    change 99*δ≤(frame δ r β κ).s
    nlinarith only [low,sq,(abs_le.mp dist.schur).1]
  have fap:0≤f.a:=by rw [kind.angle];linarith only [S.tiny]
  have fau:f.a≤1:=by rw [kind.angle];linarith only [S.pos]
  have un: -2≤u ∧ u≤ -1:=by dsimp only [u];constructor <;> linarith
  have t0:0≤1+v:=by linarith
  have t1:1+v≤101/100:=by linarith
  have sum:0≤f.b+f.k*(1+f.a):=add_nonneg (by linarith only [kind.first.1]) (mul_nonneg (by linarith only [kind.multiple.1]) (by linarith))
  have su:f.b+f.k*(1+f.a)≤17:=by nlinarith only [kind.first.2,mul_le_mul kind.multiple.2 (show 1+f.a≤2 by linarith) (by linarith only [fap]:0≤1+f.a) (by norm_num:0≤(8:ℝ))]
  have p: 0≤top f (1+v) (1-u):=by dsimp only [top];nlinarith only [un.2,mul_nonneg t0 sum]
  have ph:top f (1+v) (1-u)≤21:=by dsimp only [top];nlinarith only [un.1,mul_le_mul t1 su sum (by norm_num : 0≤(101/100:ℝ))]
  have ps:(top f (1+v) (1-u))^2≤441:=by nlinarith only [sq_le_sq' (by linarith only [p]:-(21:ℝ)≤top f (1+v) (1-u)) ph]
  have sp:0<f.s:=by linarith only [ss,S.pos]
  have fa:1-f.a=δ:=by rw [kind.angle];ring
  have ah:(top f (1+v) (1-u))^2/f.s≤5/δ:=by
    apply (div_le_div_iff₀ sp S.pos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right ps S.pos.le,ss,S.pos]
  have ap:0≤A:=by dsimp only [A,weighted];rw [fa];exact add_nonneg (div_nonneg (by positivity) S.pos.le) (div_nonneg (sq_nonneg _) sp.le)
  have tn:(1+v)^2≤3:=by nlinarith only [sq_le_sq' (by linarith only [t0]:-(101/100:ℝ)≤1+v) t1]
  refine ⟨ap,?_⟩
  have x : 2*(1+v)^2/δ+5/δ≤11/δ := by rw [←add_div,div_le_div_iff_of_pos_right S.pos];linarith
  dsimp only [A,weighted];rw [fa];linarith only [ah,x]

lemma bounds {δ r a β κ v c : ℝ} (S:Scale δ r a) (hb:|β|≤1) (hk:|κ|≤1)
    (vn:0≤v) (vmax:v≤1/100) (cap:1000≤c*δ) :
    let f:=frame δ r β κ
    let u:=-2+25*v/8
    let A:=weighted f (1+v) (1-u)
    let K:=chosen c A v
    1/c≤K ∧ K≤4/c ∧ 0<K ∧ K≤δ/200 ∧ K≤1/2 ∧ 0<1-K*v^2 ∧
    f.z≤1-6*K ∧ price f K v u=c := by
  intro f u A K
  have cp:0<c:=pos_of_mul_pos_left (by linarith only [cap]:0<c*δ) S.pos.le
  have c16:16≤c:=by nlinarith only [cap,mul_le_mul_of_nonneg_left S.tiny cp.le,cp]
  have ⟨ap,fee⟩:=feeBounds S hb hk vn vmax
  change 0≤A at ap
  change A≤11/δ at fee
  have aa:A≤c/2:=fee.trans ((div_le_iff₀ S.pos).mpr (by nlinarith only [cap]))
  have v2:v^2≤1:=by nlinarith only [sq_le_sq' (by linarith : -(1:ℝ)≤v) (by linarith : v≤1)]
  obtain ⟨kp,ku,_,scale,pr⟩ := chosen_price c16 ⟨ap,aa⟩ v2
  change 0<K at kp;change K≤4/c at ku;change 0<1-K*v^2 at scale;change 1/K+A/(1-K*v^2)=c at pr
  have ksm:K≤δ/200:=ku.trans ((div_le_iff₀ cp).mpr (by nlinarith only [cap]))
  have klo:1/c≤K:=by
    apply (div_le_iff₀ cp).mpr
    have inv:1/K≤c:=by linarith only [div_nonneg ap scale.le,pr]
    nlinarith only [(div_le_iff₀ kp).mp inv]
  have zr:=frameRoom S hb hk
  change f.z≤1-δ/4 at zr
  exact ⟨klo,ku,kp,ksm,by linarith only [ksm,S.tiny],scale,by linarith only [ksm,zr,S.pos],pr⟩

def ratio (N y z : ℝ) := 32/(95*N-8+8*(y+z))

lemma calibratedAt {p:Params} (hn:(p.n:ℕ)=5) {δ r a β κ c N y z g v : ℝ}
    (S:Scale δ r a) (hb:|β|≤1) (hk:|κ|≤1) (cap:1000≤c*δ)
    (vp:0<v) (vs:v≤1/100) (sh:|v*(y-z)/N|≤1/64)
    (gp:0<g) (rp:0<p.R) (gam:p.R*g=p.γ) (fee:c*g^2=1) :
    let f:=frame δ r β κ
    let u:=-2+25*v/8
    let K:=chosen c (weighted f (1+v) (1-u)) v
    let h:=K*(v*(y-z)/N)
    1/c≤K ∧ K≤4/c ∧ K≤δ/200 ∧
      margin (data hn f K v u h)=p.γ ∧ radius (data hn f K v u h)=p.R := by
  intro f u K h
  obtain ⟨kl,ku,kp,ks,kh,scale,room,cost⟩:=bounds S hb hk vp.le vs cap
  change 1/c≤K at kl;change 0<K at kp
  have un:u≤ -1:=by dsimp only [u];linarith only [vs]
  have ub:|u|≤2:=abs_le.mpr ⟨by dsimp only [u];linarith only [vp],by linarith⟩
  have hs:|h|≤K:=by
    change |K*(v*(y-z)/N)|≤K
    rw [abs_mul,abs_of_nonneg kp.le]
    apply mul_le_of_le_one_right kp.le; linarith only [sh]
  have box:LongTails.Proofs.SeparableLogisticMixedGates.Box f δ:=(S.bounds hb hk).1
  have ang:f.a∈Set.Ico (0:ℝ) 1:=by rw [box.angle];exact ⟨by linarith only [S.tiny],by linarith only [S.pos]⟩
  have ap:0<a:=pos_of_mul_pos_right (S.normal.trans_gt (by linarith only [S.tiny])) S.pos.le
  have sp:0<f.s:=pos_of_mul_pos_left (show 0<f.s*a by linarith only [(S.bounds hb hk).2.1]) ap.le
  have got:=exact hn f kp kh vp.le un ub hs scale ang (by linarith only [box.first.1])
    (by linarith only [box.multiple.1]) (S.pos.le.trans box.m_range.1) sp room gp rp gam (cost ▸ fee)
  exact ⟨kl,ku,ks,got⟩

lemma calibrated {p:Params} (hn:(p.n:ℕ)=5) {δ r a β κ c N y z g : ℝ}
    (S:Scale δ r a) (hb:|β|≤1) (hk:|κ|≤1) (cap:1000≤c*δ)
    (N0:100≤N) (ys:y∈Set.Icc (0:ℝ) (1/64)) (zs:z∈Set.Icc (0:ℝ) (1/64))
    (gp:0<g) (rp:0<p.R) (gam:p.R*g=p.γ) (fee:c*g^2=1) :
    let f:=frame δ r β κ
    let v:=ratio N y z
    let u:=-2+25*v/8
    let K:=chosen c (weighted f (1+v) (1-u)) v
    let h:=K*(v*(y-z)/N)
    1/c≤K ∧ K≤4/c ∧ K≤δ/200 ∧
      margin (data hn f K v u h)=p.γ ∧ radius (data hn f K v u h)=p.R := by
  have a:=sourceParameters N0 ys zs
  exact calibratedAt hn S hb hk cap a.2.2.1 a.2.2.2.1 a.2.2.2.2 gp rp gam fee

end
end LongTails.Proofs.SeparableLogisticNestedPair.FiveGram

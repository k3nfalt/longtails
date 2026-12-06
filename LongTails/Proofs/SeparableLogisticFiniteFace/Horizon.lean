import LongTails.Proofs.SeparableLogisticFiniteFace.Contact
import LongTails.Proofs.SeparableLogisticFirstFaceTerminal

section
open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticFiniteFace
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
lemma profile (rule : Five.ExactFee) {n:ℕ}(x:Fin n→E)(U:E){c m B θ κ τ:ℝ}(bp:0<B)(tp:0<θ)(sz:∀i,‖x i‖≤1)
    (cc:‖U‖^2≤c)(cu:c≤6)(older:6≤n → c≤23/5)(sep:∀i,1≤⟪U,x i⟫)(nr:5≤n)(nu:n≤24)
    (nB:(n:ℝ)/B≤1/10000)(heatB:(n:ℝ)/B≤m/100000)
    {t:ℕ}(ht:1≤t)(live:∀s,1≤s→s<t→m≤∑i,weight x B s i)(cap:total x B t≤250)
    (small:(∑i,weight x B t i)≤1/10^15)
    (kp:0≤κ)(kt:κ≤τ)(τu:τ≤1/10^15)(therm:(n:ℝ)*θ+1/(B*θ)≤τ)
    (gap:c-(2+(n:ℝ)^2/(((n:ℝ)-2)^2-2))≤1/10^15)
    (i j:Fin n)(weak:⟪x i,x j⟫≤κ)(hit:θ≤weight x B (t+1) i)(now:θ≤weight x B t j):
    i≠j ∧ (∀ k,1/4≤‖x k‖^2) ∧
    (∀ k,i≠k→j≠k→∀s,1≤s→s≤t→weight x B s k≤θ) ∧
    max 0 (-⟪x i,x j⟫)≤10000*(max 0 (c-(2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)))+τ) := by
  let C:=2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)
  let b:=((n:ℝ)-2)/2
  let e:=(1/2:ℝ) • (x i+x j)
  let A:=b^2-‖point x B 1-e‖^2
  let p:=⟪x i,x j⟫
  let a:=max 0 (-p)
  have nr':5≤(n:ℝ):=by exact_mod_cast nr
  have nu':(n:ℝ)≤24:=by exact_mod_cast nu
  have b0:3/2≤b:=by dsimp only [b];linarith only [nr']
  have b1:b≤11:=by dsimp only [b];linarith only [nu']
  have b2:0≤b^2-1/2:=by nlinarith only [b0,sq_nonneg (b-3/2)]
  have b3:b^2-1/2≤121:=by nlinarith only [pow_le_pow_left₀ (by linarith only [b0]:0≤b) b1 2]
  have nn:0≤(n:ℝ):=Nat.cast_nonneg _
  have dust:=mul_nonneg nn tp.le
  have heat:1/(B*θ)≤τ:=by linarith only [therm,dust]
  have c0:0≤c:=(sq_nonneg _).trans cc
  have ku:κ≤1/100:=by linarith only [kt,τu]
  have ij:i≠j:=by
    rintro rfl
    rw [real_inner_self_eq_norm_sq] at weak
    have norm:=pow_le_pow_left₀ zero_le_one ((sep i).trans (real_inner_le_norm ..)) 2
    rw [mul_pow] at norm
    nlinarith only [norm,mul_le_mul (cc.trans cu) (weak.trans ku) (sq_nonneg _) (by norm_num)]
  let h:=τ+1/10^15
  have cj:=margin_touched x bp tp t j now
  have ci:=margin_touched x bp tp (t+1) i hit
  have mv:=(abs_le.mp (margin_move x B sz (Nat.le_succ t) i)).1
  rw [total_succ] at mv
  have tau0:0≤τ:=kp.trans kt
  have hu:h≤1/100000:=by dsimp only [h];linarith only [τu]
  have coarse:=physicalAll rule x U bp sz cc gap older sep nr nu nB heatB ht live cap ij weak kp (kt.trans τu)
    (by dsimp only [h];linarith only [tau0]:0≤h) hu
    (by dsimp only [h];linarith only [ci,heat,mv,small]) (by dsimp only [h];linarith only [cj,heat])
  change (total x B t-n/2)/4000+A/8+a+max 0 (1/2-‖e‖^2)≤(b^2-1/2)*(c-C)+3000*(κ+h) at coarse
  have smallGap:=mul_le_mul_of_nonneg_left gap b2
  change (b^2-1/2)*(c-C)≤_ at smallGap
  have capGap:(b^2-1/2)*(c-C)≤121/10^15:=by nlinarith only [smallGap,b3]
  have m0:=SeparableLogisticFirstFaceEnergy.initial x B
  rw [Fintype.card_fin] at m0
  have dm:0≤total x B t-n/2:=by linarith only [total_mono x B ht,m0]
  have A0:0≤A:=by dsimp only [A,b,e];linarith only [SeparableLogisticFirstCollision.initial x sz B ij]
  have a0:0≤a:=le_max_left _ _
  have z0:=le_max_left (0:ℝ) (1/2-‖e‖^2)
  have pay0:(total x B t-n/2)/4000+A/8+a+max 0 (1/2-‖e‖^2)≤1/10^8:=by
    dsimp only [h] at coarse;linarith only [coarse,capGap,kt,τu]
  have dz:total x B t-n/2≤1/10:=by linarith only [pay0,A0,a0,z0]
  have Az:A≤1/100:=by linarith only [pay0,dm,a0,z0]
  have ea:49/100≤‖e‖^2:=by linarith only [pay0,dm,A0,a0,le_max_right 0 (1/2-‖e‖^2)]
  have hs:=helpers x B sz ij nr (weak.trans ku) ht dz Az
  have self:∀k,1/4≤‖x k‖^2:=by
    have ls:=ea
    dsimp only [e] at ls
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ)),mul_pow,norm_add_sq_real] at ls
    intro k
    by_cases i0:i=k
    · subst k;nlinarith only [ls,weak,ku,pow_le_pow_left₀ (norm_nonneg _) (sz j) 2]
    by_cases j0:j=k
    · subst k;nlinarith only [ls,weak,ku,pow_le_pow_left₀ (norm_nonneg _) (sz i) 2]
    exact (hs k i0 j0).1
  have cold:∀ k,i≠k→j≠k→∀s,1≤s→s≤t→weight x B s k≤θ:=by
    intro k ik jk s ss st
    by_contra! large
    have touch:=margin_touched x bp tp s k large.le
    linarith only [(hs k ik jk).2 s ss st,touch,heat,τu]
  refine ⟨ij,self,cold,?_⟩
  have jj:weight x B t j≤1/10^15:=(Finset.single_le_sum (f:=weight x B t) (fun l _=>Real.sigmoid_nonneg _) (Finset.mem_univ j)).trans small
  have a1:a≤1:=by
    apply max_le (by norm_num)
    have z:= (abs_le.mp (abs_real_inner_le_norm (x i) (x j))).1
    have un:=mul_le_mul (sz i) (sz j) (norm_nonneg _) zero_le_one
    dsimp only [p];linarith only [z,un]
  have arrive:=arrival x sz bp tp ij hit (fun k ik jk=>cold k ik jk t ht le_rfl)
  change ⟪point x B t,x i⟫≤a*weight x B t j+n*θ+1/(B*θ) at arrive
  let h':=τ+a*(1/10^15)
  have hp':0≤h':=by dsimp only [h'];positivity
  have hu':h'≤1/100000:=by dsimp only [h'];linarith only [τu,a1]
  have fine:=physicalAll rule x U bp sz cc gap older sep nr nu nB heatB ht live cap ij weak kp (kt.trans τu) hp' hu'
    (by dsimp only [h'];linarith only [arrive,therm,mul_le_mul_of_nonneg_left jj a0])
    (by dsimp only [h'];linarith only [cj,heat,a0])
  change (total x B t-n/2)/4000+A/8+a+max 0 (1/2-‖e‖^2)≤(b^2-1/2)*(c-C)+3000*(κ+h') at fine
  have capG:=mul_le_mul_of_nonneg_left (le_max_right 0 (c-C)) b2
  have pay:=mul_le_mul_of_nonneg_right b3 (le_max_left 0 (c-C))
  dsimp only [h'] at fine
  change a≤10000*(max 0 (c-C)+τ)
  linarith only [fine,pay,capG,kt,A0,dm,z0,le_max_left 0 (c-C),tau0]
end LongTails.Proofs.SeparableLogisticFiniteFace
end

section
open LongTails.Proofs

namespace LongTails.Proofs.SeparableLogisticFiniteFace

open SeparableLogisticTrajectory SeparableLogisticWeakPairs SeparableLogisticFirstFaceProfile
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma horizon (rule : Five.ExactFee) {n : ℕ} (x : Fin n → E) (u : E) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) {g c B θ m κ τ e : ℝ}
    (gp : 0<g) (cp : 1≤c) (cg : c*g^2=1) (sep : ∀ k,g≤⟪u,x k⟫)
    (nr5 : 5≤n)(nu:n≤24)(cu:c≤6)(older:6≤n → c≤23/5) (bp : 0<B) (tp : 0<θ) (mp : 0<m) (tau : 0<τ) (_tau1 : τ≤1)
    (price : c-(2+(n:ℝ)^2/(((n:ℝ)-2)^2-2))≤1/10^15)(tiny:τ≤1/10^15)
    (reserve : 10000*(max 0 (c-(2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)))+τ)≤e)
    (eu : e≤1/64) (err : τ≤e*m)
    (kp : 0<κ) (ku : κ≤1) (_smallK : n*κ≤1/100) (kt : κ≤τ) (heat : 100000*n≤B*m)(m1:m≤1)
    (_window : 1/(B*θ)≤1/128) (therm : (n:ℝ)*θ+1/(B*θ)≤τ)
    (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4)
    {K T : ℕ} (time : T=(10^17+20)*n+K+8) (budget : (n:ℝ)*(T:ℝ)*θ≤τ)
    (count : 10*(n:ℝ)<(1+1/(64*e))^K*m)
    (hmass : ∀ t<T,m≤∑ i,weight x B t i) : False := by
  have ns:5≤(n:ℝ):=by exact_mod_cast nr5
  have nr : 0<(n:ℝ) := by linarith only [ns]
  have nn:(n:ℝ)≤24:=by exact_mod_cast nu
  let V:=g⁻¹ • u
  have vs (i):1≤⟪V,x i⟫:=by
    dsimp only [V];rw [real_inner_smul_left,inv_mul_eq_div]
    exact (le_div_iff₀ gp).mpr (by linarith only [sep i])
  have vc:‖V‖^2≤c:=by
    dsimp only [V];rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gp),inv_pow]
    apply (inv_le_comm₀ (sq_pos_of_pos gp) (by linarith only [cp]:0<c)).mpr
    apply (inv_le_iff_one_le_mul₀ (by linarith only [cp]:0<c)).mpr
    linarith only [cg]
  have scale:(n:ℝ)/B≤m/100000 := (div_le_iff₀ bp).mpr (by nlinarith only [heat])
  have scale1:(n:ℝ)/B≤1/10000:=by linarith only [scale,m1]
  have cpos : 0<c := by linarith only [cp]
  have bound := total_bound_factor x u B gp hu sep hx mp bp (show (0:ℝ)≤1/2 by norm_num)
    (by nlinarith only [heat,ns]) T hmass
  rw [Fintype.card_fin,show (1+(1:ℝ)/2)*(n:ℝ)/g^2=(3/2)*(n:ℝ)*c from by
    rw [div_eq_iff (sq_pos_of_pos gp).ne']; nlinarith only [congrArg (fun a:ℝ => (n:ℝ)*a) cg]] at bound
  have cap : total x B T≤10*(n:ℝ) := by nlinarith only [bound,mul_le_mul_of_nonneg_left cu nr.le]
  let J:=20*n+K+5
  let L:=10^17*n+1
  have endTime : T=J+L+2 := by dsimp only [J,L];omega
  have pastCap:=(total_mono x B (show J+L≤T by omega)).trans cap
  have start : 0≤total x B J := Finset.sum_nonneg fun i _=>coeff_nonneg x B _ i
  have len : (L:ℝ)=10^17*(n:ℝ)+1 := by norm_num [L]
  obtain ⟨k,early,hk⟩:=SeparableLogisticWindowHorizon.short_mass L (S:=fun k=>total x B (J+k))
    (M:=1/10^15) (by simp only [Nat.add_zero];linarith only [len,pastCap,start,ns])
  let t:=J+k
  have ht : 1≤t:=by dsimp only [t,J];omega
  have endT : t+1<T:=by dsimp only [t];omega
  change total x B (t+1)-total x B t<1/10^15 at hk
  rw [total_succ] at hk
  have small : (∑ i,weight x B t i)≤1/10^15 := by linarith only [hk]
  have feasible i : 0≤⟪point x B t,x i⟫ := by
    by_contra! neg
    have sig:=Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp.le neg.le))
    have hot : 1/2≤weight x B t i := by simpa [weight] using sig
    have single:=Finset.single_le_sum (f:=weight x B t) (fun j _=>Real.sigmoid_nonneg _) (Finset.mem_univ i)
    linarith only [small,hot,single]
  have tr : (t:ℝ)≤T:=by exact_mod_cast (show t≤T by omega)
  have pay : (n:ℝ)*(t:ℝ)*θ≤τ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tr nr.le) tp.le).trans budget
  have weak : ∃ i j, θ≤weight x B (t+1) i ∧ θ≤weight x B t j ∧ ⟪x i,x j⟫<κ := by
    by_contra! no
    apply acute_step x t hx bp tp mp kp ku (by simpa using size) coal feasible (hmass _ (by omega)) (hmass _ endT)
    intro i hi j hj
    rw [real_inner_comm]
    exact no i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  obtain ⟨i,j,hi,hj,weak⟩:=weak
  have localCap:total x B t≤250:=by linarith only [total_mono x B (show t≤T by omega),cap,nn]
  obtain ⟨ij,self,cold,angle⟩:=LongTails.Proofs.SeparableLogisticFiniteFace.profile rule x V bp tp hx vc cu older vs nr5 nu scale1 scale ht
    (fun s _ st=>hmass s (by omega)) localCap small kp.le kt tiny therm price i j weak.le hi hj
  let b:=max 0 (-⟪x i,x j⟫)
  have bn : 0≤b:=le_max_left _ _
  have cross : -b≤⟪x j,x i⟫ := by
    rw [real_inner_comm]
    linarith only [le_max_right 0 (-⟪x i,x j⟫)]
  have ep : 0<e := by by_contra! no;linarith only [mul_nonpos_of_nonpos_of_nonneg no mp.le,err,tau]
  have thetaOne := mul_le_mul_of_nonneg_right (show (1:ℝ)≤n by linarith only [ns]) tp.le
  have u := SeparableLogisticFirstFaceCount.count x hx ij bp tp bn (angle.trans reserve) ep eu mp
    (by nlinarith only [size,mul_le_mul_of_nonneg_right ku mp.le,thetaOne,mp]) cross self
    (by linarith only [therm,err,mul_nonneg nr.le tp.le])
    (by linarith only [therm,err,show 0≤1/(B*θ) by positivity]) t K
    (by linarith only [pay,err]) ((total_mono x B (show t≤T by omega)).trans cap)
    (by dsimp only [t,J];push_cast;linarith only [(Nat.cast_nonneg k : (0:ℝ)≤k)]) cold (fun s hs=>hmass _ (by omega))
  exact (not_le_of_gt count) u

end LongTails.Proofs.SeparableLogisticFiniteFace
end

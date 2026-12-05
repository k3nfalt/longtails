import LongTails.Proofs.SeparableLogisticFourContactCount

namespace LongTails.Proofs.SeparableLogisticFourContactHorizon

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma horizon {n:ℕ} [NeZero n] (x:Fin n → E) (hn:n=4) (u:E) (hu:‖u‖=1) (hx:∀ i,‖x i‖≤1)
    {g c δ B θ m q e d:ℝ} (gp:0<g) (gu:g≤1) (cg:c*g^2=1) (sep:∀ i,g≤⟪u,x i⟫) (bp:0<B) (tp:0<θ)
    (mp:0<m) (mu:m≤1/2) (dp:0<δ) (δu:δ≤1/10^8) (near:c-9≤q) (qn:0≤q) (qu:q≤1/10^8)
    (ep:0<e) (eu:e≤δ) (cost:d=16*(q+64*e))
    (J K I T:ℕ) (len:T=1+J*max (2*(K+2)) (2*(I+1)^2)) (pay:80<(J:ℝ)*δ)
    (rise:80<(21/20:ℝ)^K*m) (rise':80<(1/(16*d))^I*m)
    (size:(n:ℝ)*θ≤e*m/8) (coal:1/(B*θ)≤e*m/4)
    (ledger:2*(n:ℝ)*T/B≤e*m^2) (fee:80*((n:ℝ)*T*θ)≤m^2/40)
    (age:(T:ℝ)*θ≤e*m) (burn:2≤B*m) (mass:∀ t<T,m≤∑ i,weight x B t i) : False := by
  have n4 : (n:ℝ)=4 := by exact_mod_cast hn
  have cu : c≤901/100 := by linarith only [near,qu]
  have g2 : 11/100≤g^2 := by nlinarith only [cg,mul_le_mul_of_nonneg_right cu (sq_nonneg g)]
  have cap:=total_bound x u B gp hu sep hx mp burn T mass
  rw [Fintype.card_fin,n4,le_div_iff₀ (sq_pos_of_pos gp)] at cap
  have non t : 0≤total x B t := Finset.sum_nonneg fun i _=>coeff_nonneg _ _ _ _
  have totalU : total x B T≤80 := by nlinarith only [cap,mul_le_mul_of_nonneg_right g2 (non T)]
  let l:=max (2*(K+2)) (2*(I+1)^2)
  let Q:=fun j:ℕ=>total x B (1+j*l)
  have final : Q J=total x B T := by rw [len]
  obtain ⟨j,jJ,slow⟩:=SeparableLogisticWindowHorizon.short_mass J (S:=Q) (M:=δ) (by rw [final];change total x B T-total x B (1+0*l)<_;linarith only [non (1+0*l),totalU,pay])
  let s:=1+j*l
  have eq : 1+(j+1)*l=s+l := by dsimp only [s];ring
  change total x B (1+(j+1)*l)-total x B s<δ at slow
  rw [eq] at slow
  have endT : s+l≤T := len ▸ eq ▸ Nat.add_le_add_left (Nat.mul_le_mul_right l jJ) 1
  have s1 : 1≤s := by dsimp only [s];omega
  have length : 2*(K+2)≤l := le_max_left _ _
  have length' : 2*(I+1)^2≤l := le_max_right _ _
  have feasible t (tl:t<l) i : 0≤⟪point x B (s+t),x i⟫ := by
    by_contra! neg
    have hot : 1/2≤weight x B (s+t) i := by
      simpa [weight] using Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp.le neg.le))
    have one:=Finset.single_le_sum (f:=weight x B (s+t)) (fun k _=>Real.sigmoid_nonneg _) (Finset.mem_univ i)
    have prior:=total_mono x B (Nat.le_add_right s t)
    have next:=total_mono x B (by omega : (s+t)+1≤s+l)
    rw [total_succ] at next
    linarith only [hot,one,prior,next,slow,δu]
  have dg : e≤g^2 := by linarith only [eu,δu,g2]
  have heating : 1/(B*θ)≤δ := by nlinarith only [coal,mul_le_mul_of_nonneg_left mu ep.le,ep,eu]
  have grow : total x B T<(1+g^2/2)^K*m := by
    have base:=(pow_le_pow_left₀ (by norm_num : (0:ℝ)≤21/20) (by linarith only [g2] : 21/20≤1+g^2/2) K)
    exact totalU.trans_lt (rise.trans_le (mul_le_mul_of_nonneg_right base mp.le))
  have ghost:=mul_le_mul_of_nonneg_right totalU (show 0≤(n:ℝ)*T*θ by positivity)
  obtain ⟨z,cold⟩:=SeparableLogisticSingleHelperWindow.coverage x hn u hu hx gp gu sep bp tp mp s1 endT
    (by omega : 2*(K+1)≤l) slow.le feasible mass (by nlinarith only [size,mul_le_mul_of_nonneg_right dg mp.le])
    (by nlinarith only [coal,mul_le_mul_of_nonneg_right dg mp.le])
    (by nlinarith only [ghost,fee,mul_le_mul_of_nonneg_right g2 (sq_nonneg m)]) grow
    (by rw [n4];linarith only [δu,g2]) heating
  obtain ⟨t,st,tend,floor,light⟩:=SeparableLogisticSingleHelperWindow.light x endT (by omega : K+3≤l) mass totalU
    (rise.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num : (21/20:ℝ)≤4/3) K) mp.le))
  have fs := feasible 0 (by omega : 0<l)
  simp only [Nat.add_zero] at fs
  have ft : ∀ i,0≤⟪point x B t,x i⟫ := by simpa only [Nat.add_sub_of_le st] using feasible (t-s) (by omega)
  let S:=total x B s
  have init:=total_mono x B s1
  rw [SeparableLogisticFirstFaceEnergy.initial,Fintype.card_fin,n4] at init
  have two : 2≤S := by change 2≤total x B s;linarith only [init]
  have projected : g*S≤⟪u,point x B s⟫ := by
    rw [point_eq];simp only [inner_sum,real_inner_smul_right]
    dsimp only [S,total];rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _=>by simpa only [mul_comm g] using mul_le_mul_of_nonneg_left (sep k) (coeff_nonneg x B s k))
  have far i k : -(39/50:ℝ)≤⟪x i,x k⟫ := by
    have h:=real_inner_le_norm u (x i+x k)
    rw [hu,one_mul,inner_add_right] at h
    have h':=pow_le_pow_left₀ (show 0≤2*g by positivity) (by linarith only [h,sep i,sep k] : 2*g≤‖x i+x k‖) 2
    rw [norm_add_sq_real] at h'
    nlinarith only [h',g2,pow_le_pow_left₀ (norm_nonneg _) (hx i) 2,pow_le_pow_left₀ (norm_nonneg _) (hx k) 2]
  obtain ⟨z',high⟩:=SeparableLogisticWindows.positive_row x u hu sep gp (by omega : 0<s) (B:=B)
  rw [Fintype.card_fin,n4] at high
  have zz : z'=z := by by_contra other;linarith only [cold z' other,high,δu,g2]
  subst z'
  have quiet (v:ℕ) (sv:s≤v) (late:v<s+l) : z∉SeparableLogisticCoverage.touch x B θ v := by
    intro mem
    have mv:=(abs_le.mp (margin_move x B hx sv z)).1
    have hit:=margin_touched x bp tp v z (Finset.mem_filter.mp mem).2
    linarith only [hit,mv,total_mono x B late.le,slow,heating,g2,high,δu]
  have quiet' (v:ℕ) (sv:s≤v) (vt:v<t) : weight x B v z≤θ := by
    apply le_of_not_ge
    exact fun h=>quiet v sv (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨norm,angle⟩:=SeparableLogisticFourContactInterval.geometry x hn u hu gp cg near qn qu sep hx far bp tp dp δu ep eu mp mu
    s1 st (by omega : t≤T) two projected size coal age ledger fs ft (mass _ (by omega)) (mass _ (by omega))
    floor (by linarith only [slow,total_mono x B (by omega : t≤s+l)]) light z cold (by linarith only [high,g2]) quiet'
  rw [←cost] at angle
  have dz:0<d := by rw [cost];positivity
  have therm : 1/(B*θ)+(n:ℝ)*T*θ≤d*m := by
    rw [cost,n4];nlinarith only [age,coal,mul_nonneg qn mp.le,mul_nonneg ep.le mp.le]
  have count:=SeparableLogisticFourContactCount.bound x hn u hu gp gu sep hx bp tp dz mp z s l I T endT norm angle quiet feasible mass
    (by nlinarith only [size,mul_le_mul_of_nonneg_right dg mp.le])
    (by nlinarith only [coal,mul_le_mul_of_nonneg_right dg mp.le]) therm (totalU.trans_lt rise')
  omega

end LongTails.Proofs.SeparableLogisticFourContactHorizon

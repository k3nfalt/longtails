import LongTails.Proofs.SeparableLogisticFirstFaceSmallGeometry

namespace LongTails.Proofs.SeparableLogisticFirstFaceSmallWindow

open SeparableLogisticTrajectory SeparableLogisticWeakPairs SeparableLogisticFirstFaceEnergy
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma work {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) {m B : ℝ} (bp : 0<B)
    (heat : 2*10^6*(n:ℝ)≤B*m) {t : ℕ} (ht : 1≤t)
    (mass : ∀ s,1≤s → s<t → m≤∑ k,weight x B s k) :
    ‖point x B t‖^2≤(n:ℝ)^2/4+((n:ℝ)+1/10^6)*(total x B t-n/2) := by
  induction t,ht using Nat.le_induction with
  | base =>
    have h:=norm_diff_le x B hx (Nat.zero_le 1)
    simp only [point,sub_zero,total,coeff,Finset.range_zero,Finset.sum_empty,Finset.sum_const_zero] at h
    change ‖point x B 1‖≤total x B 1 at h
    rw [initial,Fintype.card_fin] at h ⊢
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]
  | succ s hs ih =>
    have prev:=ih (fun j hj lt=>mass j hj (by omega))
    let M:=∑ i,weight x B s i
    have mp : 0≤M:=Finset.sum_nonneg (fun i _=>Real.sigmoid_nonneg _)
    have mn : M≤n := calc
      _≤∑ _i : Fin n,(1:ℝ) := Finset.sum_le_sum fun i _=>Real.sigmoid_le_one _
      _=n := by simp
    have step:=SeparableLogisticIntervalEnergy.update x (0:E) (point x B s) (A:=0) bp hx (fun i=>by simp)
    simp only [sub_zero,neg_zero,Real.exp_zero,zero_mul,zero_add,mul_one,Fintype.card_fin] at step
    change ‖point x B (s+1)‖^2 ≤ ‖point x B s‖^2+M^2+2*(n:ℝ)/B at step
    have room : 2*(n:ℝ)/B≤M/10^6 := (div_le_iff₀ bp).mpr (by
      nlinarith only [heat,mul_le_mul_of_nonneg_left (mass s hs (by omega)) bp.le])
    rw [total_succ]
    change _ ≤ (n:ℝ)^2/4+((n:ℝ)+1/10^6)*(total x B s+M-n/2)
    nlinarith only [step,room,prev,mul_le_mul_of_nonneg_right mn mp]

lemma stop_of_contact {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) (u : E) (hu : ‖u‖=1) {m B θ κ g : ℝ}
    (gp : 0<g) (gs : 1/5≤g^2) (sep : ∀ k,g≤⟪u,x k⟫)
    (np : 1≤n) (bp : 0<B) (tp : 0<θ) (mp : 0<m) (kk : κ=1/65536)
    (heat : 2*10^6*(n:ℝ)≤B*m) (window : 1/(B*θ)≤1/2^20)
    (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4)
    {T : ℕ} (time : T=2^24*n+4) (mass : ∀ s<T,m≤∑ k,weight x B s k)
    (reject : ∀ t (i j : Fin n),1≤t → t+1<T → i≠j → total x B t≤10*(n:ℝ) →
      g*total x B t≤⟪u,point x B t⟫ → ⟪x i,x j⟫≤1/65536 →
      ⟪point x B t,x i⟫≤2/2^20 → ⟪point x B t,x j⟫≤1/2^20 → False) : False := by
  have nr : (1:ℝ)≤n := by exact_mod_cast np
  have cap:=total_bound x u B gp hu sep hx mp (by linarith only [heat,nr]) T mass
  rw [Fintype.card_fin,le_div_iff₀ (sq_pos_of_pos gp)] at cap
  have cap' : total x B T≤10*(n:ℝ) := by
    have non : 0≤total x B T := Finset.sum_nonneg fun i _=>coeff_nonneg x B T i
    nlinarith only [cap,mul_le_mul_of_nonneg_left gs non,nr]
  let L:=2^24*n+1
  have ee : T=L+3 := by dsimp only [L];omega
  have pc:=(total_mono x B (show L+1≤T by omega)).trans cap'
  have init0 := initial x B
  rw [Fintype.card_fin] at init0
  have len : (L:ℝ)=2^24*(n:ℝ)+1 := by norm_num [L]
  obtain ⟨k,hk,cheap⟩:=SeparableLogisticWindowHorizon.short_mass L (S:=fun k=>total x B (k+1))
    (M:=1/2^20) (by simp only [zero_add];linarith only [pc,len,init0,nr])
  let t:=k+1
  let S:=total x B t
  let w:=point x B t
  have ht : 1≤t := by dsimp only [t];omega
  have endT : t+1<T := by dsimp only [t];omega
  change total x B (t+1)-total x B t<1/2^20 at cheap
  rw [total_succ] at cheap
  have feasible i : 0≤⟪point x B t,x i⟫ := by
    by_contra! neg
    have sig:=Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp.le neg.le))
    have hot : 1/2≤weight x B t i := by simpa [weight] using sig
    have single:=Finset.single_le_sum (f:=weight x B t) (fun j _=>Real.sigmoid_nonneg _) (Finset.mem_univ i)
    linarith only [cheap,hot,single]
  apply acute_step x t hx bp tp mp (by rw [kk];norm_num) (by rw [kk];norm_num)
    (by simpa using size) coal feasible (mass _ (by omega)) (mass _ endT)
  intro i hi j hj
  by_contra! weak
  have self k : 1/5≤‖x k‖^2 := by
    have nm:=real_inner_le_norm u (x k)
    rw [hu,one_mul] at nm
    exact gs.trans (pow_le_pow_left₀ gp.le ((sep k).trans nm) 2)
  have ij : i≠j := by rintro rfl;rw [real_inner_self_eq_norm_sq,kk] at weak;linarith only [weak,self i]
  have cj:=margin_touched x bp tp t j (Finset.mem_filter.mp hj).2
  have later:=margin_touched x bp tp (t+1) i (Finset.mem_filter.mp hi).2
  have mv:=(abs_le.mp (margin_move x B hx (Nat.le_succ t) i)).1
  rw [total_succ] at mv
  have ci : ⟪w,x i⟫≤2/2^20 := by dsimp only [w];linarith only [mv,cheap,later,window]
  have sw : g*S≤⟪u,w⟫ := by
    rw [show w=∑ k,coeff x B t k • x k from point_eq x B t]
    change g*(∑ k,coeff x B t k)≤_
    simp only [Finset.mul_sum,inner_sum,real_inner_smul_right]
    exact Finset.sum_le_sum fun a _=>by simpa only [mul_comm g] using mul_le_mul_of_nonneg_left (sep a) (coeff_nonneg x B t a)
  exact reject t i j ht endT ij ((total_mono x B (by omega : t≤T)).trans cap') sw (by linarith only [kk,weak,real_inner_comm (x i) (x j)]) ci (cj.trans window)

lemma stop {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) (u : E) (hu : ‖u‖=1) {m B θ κ g : ℝ}
    (gp : 0<g) (gs : 5/16≤g^2) (sep : ∀ k,g≤⟪u,x k⟫)
    (np : 1≤n) (nn : n≤13) (bp : 0<B) (tp : 0<θ) (mp : 0<m) (kk : κ=1/65536)
    (heat : 2*10^6*(n:ℝ)≤B*m) (window : 1/(B*θ)≤1/2^20)
    (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4)
    {T : ℕ} (time : T=2^24*n+4) (mass : ∀ s<T,m≤∑ k,weight x B s k) : False := by
  apply stop_of_contact x hx u hu gp (by linarith only [gs]) sep np bp tp mp kk heat window size coal time mass
  intro t i j ht endT ij _ sw weak ci cj
  let w:=point x B t
  let S:=total x B t
  have nr : (1:ℝ)≤n := by exact_mod_cast np
  have init0:=initial x B
  rw [Fintype.card_fin] at init0
  have init : (n:ℝ)/2≤S := init0 ▸ total_mono x B ht
  have sp : 1/2≤S := by linarith only [nr,init]
  have angle:=SeparableLogisticFirstFaceSmallGeometry.angle (x j) (x i) w u sp gp.le gs hu (hx j) (hx i)
    (sep j) (sep i) sw (by linarith only [weak,real_inner_comm (x i) (x j)]) (by linarith only [ci,cj,window])
  have wb:=work x hx bp heat ht (fun s _ st=>mass s (by omega))
  have gap:=SeparableLogisticFirstFaceSmallGeometry.distance (n:=n) (D:=S-n/2) (S:=S) (W:=‖w‖)
    (by exact_mod_cast nn) (by linarith only [nr]) (sub_nonneg.mpr init) (by ring) angle
    (by nlinarith only [wb,mul_le_mul_of_nonneg_right sp (by linarith only [sp] : 0≤S),nr])
  exact SeparableLogisticFirstFaceSmallGeometry.pair x hx B ht ij (by linarith only [angle,sp])
    (by linarith only [ci]) (by linarith only [cj,window]) gap

end LongTails.Proofs.SeparableLogisticFirstFaceSmallWindow

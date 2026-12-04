import LongTails.Proofs.SeparableLogisticFourContactScores

namespace LongTails.Proofs.SeparableLogisticFourContactPrice

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma estimate {n:ℕ} (x:Fin n → E) (hn:n=4) (u:E) {g c δ B θ A e q:ℝ}
    (hu:‖u‖=1) (gp:0<g) (cg:c*g^2=1) (near:c-9≤q) (qn:0≤q) (qu:q≤1/10^8)
    (sep:∀ i,g≤⟪u,x i⟫) (hx:∀ i,‖x i‖≤1) (far:∀ i j,-(39/50:ℝ)≤⟪x i,x j⟫)
    (bp:0<B) (tp:0<θ) (dp:0<δ) (du:δ≤1/10^8) (ep:0<e) (eu:e≤δ) (ap:0<A) (au:A≤δ)
    (s:ℕ) (s1:1≤s) (two:2≤total x B s) (wu:g*total x B s≤⟪u,point x B s⟫)
    (heat:1/(B*θ)≤e) (age:(s:ℝ)*θ≤e) (fs:∀ h,0≤⟪point x B s,x h⟫)
    (i j z:Fin n) (cold:∀ h,h≠z → ⟪point x B s,x h⟫≤2*δ) (hot:1/10≤⟪point x B s,x z⟫)
    (v:E) (vn:‖v‖≤1) (vs:g≤⟪u,v⟫) (a:Fin n → ℝ) (an:∀ h,0≤a h) (asum:∑ h,a h=1)
    (mix:v=∑ h,a h • x h) (leak:a z≤e) (ρ:⟪x i,x j⟫≤e)
    (xi:⟪point x B s+A • v,x i⟫≤e*A)
    (yj:⟪point x B s+A • v,x j⟫≤(e+max 0 (-⟪x i,x j⟫)/2)*A)
    (energy:2*⟪point x B s,v⟫≤A*(1-‖v‖^2+e)) :
    (∀ h,h≠z → 1/2≤‖x h‖^2) ∧ ∀ h,h≠z → ∀ r,r≠z → h≠r → -(16*(q+64*e))≤⟪x h,x r⟫ := by
  let w:=point x B s
  let S:=total x B s
  let V:=v+(x i+x j)
  let D:=3+6*e-‖V‖^2
  obtain ⟨dn,angle,deg,dx,dy,lx,ly,vx,vy,coarse,fine,xs,ys⟩:=
    SeparableLogisticFourContactScores.pulse w v (x i) (x j) ap au ep.le (by linarith only [eu,du]) (hx i) (hx j) vn (fs i) (fs j) ρ xi yj energy
  change 0≤D at dn
  have vt : 3*g≤⟪u,V⟫ := by dsimp only [V];rw [inner_add_right,inner_add_right];linarith only [vs,sep i,sep j]
  have price:=SeparableLogisticSingleHelperReserve.price w V u two gp cg near hu wu vt (rfl:D=_)
  have wv:0≤⟪w,v⟫ := by rw [mix,inner_sum];apply Finset.sum_nonneg;intro h _;rw [real_inner_smul_right];exact mul_nonneg (an _) (fs _)
  have touch:0≤⟪w,V⟫ := by dsimp only [V];rw [inner_add_right,inner_add_right];exact add_nonneg wv (add_nonneg (fs _) (fs _))
  have sn:0≤S := by change 2≤S at two;linarith only [two]
  have co := mul_le_mul_of_nonneg_left coarse (show 0≤S/3 by positivity)
  have normal:=SeparableLogisticSingleHelperReserve.normal two dn (show δ≤1/10^6 by linarith only [du])
    (show e≤1/10^6 by linarith only [eu,du]) (show q≤1/10^6 by linarith only [qu]) (norm_nonneg w)
    (by change S^2/6+(S/6)^2*D≤‖w‖^2+S*(4*δ)/3+(S/6)^2*(q+6*e);change ⟪w,V⟫≤4*δ at coarse
        change _≤‖w‖^2+S/3*⟪w,V⟫+_ at price
        change S/3*⟪w,V⟫≤S/3*(4*δ) at co
        linarith only [price,co])
  have upper:=SeparableLogisticSingleHelper.ceiling x z hn bp tp (show 0<2*δ by positivity) hx far s s1
    (by linarith only [heat,eu,dp]) (by linarith only [age,eu,dp]) cold (by linarith only [two,du]) normal
  have rough:=SeparableLogisticSingleHelperReserve.payer two touch (show 0≤2*δ by positivity) upper price
  change ⟪w,V⟫≤4*δ at coarse
  have small : D+e≤1/100 := by linarith only [rough,coarse,du,eu,qu]
  have eq : i≠j := by rintro rfl;rw [real_inner_self_eq_norm_sq] at ρ;change 1-‖x i‖^2≤D at dx;linarith only [ρ,dx,small]
  have curr : ⟪w,v⟫+(⟪w,x i⟫+⟪w,x j⟫)≤4*δ := by simpa only [V,inner_add_right] using coarse
  have iz : i≠z := by rintro rfl;change 1/10≤⟪w,x i⟫ at hot;linarith only [hot,curr,fs j,wv,du]
  have jz : j≠z := by rintro rfl;change 1/10≤⟪w,x j⟫ at hot;linarith only [hot,curr,fs i,wv,du]
  obtain ⟨k,ki,kj,kz,all⟩:=SeparableLogisticFourRepresentatives.fourth hn eq iz jz
  rw [SeparableLogisticFourRepresentatives.sum eq iz jz ki kj kz all a] at asum
  rw [SeparableLogisticFourRepresentatives.sum eq iz jz ki kj kz all (fun h=>a h • x h)] at mix
  obtain ⟨half,close⟩:=SeparableLogisticFourRepresentatives.pure (x i) (x j) (x k) (x z) v (hx i) (hx j) (hx k) (hx z) vn
    (an i) (an j) (an k) (an z) asum mix ep.le dn small leak deg vx vy
  obtain ⟨kn,kx⟩:=SeparableLogisticFourRepresentatives.transfer v (x k) (x i) ep.le (hx i) deg small close lx
  have ky:=(SeparableLogisticFourRepresentatives.transfer v (x k) (x j) ep.le (hx j) deg small close ly).2
  have ks:=SeparableLogisticFourContactScores.last_score w v (x i) (x j) (x k) (x z) ap.le (an i) (an j) half (an z)
    mix (fs i) (fs j) (fs k) (fs z) deg energy
  let τ:=2*A*(D+e)+e
  have de:0≤D+e:=add_nonneg dn ep.le
  have τl:e≤τ := by dsimp only [τ];nlinarith only [mul_nonneg ap.le de]
  have τu:τ≤S/10^5 := by
    dsimp only [τ];change 2≤S at two
    nlinarith only [two,du,eu,au,mul_le_mul_of_nonneg_left small ap.le]
  have fresh (h:Fin n) (hz:h≠z) : ⟪w,x h⟫≤τ := by
    rcases all h with rfl|rfl|rfl|rfl
    · change ⟪w,x h⟫≤2*A*(D+e)+e;linarith only [xs,ep]
    · change ⟪w,x h⟫≤2*A*(D+e)+e;linarith only [ys,ep]
    · change ⟪w,x h⟫≤2*A*(D+e)+e;nlinarith only [ks,ep,mul_nonneg ap.le de]
    · exact (hz rfl).elim
  have upper':=SeparableLogisticSingleHelper.ceiling x z hn bp tp (ep.trans_le τl) hx far s s1 (heat.trans τl) (age.trans τl) fresh τu normal
  have sharp:=SeparableLogisticSingleHelperReserve.payer two touch (ep.le.trans τl) upper' price
  change ⟪w,V⟫≤5*A*(D+e) at fine
  change D≤54*(2*A*(D+e)+e)+6*⟪w,V⟫+q+6*e at sharp
  have lim : D≤2*(q+64*e) := by nlinarith only [sharp,fine,mul_le_mul_of_nonneg_right (au.trans du) de,qn,ep.le]
  have base : -(16*(q+64*e))≤ -(5*D+2*e) := by linarith only [lim,qn,ep]
  have ij : -(5*D+2*e)≤⟪x i,x j⟫ := by change max 0 (-⟪x i,x j⟫)≤D at angle;linarith only [le_max_right 0 (-⟪x i,x j⟫),angle,dn,ep]
  refine ⟨fun h hz=>?_,fun h hz r rz hr=>?_⟩
  · rcases all h with rfl|rfl|rfl|rfl
    · change 1-‖x h‖^2≤D at dx;linarith only [dx,small,ep]
    · change 1-‖x h‖^2≤D at dy;linarith only [dy,small,ep]
    · exact kn
    · exact (hz rfl).elim
  · have ji:=real_inner_comm (x i) (x j)
    have ik:=real_inner_comm (x k) (x i)
    have jk:=real_inner_comm (x k) (x j)
    rcases all h with rfl|rfl|rfl|rfl <;> rcases all r with rfl|rfl|rfl|rfl <;>
      first | exact (hr rfl).elim | exact (hz rfl).elim | exact (rz rfl).elim | linarith only [base,ij,ji,ik,jk,kx,ky]

end LongTails.Proofs.SeparableLogisticFourContactPrice

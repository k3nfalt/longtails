import LongTails.Proofs.SeparableLogisticFourthPulseGeometry
import LongTails.Proofs.SeparableLogisticFourthPulseDepth
import LongTails.Proofs.SeparableLogisticPulseWindow

namespace LongTails.Proofs.SeparableLogisticFourthPulseChronology

open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticTrajectory SeparableLogisticCriticalGeometry SeparableLogisticReferenceChain
open scoped RealInnerProductSpace

lemma clock_interval (σ : ℕ → ℕ) (i u : ℕ) (lo : σ 0≤u) (hi : u<σ i) :
    ∃ j < i, σ j≤u ∧ u<σ (j+1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases old : u<σ i
    · obtain ⟨j,ji,small,big⟩:=ih old
      exact ⟨j,by omega,small,big⟩
    exact ⟨i,by omega,by omega,hi⟩

lemma length {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ)
    {B θ e d m U : ℝ} (bp : 0<B) (tp : 0<θ) (ep : 0<e) (ed : e≤d) (du : d≤1/128) (mp : 0<m)
    (geom : 4-16*(p.γ/p.R)^2≤d) (gap : 6≤25*(p.γ/p.R)^2)
    (size : (p.n:ℝ)*θ≤e*m/8) (coal : 1/(B*θ)≤e*m/4) (wake : 2/(B*θ)+(p.n:ℝ)*θ≤e*m)
    (σ : ℕ → ℕ) (order : StrictMono σ) (N K T : ℕ) (one : 1≤N)
    (last : σ N+1<T) (ledger : 2*(p.n:ℝ)*T/B≤e*m^2) (count : U<(1+1/(128*d))^K*m)
    (cap : total (row D.val) B (σ N)≤U)
    (floor : ∀ v<T,m≤∑ k,weight (row D.val) B v k)
    (feas : ∀ i<N,∀ k,0≤⟪point (row D.val) B (σ i),row D.val k⟫)
    (slow : 2*(total (row D.val) B (σ N)-total (row D.val) B (σ 0))≤total (row D.val) B (σ 0)) :
    (N:ℝ)≤(K+4:ℕ)+1+Real.log (U/m)/Real.log (3/2)+(K+4:ℕ)*(Real.log (U/m)/Real.log (1/(16*d))) := by
  let x:=row D.val
  let A:=fun i=>total x B (σ i)-total x B (σ 0)
  let M:=fun i=>∑ k,weight x B (σ i) k
  have mono : Monotone A := fun i j h=>sub_le_sub_right (total_mono x B (order.monotone h)) _
  have jump i : A i+M i≤A (i+1) := by
    have h:=total_mono x B (order (Nat.lt_succ_self i))
    rw [total_succ] at h
    dsimp only [A,M];linarith only [h]
  have before {i : ℕ} (h : i≤N) : σ i+1<T := by have z:=order.monotone h;omega
  have eq : A 0=0 := sub_self _
  have mm (i : ℕ) (h : i<N) : m≤M i := floor (σ i) (by have z:=before h.le;omega)
  have first : m≤A 1 := by have z:=jump 0;rw [eq,zero_add] at z;exact (mm 0 (by omega)).trans z
  have good (i : ℕ) (hi : 1 ≤ i) : m≤A i := first.trans (mono hi)
  let S:=total x B (σ 0)
  change 2*A N≤S at slow
  have sn : 0≤S := Finset.sum_nonneg fun k _=>coeff_nonneg _ _ _ _
  have ap : 0<A N := mp.trans_le (good N one)
  have sp : 0<S := by linarith only [ap,slow]
  have su : m≤S := by linarith only [slow,good N one,mp]
  have Au : A N≤U := by dsimp only [A];change total x B (σ N)≤U at cap;dsimp only [S] at sn;linarith only [cap,sn]
  obtain ⟨u,hu,raw⟩:=SeparableLogisticFirstFaceSeparator.exact_margin D hγ
  have gp : 0<p.γ/p.R := div_pos hγ hR
  have hx:=row_norm D hR
  have sep k : p.γ/p.R≤⟪u,x k⟫ := by
    change _≤⟪u,p.R⁻¹ • signed D.val k⟫
    rw [real_inner_smul_right,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (raw k) (inv_pos.mpr hR).le
  let w:=point x B (σ 0)
  obtain ⟨vec,sm,norm,_,scale⟩:=SeparableLogisticFourthInterval.scaled x hx u sep
      (coeff x B (σ 0)) (coeff_nonneg x B (σ 0)) sp rfl w (point_eq x B (σ 0)).symm
  let root : Chain x B m 0 e (σ 0) 1 := by
    refine ⟨S,su,fun k=>coeff x B (σ 0) k/S,fun k=>div_nonneg (coeff_nonneg _ _ _ _) sp.le,by simpa only [Nat.cast_one] using sm,?_,?_⟩
    · rw [←vec,Nat.cast_one,sub_zero,one_mul]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) norm 2,ep]
    · intro k
      rw [←vec,←real_inner_smul_left,scale]
  have base : root.H=S := by rfl
  have fs:=feas 0 (by omega)
  let ch (i : ℕ) (hi : 1 ≤ i) (ii : i≤N) := extend x root bp mp ep.le hx fs
    (order.monotone (Nat.zero_le i)) (show σ i≤T by have z:=before ii;omega) (good i hi)
    (show A i≤root.H by rw [base];linarith only [mono ii,slow,sn]) (by simpa using ledger)
  have hz (i : ℕ) (hi : 1 ≤ i) (ii : i≤N) : (ch i hi ii).H=A i := rfl
  have giant (i : ℕ) (hi : 1 ≤ i) (ii : i<N) (hot : 2*M i≤A i) : ∃ h < i,(1-16*d)*A i≤A (h+1)-A h := by
    obtain ⟨v,lo,top,big⟩:=SeparableLogisticFourthPulseGeometry.dominant x hx u hu gp.le sep geom bp tp mp ep
      (by linarith only [ed,du]) ed ep.le ed size coal wake (order.monotone (Nat.zero_le i)) (before ii.le) ledger
      floor fs (feas i ii) (good i hi) (by change 2*A i≤S;linarith only [mono ii.le,slow]) hot
    obtain ⟨h,hh,vlo,vhi⟩:=clock_interval σ i v lo top
    refine ⟨h,hh,?_⟩
    have h1:=total_mono x B vlo
    have h2:=total_mono x B vhi
    rw [total_succ] at h2
    dsimp only [A]
    linarith only [h1,h2,big]
  have price (j t : ℕ) (jp : 1≤j) (jt : j<t) (tN : t<N) (short : A t-A j≤A j) (little : 4*M t≤A t) :
      A t-A j≤128*d*M t := by
    have jN:=jt.trans tN
    let P:=ch j jp jN.le
    have gain : m≤total x B (σ t)-total x B (σ j) := by
      have old:=jump j
      have high:=mono jt
      dsimp only [A] at old high
      linarith only [old,high,mm j jN]
    let Z:=extend x P bp mp ep.le hx (feas j jN) (order.monotone jt.le)
      (show σ t≤T by have z:=before tN.le;omega) gain
      (show total x B (σ t)-total x B (σ j)≤P.H by rw [show P.H=A j from hz j jp jN.le];dsimp only [A] at short ⊢;linarith only [short])
      (by simpa using ledger)
    have now:=before tN.le
    have z:=SeparableLogisticFourthPulseDepth.growth D hR hγ.le (ch t (jp.trans jt.le) tN.le) Z mp bp tp ep.le
      (ed.trans du) (by linarith only [size,mul_pos ep mp]) (by linarith only [coal,mul_pos ep mp]) le_rfl ed geom gap
      (by rw [hz t (jp.trans jt.le) tN.le];exact little) (feas t tN) (floor _ (by omega)) (floor _ now)
    change total x B (σ t)-total x B (σ j)<128*d*M t at z
    dsimp only [A];linarith only [z]
  have main:=SeparableLogisticPulseWindow.length A M K N one mp (ep.trans_le ed) du eq mono (fun i _=>jump i) mm Au count giant price
  have log:=Real.log_le_log (div_pos ap mp) (div_le_div_of_nonneg_right Au mp.le)
  have dp:=ep.trans_le ed
  have den : 0<Real.log (1/(16*d)) :=Real.log_pos ((one_lt_div (by positivity : 0<16*d)).mpr (by linarith only [du]))
  exact main.trans (by gcongr)

end LongTails.Proofs.SeparableLogisticFourthPulseChronology

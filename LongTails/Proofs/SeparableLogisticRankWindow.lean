import LongTails.Proofs.SeparableLogisticFourthPulseChronology
import LongTails.Proofs.SeparableLogisticPulseRank

namespace LongTails.Proofs.SeparableLogisticRankWindow

open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticTrajectory SeparableLogisticCriticalGeometry SeparableLogisticReferenceChain
open scoped RealInnerProductSpace

lemma length {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ)
    {B θ e d m U loss : ℝ} {q : ℕ} (bp : 0<B) (tp : 0<θ) (ep : 0<e) (ed : e≤d) (du : d≤1/128) (mp : 0<m)
    (geom : (q:ℝ)+3-loss+(q+7)*e-((q:ℝ)+3)^2*(p.γ/p.R)^2≤8*d)
    (gap : (q:ℝ)+4-loss+(q+8)*e+3/4≤((q:ℝ)+4)^2*(p.γ/p.R)^2)
    (size : (p.n:ℝ)*θ≤e*m/8) (coal : 1/(B*θ)≤e*m/4)
    (σ : ℕ → ℕ) (order : StrictMono σ) (N K T : ℕ) (one : 1≤N)
    (last : σ N+1<T) (ledger : 2*(p.n:ℝ)*T/B≤e*m^2) (count : U<(1+1/(128*d))^K*m)
    (cap : total (row D.val) B (σ N)≤U)
    (floor : ∀ v<T,m≤∑ k,weight (row D.val) B v k)
    (feas : ∀ i<N,∀ k,0≤⟪point (row D.val) B (σ i),row D.val k⟫)
    (root : Chain (row D.val) B m loss e (σ 0) q)
    (slow : total (row D.val) B (σ N)-total (row D.val) B (σ 0)≤root.H) :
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
  have ap : 0<A N := mp.trans_le (good N one)
  have Au : A N≤U := by
    have sn : 0≤total x B (σ 0) := Finset.sum_nonneg fun k _=>coeff_nonneg _ _ _ _
    dsimp only [A];change total x B (σ N)≤U at cap;linarith only [cap,sn]
  have hx:=row_norm D hR
  have small : (p.n:ℝ)*θ≤e*m := by linarith only [size,mul_pos ep mp]
  have heat : 1/(B*θ)≤e*m := by linarith only [coal,mul_pos ep mp]
  have fs:=feas 0 (by omega)
  let ch (i : ℕ) (hi : 1 ≤ i) (ii : i≤N) := extend x root bp mp ep.le hx fs
    (order.monotone (Nat.zero_le i)) (show σ i≤T by have z:=before ii;omega) (good i hi)
    ((mono ii).trans slow) (by simpa using ledger)
  have hz (i : ℕ) (hi : 1 ≤ i) (ii : i≤N) : (ch i hi ii).H=A i := rfl
  have giant (i : ℕ) (hi : 1 ≤ i) (ii : i<N) (hot : 2*M i≤A i) : ∃ h < i,(1-16*d)*A i≤A (h+1)-A h := by
    have now:=before ii.le
    have ma : M i≤A i := by linarith only [hot,mm i ii,mp]
    obtain ⟨v,lo,top,big⟩:=SeparableLogisticPulseRank.dominant D hR hγ.le (d:=d) root mp bp tp ep.le ep
      (by linarith only [ed,du]) small heat size coal ledger (order.monotone (Nat.zero_le i)) (by omega : σ i≤T)
      fs (feas i ii) (floor _ (by omega)) (floor _ now) (good i hi) ((mono ii.le).trans slow) ma
      (by linarith only [geom,ed,ep])
    obtain ⟨h,hh,vlo,vhi⟩:=SeparableLogisticFourthPulseChronology.clock_interval σ i v lo top
    refine ⟨h,hh,?_⟩
    have h1:=total_mono x B vlo
    have h2:=total_mono x B vhi
    rw [total_succ] at h2
    change (1-16*d)*A i≤∑ k,weight x B v k at big
    dsimp only [A] at big ⊢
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
    have z:=SeparableLogisticPulseRank.growth D hR hγ.le (ch t (jp.trans jt.le) tN.le) Z mp bp tp ep.le
      (ed.trans du) (ep.le.trans ed) small heat
      (by push_cast;convert geom using 1; ring_nf)
      (by push_cast;convert gap using 1 <;> ring_nf)
      (by rw [hz t (jp.trans jt.le) tN.le];exact little) (feas t tN) (floor _ (by omega)) (floor _ now)
    change total x B (σ t)-total x B (σ j)<128*d*M t at z
    dsimp only [A];linarith only [z]
  have main:=SeparableLogisticPulseWindow.length A M K N one mp (ep.trans_le ed) du eq mono (fun i _=>jump i) mm Au count giant price
  have log:=Real.log_le_log (div_pos ap mp) (div_le_div_of_nonneg_right Au mp.le)
  have dp:=ep.trans_le ed
  have den : 0<Real.log (1/(16*d)) :=Real.log_pos ((one_lt_div (by positivity : 0<16*d)).mpr (by linarith only [du]))
  exact main.trans (by gcongr)

end LongTails.Proofs.SeparableLogisticRankWindow

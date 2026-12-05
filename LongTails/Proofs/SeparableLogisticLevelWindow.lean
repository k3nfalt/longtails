import LongTails.Algorithms.SeparableLogisticLevelRate
import LongTails.Proofs.SeparableLogisticLevelPulse
import LongTails.Proofs.SeparableLogisticChainCount

namespace LongTails.Proofs.SeparableLogisticLevelWindow

open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticTrajectory SeparableLogisticCriticalGeometry SeparableLogisticReferenceChain
open LongTails.Algorithms.SeparableLogisticLevelRate SeparableLogisticBinomialCount
open scoped RealInnerProductSpace

lemma cost_nonneg {J K : ℕ} {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (r : ℕ) :
    ∀ n,0≤cost J K a b r n := by
  induction r with
  | zero => intro n;unfold cost;positivity
  | succ r ih =>
    intro n;rw [cost]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun j _=>by linarith only [ih (j+1)])

lemma length {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ)
    {B θ e d m U loss : ℝ} (bp : 0<B) (tp : 0<θ) (ep : 0<e) (ed : e≤d) (du : d≤1/128) (mp : 0<m)
    (size : (p.n:ℝ)*θ≤e*m/8) (coal : 1/(B*θ)≤e*m/4)
    (K J T : ℕ) (ledger : 2*(p.n:ℝ)*T/B≤e*m^2) (count : U<(1+1/(128*d))^K*m)
    (dyadic : U<2^J*m) (floor : ∀ v<T,m≤∑ k,weight (row D.val) B v k)
    (r q : ℕ) (σ : ℕ → ℕ) (order : StrictMono σ) (N : ℕ) (one : 1≤N) (last : σ N+1<T)
    (geom : (q+r:ℝ)+3-loss+(q+r+7)*e-((q+r:ℝ)+3)^2*(p.γ/p.R)^2≤8*d)
    (gap : (q+r:ℝ)+4-loss+(q+r+8)*e+3/4≤((q+r:ℝ)+4)^2*(p.γ/p.R)^2)
    (cap : total (row D.val) B (σ N)≤U)
    (feas : ∀ i≤N,∀ k,0≤⟪point (row D.val) B (σ i),row D.val k⟫)
    (root : Chain (row D.val) B m loss e (σ 0) q)
    (slow : total (row D.val) B (σ N)-total (row D.val) B (σ 0)≤root.H) (n : ℕ)
    (level : total (row D.val) B (σ N)-total (row D.val) B (σ 0)<m*(1/(16*d))^n) :
    (N:ℝ)≤cost J K (Real.log (U/m)/Real.log (3/2)) (Real.log (U/m)/Real.log (1/(16*d))) r n := by
  induction r generalizing q σ N n with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at geom gap
    exact SeparableLogisticRankWindow.length D hR hγ bp tp ep ed du mp geom gap size coal σ order N K T one last ledger count cap
      floor (fun i hi=>feas i hi.le) root slow
  | succ r ih =>
    push_cast at geom gap
    let a:ℝ:=2*volume J (r+1)
    let g:ℕ → ℝ:=cost J K (Real.log (U/m)/Real.log (3/2)) (Real.log (U/m)/Real.log (1/(16*d))) r
    let x:=row D.val
    let A:=fun i=>total x B (σ i)-total x B (σ 0)
    have hx:=row_norm D hR
    have mono : Monotone A := fun i j h=>sub_le_sub_right (total_mono x B (order.monotone h)) _
    have zero : A 0=0 := sub_self _
    have before {i : ℕ} (h : i≤N) : σ i+1<T := by have z:=order.monotone h;omega
    have sn (i : ℕ) : 0≤total x B (σ i) := Finset.sum_nonneg fun k _=>coeff_nonneg _ _ _ _
    have Au : A N≤U := by dsimp only [A];linarith only [cap,sn 0]
    have first : m≤A 1 := by
      have step:=total_mono x B (order (Nat.zero_lt_one))
      rw [total_succ] at step
      have mass:=floor (σ 0) (by have z:=before (Nat.zero_le N);omega)
      dsimp only [A]; linarith only [mass,step]
    have good (i : ℕ) (hi : 1 ≤ i) : m≤A i := first.trans (mono hi)
    have um:= (good N one).trans Au
    have lpos:=Real.log_nonneg ((le_div_iff₀ mp).mpr (by simpa using um))
    have dp:=ep.trans_le ed
    have den : 0<Real.log (1/(16*d)) :=Real.log_pos ((one_lt_div (by positivity : 0<16*d)).mpr (by linarith only [du]))
    have dr : 0<Real.log (3/2) :=Real.log_pos (by norm_num)
    have ap : 0≤a := by dsimp only [a];positivity
    have gn : ∀ j,0≤g j := cost_nonneg (J:=J) (K:=K) (div_nonneg lpos dr.le) (div_nonneg lpos den.le) r
    have small : (p.n:ℝ)*θ≤e*m := by linarith only [size,mul_pos ep mp]
    have heat : 1/(B*θ)≤e*m := by linarith only [coal,mul_pos ep mp]
    have hT : σ N≤T := by omega
    have prefixEnds (j : ℕ) (hj : j≤N) : σ j≤T := (order.monotone hj).trans hT
    have sr (j : ℕ) (hj : j≤N) : A j≤root.H := (mono hj).trans slow
    have spread (k j : ℕ) (jk : j<k) (kn : k≤N) (cross : 2*A k≤3*A (j+1))
        (flat : ∀ i, i≤j → A (i+1)-A i≤(1-16*d)*A (j+1)) : (k:ℝ)≤j+a := by
      have jn : j+1≤N := by omega
      have capped (v : ℕ) (lo : σ 0≤v) (hi : v<σ (j+1)) :
          SeparableLogisticIntervalEnergy.mass x B v≤(1-16*d)*A (j+1) := by
        obtain ⟨i,ij,ilo,ihi⟩:=SeparableLogisticFourthPulseChronology.clock_interval σ (j+1) v lo hi
        have left:=total_mono x B ilo
        have right:=total_mono x B ihi
        rw [total_succ] at right
        have h:=flat i (by omega)
        dsimp only [A] at h
        change (∑ w,weight x B v w)≤_
        dsimp only [A];linarith only [left,right,h]
      let P:=SeparableLogisticChargedChain.extend x root bp mp ep.le hx (feas 0 (by omega)) (order.monotone (Nat.zero_le (j+1))) (prefixEnds _ jn)
        (good (j+1) (by omega)) (sr _ jn) ledger capped
      let l:=k-(j+1)
      have endeq : j+1+l=k := by dsimp only [l];omega
      have rightMass : total x B (σ (j+1+l))-total x B (σ (j+1))≤P.H := by
        rw [endeq];change _≤A (j+1)
        have nn:=(by rw [zero] : 0≤A 0).trans (mono (Nat.zero_le (j+1)))
        dsimp only [A] at cross nn ⊢;linarith only [cross,nn]
      have capacity : total x B (σ (j+1+l))-total x B (σ (j+1))<2^J*m := by
        rw [endeq]
        have limit:=(total_mono x B (order.monotone kn)).trans cap
        linarith only [limit,sn (j+1),dyadic]
      have z:=SeparableLogisticChainCount.depth D hR hγ.le x rfl T N hx tp bp mp ep.le ep (by linarith only [ed,du])
        size coal small heat ledger floor σ order hT feas J (r+1) (q+1) (j+1) l P
        (by push_cast; nlinarith only [geom,ed,ep]) (endeq ▸ kn) rightMass capacity
      have z' : l+1≤2*(volume J (r+1)) := z
      have cost : k≤j+2*(volume J (r+1)) := by omega
      dsimp only [a];exact_mod_cast cost
    have pulse (k i w : ℕ) (ik : i<k) (kn : k≤N) (cross : A k≤2*A (i+1))
        (lev : A k<m*(1/(16*d))^(w+1)) : (k:ℝ)≤ i+1+g (w+1) := by
      let l:=k-(i+1)
      have endeq : i+1+l=k := by dsimp only [l];omega
      by_cases empty : l=0
      · have eq : k=i+1 := by omega
        rw [eq,Nat.cast_succ];linarith only [gn (w+1)]
      have inN : i+1≤N := by omega
      let P:=extend x root bp mp ep.le hx (feas 0 (by omega)) (order.monotone (Nat.zero_le (i+1))) (prefixEnds _ inN)
        (good (i+1) (by omega)) (sr _ inN) (by simpa using ledger)
      let τ:=fun w=>σ (i+1+w)
      have ord : StrictMono τ := fun _ _ hi=>order (Nat.add_lt_add_left hi _)
      have finish : τ l=σ k := congrArg σ endeq
      have bound:=ih (q+1) τ ord l (by omega) (by rw [finish];exact before kn)
        (by push_cast;convert geom using 1; ring_nf) (by push_cast;convert gap using 1 <;> ring_nf)
        (by rw [finish];exact (total_mono x B (order.monotone kn)).trans cap)
        (fun w hw=>feas (i+1+w) (by omega)) P (by
          rw [finish];change total x B (σ k)-total x B (σ (i+1))≤A (i+1)
          dsimp only [A] at cross ⊢;linarith only [cross]) (w+1) (by
          rw [finish];change total x B (σ k)-total x B (σ (i+1))<_
          have nn:=(by rw [zero] : 0≤A 0).trans (mono (Nat.zero_le (i+1)))
          dsimp only [A] at lev nn ⊢;linarith only [lev,nn])
      have ek : (i:ℝ)+1+l=k := by exact_mod_cast endeq
      dsimp only [g];linarith only [bound,ek]
    have lvl : A N<m*(1/(16*d))^n := level
    cases n with
    | zero => exact absurd lvl (by rw [pow_zero,mul_one];exact not_lt.mpr (good N one))
    | succ n =>
      have main:=SeparableLogisticLevelPulse.count A N g gn dp du mp ap first zero mono spread pulse N le_rfl one n lvl
      have log:=Real.log_le_log (div_pos (mp.trans_le (good N one)) mp) (div_le_div_of_nonneg_right Au mp.le)
      let z:=Real.log (U/m)/Real.log (3/2)
      have pay : (N:ℝ)≤a*(1+z)+∑ j∈Finset.range (n+1),(1+g (j+1)) := main.trans (by dsimp only [z];gcongr)
      change (N:ℝ)≤(1+z)*a+∑ j∈Finset.range (n+1),(1+g (j+1))
      linarith only [pay]

end LongTails.Proofs.SeparableLogisticLevelWindow

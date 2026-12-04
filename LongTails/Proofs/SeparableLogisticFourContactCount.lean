import LongTails.Proofs.SeparableLogisticFourContactInterval
import LongTails.Proofs.SeparableLogisticTouchWindows

namespace LongTails.Proofs.SeparableLogisticFourContactCount

open SeparableLogisticTrajectory SeparableLogisticCounting SeparableLogisticCoverage SeparableLogisticTouchWindows
open scoped RealInnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma bound {n:ℕ} (x:Fin n → E) (hn:n=4) (u:E) {g B θ d m:ℝ} (hu:‖u‖=1)
    (gp:0<g) (gu:g≤1) (sep:∀ a,g≤⟪u,x a⟫) (hx:∀ a,‖x a‖≤1)
    (bp:0<B) (tp:0<θ) (dp:0<d) (mp:0<m) (z:Fin n) (s l J T:ℕ)
    (endT:s+l≤T) (norm:∀ a,a≠z → 1/2≤‖x a‖^2)
    (angle:∀ a,a≠z → ∀ b,b≠z → a≠b → -d≤⟪x a,x b⟫)
    (quiet:∀ t,s≤t → t<s+l → z∉touch x B θ t)
    (feas:∀ t<l,∀ i,0≤⟪point x B (s+t),x i⟫) (mass:∀ t<T,m≤∑ i,weight x B t i)
    (size:(n:ℝ)*θ≤g^2*m/8) (coal:1/(B*θ)≤g^2*m/4)
    (thermal:1/(B*θ)+(n:ℝ)*T*θ≤d*m) (grow:total x B T<(1/(16*d))^J*m) : l<2*(J+1)^2 := by
  let σ:=fun j:ℕ=>s+j
  let G:=Finset.univ.erase z
  have card : G.card=3 := by
    have c:=Finset.card_erase_add_one (s:=Finset.univ) (Finset.mem_univ z)
    change G.card+1=Finset.univ.card at c
    rw [Finset.card_univ,Fintype.card_fin] at c;omega
  have inside : confined (block x B θ σ) G 0 l := by
    intro t tl i mem
    obtain ⟨v,iv,iv'⟩:=Finset.mem_biUnion.mp mem
    obtain ⟨v1,v2⟩:=Finset.mem_Ico.mp iv
    change s+(0+t)≤v at v1
    change v<s+(0+t+1) at v2
    exact Finset.mem_erase.mpr ⟨fun eq=>quiet v (by omega) (by omega) (eq ▸ iv'),Finset.mem_univ _⟩
  apply SeparableLogisticTouchWindows.count x hx bp tp dp mp σ (fun _ _ h=>Nat.add_lt_add_left h s) l J T G card
    (fun a ha b hb h=>angle a (Finset.mem_erase.mp ha).1 b (Finset.mem_erase.mp hb).1 h)
    (fun a ha=>norm a (Finset.mem_erase.mp ha).1) endT feas inside (fun t _ ht=>mass t (ht.trans_le endT)) thermal
  · have sn:0≤total x B (σ 0):=Finset.sum_nonneg fun i _=>coeff_nonneg _ _ _ _
    exact (sub_le_self _ sn).trans_lt ((total_mono x B endT).trans_lt grow)
  · intro j jl a
    exact no_singleton x u a (s+j) hx hu (sep a) gp gu mp bp tp (by simpa using size) coal
      (feas j (by omega) a) (mass _ (by omega)) (mass _ (by omega))

end LongTails.Proofs.SeparableLogisticFourContactCount

import LongTails.Proofs.SeparableLogisticNestedPair.FiveExecution
import LongTails.Proofs.SeparableLogisticNestedPair.FiveIntermediate

namespace LongTails.Proofs.SeparableLogisticNestedPair
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution (stoppedStep)
open SeparableLogisticThreeSampleTime (epochs pairs)
open ExpandedClock (horizon)
noncomputable section

lemma heatUpper {c v:ℝ} (big:(10:ℝ)^100≤v) (phys:v≤c) :
    ThermalResolution.heat (Shooting.resolution c v) ≤ 10^152*c^2*v*(1+Real.log c) := by
  have vp:0<v:=by linarith only [big]
  have cp:0<c:=vp.trans_le phys
  have cl:1≤c:=by linarith only [big,phys]
  have q0:0<Shooting.resolution c v:=by dsimp [Shooting.resolution]; positivity
  have ql:Shooting.resolution c v≤c^6:=by
    have c2:10^150≤c^2:=by
      have b:=pow_le_pow_left₀ (by norm_num : 0≤(10:ℝ)^100) (big.trans phys) 2
      norm_num at b ⊢;linarith only [b]
    calc _≤c^2*c^2*c := mul_le_mul (mul_le_mul_of_nonneg_right c2 (sq_nonneg c)) phys vp.le (by positivity)
         _=c^5 := by ring
         _≤c^6 := pow_le_pow_right₀ cl (by decide)
  have l:=Real.log_le_log q0 ql
  rw [Real.log_pow] at l
  have h:16+8*Real.log (Shooting.resolution c v)≤100*(1+Real.log c):=by
    norm_num at l
    linarith only [l,Real.log_nonneg cl]
  exact (mul_le_mul_of_nonneg_left h q0.le).trans_eq (by unfold Shooting.resolution;ring)

lemma highAtSize {p:Params} (hn:(p.n:ℕ)=5) (rp:0<p.R) (gp:0<p.γ)
    {v:ℝ} (large:(10:ℝ)^100≤v) (phys:v≤(p.R/p.γ)^2)
    (η:ℝ) (rate:0<η) (T:ℕ)
    (cap:T≤⌊(p.R/p.γ)^2*v^2/10^22⌋₊)
    (heat:ThermalResolution.heat (Shooting.resolution ((p.R/p.γ)^2) v)≤η*p.R^2/(p.n:ℝ)) (gap:5*p.ε<max (1/((p.R/p.γ)^2)^4) (1/(Shooting.resolution ((p.R/p.γ)^2) v))) :
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R
  let B:=η*p.R^2/(p.n:ℝ)
  have rn:(p.n:ℝ)=5:=by exact_mod_cast hn
  have cp:0<c:=by positivity
  have bp:0<B:=by dsimp only [B];rw [rn];positivity
  have eq:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];rw [rn];field_simp
  have fee : c*g^2=1 := by dsimp only [c,g];field_simp
  have gam : p.R*g=p.γ:=by dsimp only [g];field_simp
  have gpos:0<g:=div_pos gp rp
  have tu:(T:ℝ)≤c*v^2/10^22:=(Nat.cast_le.mpr cap).trans (Nat.floor_le (by positivity))
  rw [←eq]
  have hot:ThermalResolution.heat (Shooting.resolution c v)≤B:=heat
  obtain ⟨A⟩:=Shooting.chooseCalendar large phys
  obtain ⟨x,match'⟩:=Shooting.fixed A.scale hot A.high
  have Kp:0<epochs A.δ:=by
    by_contra! e
    have z:=Nat.le_zero.mp e
    have q:=(SeparableLogisticThreeSampleTime.rounds A.scale.core.pos A.scale.core.tiny).1
    rw [z] at q;norm_num at q
  have Pp:0<pairs A.δ 16384:=by dsimp only [pairs];exact Nat.ceil_pos.mpr (by positivity [A.scale.core.pos])
  have prep:Shooting.Prepared x A.δ A.r B A.N A.burn:=
    ⟨A.scale,match',A.integer,A.odd,A.term,A.live,Kp,Pp⟩
  exact prep.miss hot A.high hn gpos rp gam fee gap T (Nat.cast_lt.mp (tu.trans_lt A.low))


lemma variableLower {p:Params} (hn:(p.n:ℕ)=5) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (small:p.ε<Real.log 2)
    {v:ℝ} (large:(10:ℝ)^100≤v) (phys:v≤(p.R/p.γ)^2)
    (η:ℝ) (rate:0<η) (T:ℕ) (tp:0<T) (cap:T≤⌊(p.R/p.γ)^2*v^2/10^22⌋₊)
    (resources:p.ε*((p.R/p.γ)^2)^2*v^3*(1+Real.log ((p.R/p.γ)^2))≤1/10^160) :
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R
  let B:=η*p.R^2/(p.n:ℝ)
  let L:=1+Real.log c
  have rn:(p.n:ℝ)=5:=by exact_mod_cast hn
  have vp:0<v:=by linarith only [large]
  have v1:1≤v:=by linarith only [large]
  have cp:0<c:=vp.trans_le phys
  have c1:1≤c:=v1.trans phys
  have bp:0<B:=by dsimp only [B];rw [rn];positivity
  have eq:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];rw [rn];field_simp
  have fee:c*g^2=1:=by dsimp only [c,g];field_simp
  have gam:p.R*g=p.γ:=by dsimp only [g];field_simp
  have l1:1≤L:=by dsimp [L];linarith only [Real.log_nonneg c1]
  change p.ε*c^2*v^3*L≤1/10^160 at resources
  have tu:(T:ℝ)≤c*v^2/10^22:=(Nat.cast_le.mpr cap).trans (Nat.floor_le (by positivity))
  have t3:(T:ℝ)≤c^3:=tu.trans ((div_le_self (by positivity) (by norm_num)).trans
    (by simpa only [show c^3=c*c^2 by ring] using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp.le phys 2) cp.le))
  by_cases hot:ThermalResolution.heat (Shooting.resolution c v)≤B
  · apply highAtSize hn rp gp large phys η rate T cap hot
    apply lt_of_lt_of_le _ (le_max_right _ _)
    dsimp only [Shooting.resolution]
    rw [lt_div_iff₀ (by positivity)]
    have a:=pow_le_pow_right₀ v1 (show 1≤3 by decide)
    rw [pow_one] at a
    have u:=mul_le_mul_of_nonneg_left a (mul_nonneg ep.le (sq_nonneg c))
    have w:=le_mul_of_one_le_right (by positivity : 0≤p.ε*c^2*v^3) l1
    nlinarith only [resources,u,w]
  · rw [←eq]
    apply fiveAtStep hn (by linarith only [large,phys] : 100000≤c) (div_pos gp rp) fee rp gam bp ep small T tp t3
    let F:=c*v*L
    have f1:1≤F:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le c1 v1) l1
    have price:B*g^2≤10^152*F:=by
      calc _≤(10^152*c^2*v*L)*g^2 := mul_le_mul_of_nonneg_right ((le_of_not_ge hot).trans (heatUpper large phys)) (sq_nonneg g)
           _=10^152*F*(c*g^2):=by dsimp only [F];ring
           _=10^152*F:=by rw [fee,mul_one]
    have slope:1+2*B*g^2≤10^153*F:=by nlinarith only [f1,price]
    have u:=mul_le_mul (mul_le_mul_of_nonneg_right tu ep.le) slope
        (by positivity : 0≤1+2*B*g^2) (by positivity : 0≤c*v^2/10^22*p.ε)
    dsimp only [F] at u
    nlinarith only [u,resources]


lemma fivePrecision {p:Params} (hn:(p.n:ℕ)=5) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε)
    (small:p.ε<Real.log 2) (η:ℝ) (rate:0<η) (T:ℕ) (tp:0<T) :
    let c:=(p.R/p.γ)^2
    let v:=min c ((1/(10^160*p.ε*c^2*(1+Real.log c)))^(1/(3:ℝ)))
    (10:ℝ)^100≤v → T≤⌊c*v^2/10^22⌋₊ →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  intro c v large cap
  have vp:0<v:=by linarith only [large]
  have phys:v≤c:=min_le_left ..
  have cp:0<c:=vp.trans_le phys
  have cl:1≤c:=by linarith only [large,phys]
  let L:=1+Real.log c
  let D:=10^160*p.ε*c^2*L
  have lp:0<L:=by dsimp [L];linarith only [Real.log_nonneg cl]
  have dp:0<D:=by dsimp [D];positivity
  have u:v≤(1/D)^(1/(3:ℝ)):=min_le_right ..
  have pw:((1/D)^(1/(3:ℝ)))^3=1/D:=by
    rw [one_div (3:ℝ)];exact Real.rpow_inv_natCast_pow (by positivity) (by decide : (3:ℕ)≠0)
  apply variableLower hn rp gp ep small large phys η rate T tp cap
  have le: v^3*D≤1:=(le_div_iff₀ dp).mp ((pow_le_pow_left₀ vp.le u 3).trans_eq pw)
  change p.ε*c^2*v^3*L≤1/10^160
  dsimp only [D] at le
  nlinarith only [le]

end
end LongTails.Proofs.SeparableLogisticNestedPair

import LongTails.Proofs.SeparableLogisticIsotonic.CentralGuards
import LongTails.Proofs.SeparableLogisticIsotonic.CentralSelected
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodSelectedHard
import LongTails.Proofs.SeparableLogisticIsotonic.CentralSmall

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralResult

open LongTails.Algorithms.SeparableLogisticContactStep


open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution CentralDesign CentralUnits CentralCapacity
open CentralFactor
open LogisticRenewal.Thermal LogisticRenewal.Motif.Segments LogisticRenewal.Period.Clock

private lemma count_product {x b:ℝ} {i k:ℕ} (h:x≤b*(i:ℝ)*((k:ℝ)+1)) :
    x≤b*((i*(k+1):ℕ):ℝ) := by
  simpa only [Nat.cast_mul,Nat.cast_add_one,mul_assoc] using h

private lemma trade (x h z ε a:ℝ) : x*((h*z)*ε)*a=x*(h*ε)*(a*z) := by ring

private lemma affordable {t s a d c w:ℝ} (paid:t*a*d≤c) (hit:c≤a*w) (count:w≤d*s)
    (ap:0<a) (dp:0<d) : t≤s := by
  apply le_of_mul_le_mul_left (a:=a*d) _ (mul_pos ap dp)
  calc
    a*d*t = t*a*d := by ring
    _ ≤ c := paid
    _ ≤ a*w := hit
    _ ≤ a*(d*s) := mul_le_mul_of_nonneg_left count ap.le
    _ = a*d*s := (mul_assoc ..).symm

set_option maxHeartbeats 600000 in
lemma hard {p:Params} (ep:0<p.ε) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ)
    {C₀ η:ℝ} (step:0<η) {T d:ℕ} :
    let z:=Real.log (p.n:ℝ)
    let C:=(p.R/p.γ)^2
    let y:=max (z^2) (C/2)
    let h:=LongTails.Algorithms.SeparableLogisticContactStep.scale (p.n:ℝ) C₀ p.ε
    10000000000≤z → 2147483648*z≤C₀ → ResourceWindow.valid (p.n:ℝ) p.ε z C₀ y → C≤2*z^4 →
      C₀≤C → VariableReserve.Fits z C₀ C d → T≤⌊C₀/(h*p.ε*(2^(3*d+143)*boost z y))⌋₊ →
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  intro z C y h large floor win price ck fits cnt
  have lg:100000000≤z:=by linarith only [large]
  have big:=explicit_threshold large
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have n1:1≤(p.n:ℝ):=by exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have c1:1≤C₀:=by linarith only [lg,floor]
  have cp:=zero_lt_one.trans_le c1
  obtain ⟨ge,cross,_⟩:=Balance.crossing n1 c1 ep
  have pos:0<h:=np.trans_le ge
  have z1:1≤z:=by linarith only [large]
  have yl:z^2≤y:=le_max_left ..
  have yu:y≤z^4:=max_le (pow_le_pow_right₀ z1 (by decide)) (by linarith only [price])
  have pc:C≤2*y:=by linarith only [show C/2≤y from le_max_right ..]
  have ub:= (factors (by linarith only [large]) yl yu).2.2.1
  let D:=(2:ℝ)^(3*d+143)*boost z y
  have first:4096≤(2:ℝ)^(3*d+143):=(show (4096:ℝ)≤2^12 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have d4:4096≤D:=first.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ub (show 0≤(2:ℝ)^(3*d+143) from pow_nonneg (by norm_num) _))
  have dp:0<D:=lt_of_lt_of_le (by norm_num : (0:ℝ)<4096) d4
  have ratio:0≤C₀/(h*p.ε*D):=div_nonneg cp.le (mul_nonneg (mul_pos pos ep).le dp.le)
  have duration: (T:ℝ)≤C₀/(h*p.ε*D):=(Nat.cast_le.mpr cnt).trans (Nat.floor_le ratio)
  have paid: (T:ℝ)*(h*p.ε)*D≤C₀:=by simpa only [mul_assoc] using (le_div_iff₀ (mul_pos (mul_pos pos ep) dp)).mp duration
  let hot:=h*boost z y
  by_cases low:η*p.R^2≤hot
  · apply CentralSmall.hard (p:=p) (z:=z) ck rfl (by linarith only [large]) floor pc yl yu big ep he rp yp win step low
    have thermal:0≤(T:ℝ)*(hot*p.ε):=mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg pos.le (zero_le_one.trans ub)) ep.le)
    have paid':(T:ℝ)*(hot*p.ε)*(2:ℝ)^(3*d+143)≤C₀:=(trade (T:ℝ) h (boost z y) p.ε ((2:ℝ)^(3*d+143))).le.trans paid
    exact (mul_le_mul_of_nonneg_left first thermal).trans (paid'.trans ck)
  · let J:=levels z
    let q:=Real.sqrt (Real.sqrt (h/donor z y))
    let A:=q^4
    let b:=q^2
    let c:=C₀-(d:ℝ)*(C₀/(256*J))
    let Q:=max 16 C
    let P:=(2+hot+(p.n:ℝ)+A+C)^4
    let κ:=20*Real.log P+2
    let L:=16384*(1+C+Q+(J:ℝ)+κ)^2
    let σ:=2048*L^3
    obtain ⟨fea,fee,csmall,cC,b1,area,kp,K,a,B,bd,mass,count⟩:=
      CentralSelected.choose (n:=(p.n:ℝ)) (C:=C₀) (K:=C) (z:=z) fits ck pc rfl (by linarith only [large]) floor (ck.trans pc) yl yu big np ep win
    change CentralEngineering.Feasible p.n hot p.ε C A b κ L σ P at fea
    have N16:16≤(p.n:ℝ):=by linarith only [Real.log_le_sub_one_of_pos np,show 100000000≤Real.log (p.n:ℝ) from lg]
    change c+(2*LogisticRenewal.Motif.cheapestRadix (C+5) J+40)≤C at fee
    have guards:PhysicalGuards p.n J A b c Q C L (hot/(p.n:ℝ)) P p.ε:=
      CentralGuards.verify np N16 (zero_le_one.trans csmall) (cC.trans ck) (le_max_right ..)
        (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ)<16) (le_max_left ..))) b1
        (show A=b^2 by dsimp only [A,b];ring) kp rfl area (by linarith only [fee]) fea
    let g:=p.γ/p.R
    have gp:0<g:=div_pos yp rp
    have cg:g^2*C=1:=by dsimp only [g,C];field_simp
    have eq:p.R*g=p.γ:=by dsimp only [g];field_simp
    obtain ⟨I,miss⟩:=B.hard guards gp cg rp eq he bd mass (by rw [div_mul_cancel₀ _ np.ne'];exact le_of_not_ge low)
    let S:=Fintype.card (Active B.G.outerPick)*(B.fine.N+1)
    have count': (envelope (131072*h) C₀:ℝ)≤D*(S:ℝ):=count_product (b:=D) (i:=Fintype.card (Active B.G.outerPick)) (k:=B.fine.N) count
    have lim:(T:ℝ)≤S:=affordable paid cross count' (mul_pos pos ep) dp
    exact ⟨I,fun j hj=>miss j (hj.trans (Nat.cast_le.mp lim))⟩

end LongTails.Proofs.SeparableLogisticIsotonic.CentralResult

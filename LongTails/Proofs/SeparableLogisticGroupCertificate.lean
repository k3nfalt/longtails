import LongTails.Proofs.SeparableLogisticGroupAngles
import LongTails.Proofs.SeparableLogisticGroupSupport

namespace LongTails.Proofs.SeparableLogisticGroupCertificate

open SeparableLogisticNestedFrame SeparableLogisticGroupSelection
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma cap {ι : Type*} [DecidableEq ι] (G : Finset ι) (q : ι → ℝ) (half : ∀ i,1/2≤q i)
    (mass : (∑ i∈G,q i)≤G.card/2+1/8) : ∀ i∈G,q i≤1 := by
  intro i hi
  have apart:=Finset.sum_le_sum (s:=G.erase i) (fun j _=>half j)
  simp only [Finset.sum_const,nsmul_eq_mul] at apart
  rw [←Finset.sum_erase_add G q hi] at mass
  have count : ((G.erase i).card:ℝ)+1=G.card := by exact_mod_cast Finset.card_erase_add_one hi
  linarith only [apart,mass,count]

lemma size {k n l : ℝ} (kp : 2≤k) (large : 2^30*k^4≤n) (ell : n/4≤l) :
    1≤l ∧ 2*(l+1)*(48*k^2)≤l^2/4 := by
  have kn : 0≤k := by linarith only [kp]
  have k2 : 2≤k^2 := by nlinarith only [mul_le_mul_of_nonneg_right kp kn,kp]
  have k4 : k^2≤k^4 := by nlinarith only [sq_nonneg (k^2-1),k2]
  have lp : 1024*k^2≤l := by nlinarith only [large,k4,ell,sq_nonneg k]
  have one : 1≤l := by linarith only [k2,lp]
  exact ⟨one,by nlinarith only [mul_le_mul_of_nonneg_right lp (show 0≤l by linarith only [one]),mul_le_mul_of_nonneg_right one (sq_nonneg k),sq_nonneg l]⟩

lemma angular {n r : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {e κ τ b A S c g : ℝ}
    (F : Frame x e κ r) (G : Family x F b) (rn : 0<r) (vn : ∀ j<r,‖F.v j‖≤1)
    (en : 0≤e) (kn : 0≤κ) (tn : 0≤τ) (tu : τ≤1/100) (bn : 0≤b) (bu : b≤1/1000)
    (tax : (G.G.card:ℝ)*b≤1/100) (cold : ∀ j<r,(∑ i∈G.Gᶜ,F.weights j i)≤τ)
    (q : Fin n → ℝ) (half : ∀ i,1/2≤q i) (mass : (∑ i∈G.G,q i)≤G.G.card/2+1/8)
    (w : E) (feas : ∀ i,0≤⟪w,x i⟫) (ap : 0<A) (sp : 0≤S) (scale : A*F.h 0=S) (init : (n:ℝ)/2≤S)
    (vec : w=S • F.p 0) (raw : 2*⟪w,F.v 0⟫≤A*(1-‖F.v 0‖^2+e))
    (u : E) (hu : ‖u‖=1) (gp : 0<g) (cg : c*g^2=1) (sep : ∀ i,g≤⟪u,x i⟫) (wsep : S*g≤⟪u,w⟫) :
    let k:ℝ:=G.G.card
    let C:=k+(n:ℝ)^2/(((n:ℝ)-k)^2-k)
    let h:=(r+2)*e+2*κ+2*r*(k+2)*τ
    let P:=k-‖∑ i∈G.G,x i‖^2+h
    2^30*k^4≤n → A≤2*(k+1) → ‖w-(∑ i∈G.G,q i • x i)‖^2≤((n:ℝ)-k)^2/4+(n+1)*τ →
    0≤P ∧ P≤2*max 0 (c-C)+4*h+2*τ := by
  intro k C h P large au outside
  let T:=∑ i∈G.G,x i
  let z:=fun j=>∑ i∈G.G.erase (G.label j),F.weights j i
  let t:=fun j=>∑ i∈G.Gᶜ,F.weights j i
  let l:=(((n:ℝ)-k)^2-k)/(2*n)
  let D:=(r:ℝ)+2+(r+2)*e+2*κ-‖(∑ j∈Finset.range r,F.v j)+(x F.i+x F.j)‖^2
  have card : k=(r:ℝ)+2 := by dsimp only [k];rw [G.count];push_cast;rfl
  have kp : 2≤k := by linarith only [card,Nat.cast_nonneg (α:=ℝ) r]
  have hn : 0≤h := by dsimp only [h];positivity
  have ep : e≤h := by
    have z:=mul_le_mul_of_nonneg_right kp en
    rw [card] at z
    dsimp only [h];nlinarith only [z,en,kn,mul_nonneg (mul_nonneg (show 0≤2*(r:ℝ) by positivity) (by linarith only [kp] : 0≤k+2)) tn]
  have np : 0<(n:ℝ) := (show 0<2^30*k^4 by positivity).trans_le large
  have cp : 0<c := pos_of_mul_pos_left (by linarith only [cg] : 0<c*g^2) (sq_nonneg g)
  obtain ⟨same,prob,energy,fee,_,_⟩:=SeparableLogisticGroupMeasure.physical x hx F G bn bu tax vn tu cold
  change T=_ at same
  have bill:=SeparableLogisticGroupCharge.bill x hx F kn (Nat.cast_nonneg G.G.card) vn (fun j=>x (G.label j)) z t cold energy
  dsimp only at bill;rw [←same] at bill
  obtain ⟨dn,pn,dp,_⟩:=bill fee
  change 0≤D at dn
  change 0≤(r:ℝ)+2-‖T‖^2+h at pn
  rw [←card] at pn
  change D≤7/3*((r:ℝ)+2-‖T‖^2+h) at dp
  rw [←card] at dp
  change D≤7/3*P at dp
  change 0≤P at pn
  have score:=SeparableLogisticGroupCharge.score x hx F rn en kn ap sp scale vn w vec raw G.label prob
  dsimp only at score;rw [←same] at score
  have coeff : 2*((r:ℝ)+2)=2*k := by rw [card]
  rw [coeff] at score
  change ⟪w,T⟫≤2*k*A*(D+e) at score
  have M : 2*k*A≤6*k^2 := by nlinarith only [mul_le_mul_of_nonneg_left au (by linarith only [kp] : 0≤2*k),mul_le_mul_of_nonneg_right kp (by linarith only [kp] : 0≤k)]
  have pay : ⟪w,T⟫≤48*k^2*(P+h) := by
    have add : D+e≤3*(P+h) := by linarith only [dp,ep,pn,hn]
    nlinarith only [score,mul_le_mul_of_nonneg_right M (add_nonneg dn en),mul_le_mul_of_nonneg_left add (sq_nonneg k),
      mul_nonneg (sq_nonneg k) (add_nonneg pn hn)]
  obtain ⟨qp,ell,heat,_⟩:=SeparableLogisticGroupThreshold.scale kp large
  obtain ⟨one,payM⟩:=size kp large ell
  have reserve:=SeparableLogisticGroupSupport.reserve x G.G q half (cap G.G q half mass) w feas (fun i hi=>by
    linarith only [(SeparableLogisticGroupGram.band x hx G.G bn tax (by linarith only [bu]) G.unit G.angle i hi).1])
    one hn payM outside pn pay
  have sepu : k*g≤⟪u,T⟫ := by
    have lo:=Finset.sum_le_sum (s:=G.G) (fun i _=>sep i)
    simpa only [T,k,Finset.sum_const,nsmul_eq_mul,inner_sum] using lo
  have cone : (S+k*l)^2≤c*‖w+l • T‖^2 := by
    have low:=real_inner_le_norm u (w+l • T)
    rw [hu,one_mul,inner_add_right,real_inner_smul_right] at low
    have lp : 0≤l := by change 1≤l at one;linarith only [one]
    have cost : (S+k*l)*g≤‖w+l • T‖ := by nlinarith only [low,wsep,mul_le_mul_of_nonneg_left sepu lp]
    have p:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤(S+k*l)*g) cost 2) cp.le
    nlinarith only [p,congrArg (fun zz:ℝ=>(S+k*l)^2*zz) cg]
  change ‖w+l • T‖^2+l^2/2*P≤((n:ℝ)-k)^2/4+(n+1)*τ+k*(l^2-1/4)+2*l^2*h at reserve
  have paid:=SeparableLogisticGroupSupport.price np (by linarith only [kp] : 0≤k) cp init qp cone (D:=P) (t:=2*h+τ)
  have actual:=paid (by change _≤(((n:ℝ)-k)^2-k)/4+k*l^2+l^2*(2*h+τ);nlinarith only [reserve,mul_le_mul_of_nonneg_right heat tn])
  exact ⟨pn,by change P≤2*max 0 (c-C)+2*(2*h+τ) at actual;linarith only [actual]⟩

end LongTails.Proofs.SeparableLogisticGroupCertificate

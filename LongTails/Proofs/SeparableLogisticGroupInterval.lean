import LongTails.Proofs.SeparableLogisticGroupCertificate
import LongTails.Proofs.SeparableLogisticGroupCold
import LongTails.Proofs.SeparableLogisticFifthCold

namespace LongTails.Proofs.SeparableLogisticGroupInterval

open SeparableLogisticTrajectory SeparableLogisticFirstFaceEnergy SeparableLogisticCoverage
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma stable {n r : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (u : E) (hu : ‖u‖=1)
    {g c B θ κ e m τ : ℝ} (gp : 0<g) (cg : c*g^2=1) (sep : ∀ i,g≤⟪u,x i⟫)
    (rn : 0<r) (bp : 0<B) (tp : 0<θ) (mp : 0<m) (mu : m≤1) (kp : 0<κ) (ku : κ≤1)
    (en : 0≤e) (tn : 0≤τ) (size : (n:ℝ)*θ≤κ*m/8)
    (coal : 1/(B*θ)≤κ*m/4) (wake : 2/(B*θ)+(n:ℝ)*θ≤e*m) (heat : 2*(n:ℝ)≤B*m)
    (s : ℕ → ℕ) (H : ℕ → ℝ) (T z : ℕ) (start : 1≤s 0) (endT : z+1<T) (endZ : s r≤z)
    (initial : H 0=total x B (s 0)) (order : ∀ j<r,s j≤s (j+1) ∧ s (j+1)≤s r)
    (first : ∀ j≤r,s 0≤s j) (delta : ∀ j<r,H (j+1)=total x B (s (j+1))-total x B (s j))
    (floor : ∀ j<r,m≤H (j+1)) (halves : ∀ j<r,2*H (j+1)≤H j)
    (slow : 2*(total x B z-total x B (s 0))≤total x B (s 0)) (light : 2*(∑ i,weight x B (s r) i)≤H r)
    (ledger : 2*(n:ℝ)*T/B≤e*m^2) (drift : (n:ℝ)*T*θ≤m*τ)
    (mass : ∀ j<T,m≤∑ i,weight x B j i) (feas : ∀ j≤r,∀ i,0≤⟪point x B (s j),x i⟫) :
    let k:ℝ:=r+2
    let C:=k+(n:ℝ)^2/(((n:ℝ)-k)^2-k)
    let h:=k*e+2*κ+2*r*(k+2)*τ
    2^30*k^4≤n → (n:ℝ)*(h+τ)≤1/4096 → c≤C+1/(128*n) →
    ∃ G : Finset (Fin n),G.card=r+2 ∧ (∀ i∈G,1/2≤‖x i‖^2) ∧
      (∑ i∈G,∑ j∈G,max 0 (-⟪x i,x j⟫))≤512*(max 0 (c-C)+h+τ) ∧
      (∀ j,s 0≤j → j<z → touch x B θ j⊆G) := by
  intro k C h large fee near
  have kr : 2≤k := by dsimp only [k];linarith only [Nat.cast_nonneg (α:=ℝ) r]
  have kr0 : 0<k := by linarith only [kr]
  have hn : 0≤h := by dsimp only [h];positivity
  have nn : 0≤(n:ℝ) := by positivity
  have wide : (10:ℝ)^6≤n := by
    have q:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) kr 4
    nlinarith only [q,large]
  have np : 0<(n:ℝ) := by linarith only [wide]
  have n1 : 1≤(n:ℝ) := by linarith only [wide]
  have tu : τ≤1/100 := by nlinarith only [fee,mul_le_mul_of_nonneg_right n1 tn,mul_nonneg nn hn]
  have tail : 0≤2*r*(k+2)*τ := by positivity
  have pay : (n:ℝ)*(k*e+2*κ)≤1/128 := by
    dsimp only [h] at fee
    nlinarith only [fee,mul_nonneg nn tail,mul_nonneg nn tn]
  have hist:=SeparableLogisticFirstFaceEnergy.initial x B
  rw [Fintype.card_fin] at hist
  have base : (n:ℝ)/2≤H 0 := initial ▸ hist ▸ total_mono x B start
  have sp : 0<H 0 := by linarith only [base,np]
  have stop : s r+1<T := by omega
  obtain ⟨F,p,w,v,vs,wu,ws,raw,scale⟩:=SeparableLogisticNestedFrame.build x hx u sep bp tp mp en kp ku size coal wake s H r T
    initial sp stop ledger feas order delta floor halves (mass _ (by omega)) (mass _ (by omega)) light
  let q:=coeff x B (s 0)
  let W:=point x B (s 0)
  have half i : 1/2≤q i:=SeparableLogisticTriple.initial_weight x B _ start i
  have past:=energy x bp hx (by simpa using heat) start (fun j _ hj=>mass _ (by have t:=first _ le_rfl;omega))
  have radius : ‖W‖=H 0*‖F.p 0‖ := by rw [show W=H 0 • F.p 0 from (p 0 (Nat.zero_le _)).symm,norm_smul,Real.norm_eq_abs,abs_of_pos sp]
  rw [Fintype.card_fin,←show W=point x B (s 0) from rfl,radius,←initial] at past
  let b:=1/(1000*k)
  have bpos : 0<b := by dsimp only [b];positivity
  have bk : b*k=1/1000 := by dsimp only [b];field_simp
  have bu : b≤1/1000 := by nlinarith only [bk,mul_le_mul_of_nonneg_right kr bpos.le,bpos]
  obtain ⟨A,short,rad,weights,frozen⟩:=SeparableLogisticGroupSelection.isolate x hx F en kp.le gp cg u hu sep (fun j jr=>(vs j jr).1)
    (fun j jr=>(vs j jr).2) wu ws q half initial.symm ((point_eq x B _).symm.trans (p 0 (Nat.zero_le _)).symm) base past large pay near
  change 1-b≤‖F.p 0‖ at rad
  have count : (A.G.card:ℝ)=k := by rw [A.count];push_cast;rfl
  have tax : (A.G.card:ℝ)*b≤1/100 := by rw [count,mul_comm,bk];norm_num
  have hot i (ig : i∉A.G) := SeparableLogisticFourthFreeze.cold x hx bp (by positivity : 0<θ/2)
    (by rw [show 1/(B*(θ/2))=2*(1/(B*θ)) by ring];nlinarith only [coal,mul_le_mul_of_nonneg_right ku mp.le,mu])
    start wide (by rw [←initial];nlinarith only [short,mul_le_mul_of_nonneg_left bu nn]) slow
    (by rw [←initial,←show W=point x B (s 0) from rfl,radius];nlinarith only [mul_le_mul_of_nonneg_left rad sp.le,mul_le_mul_of_nonneg_left bu sp.le,sp]) i
    (by change 3/4*‖W‖≤⟪W,x i⟫;rw [radius,show W=H 0 • F.p 0 from (p 0 (Nat.zero_le _)).symm,real_inner_smul_left];nlinarith only [mul_le_mul_of_nonneg_left (frozen i ig) sp.le])
  have cool i (ig : i∉A.G) t (t1 : 1≤t) (tz : t≤z) : weight x B t i≤θ := (hot i ig t t1 tz).trans (by linarith only [tp])
  have cold j (jr:j<r) : (∑ i∈A.Gᶜ,F.weights j i)≤τ := by
    simp_rw [w j jr,delta j jr]
    have ord:=order j jr
    apply SeparableLogisticFifthCold.fraction x A.G tp.le mp tn ord.1 (by omega : s (j+1)≤T) drift
      (fun i ig t sl st=>cool i (Finset.mem_compl.mp ig) t (by have h:=first j jr.le;omega) (by omega))
    rw [←delta j jr];exact floor j jr
  have id : A.label 0∈A.G := by rw [A.bij];exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have gain:=floor 0 rn
  have ap:=mp.trans_le gain
  have firstStep:=order 0 rn
  change s 0≤s 1 ∧ s 1≤s r at firstStep
  have shortA : H 1≤2*(A.G.card+1:ℝ) := by
    have z':=SeparableLogisticGroupCold.short x hx A.G bp tp.le mp
      (by nlinarith only [size,mul_le_mul_of_nonneg_right ku mp.le,mu])
      firstStep.1 (by omega : s 1≤T) (feas 0 (Nat.zero_le _)) (by
        have em : e≤1/100 := by
          have nh : (n:ℝ)*e≤1/128 := by nlinarith only [pay,mul_nonneg nn (show 0≤k*e-e by nlinarith only [mul_le_mul_of_nonneg_right kr en,en]),mul_nonneg nn kp.le]
          nlinarith only [nh,mul_le_mul_of_nonneg_right n1 en]
        nlinarith only [ledger,mul_le_mul_of_nonneg_left (by nlinarith only [em,mul_le_mul_of_nonneg_right mu en] : e*m≤1/4) mp.le])
      (fun j sj js i ig=>cool i ig j (by omega) (by omega)) (F.v 0) (A.label 0)
      ((A.radius 0 rn).trans (by linarith only [bu])) (by linarith only [A.unit _ id,bu])
    rw [←delta 0 rn] at z';exact z' gain (v 0 rn)
  have bill : ‖W-(∑ i∈A.G,q i • x i)‖^2≤((n:ℝ)-A.G.card)^2/4+(n+1)*τ := by
    dsimp only [W];rw [point_eq x B (s 0)]
    refine SeparableLogisticGroupCold.outside x hx A.G q (coeff_nonneg x B _) (by positivity : 0≤(T:ℝ)*θ) ?_ tn (by linarith only [tu]) ?_
    · nlinarith only [drift,mul_le_mul_of_nonneg_right mu tn]
    · intro i ig
      have cb:=coeff_interval_le x B θ 1 (s 0) start i (fun t t1 ts=>cool i (Finset.mem_compl.mp ig) t t1 (by have aa:=first _ le_rfl;omega))
      have ci : coeff x B 1 i=1/2 := by simp [coeff,weight,point]
      rw [ci] at cb
      have dt : ((s 0-1:ℕ):ℝ)*θ≤T*θ := by gcongr;have aa:=first _ le_rfl;omega
      change coeff x B (s 0) i≤_;linarith only [cb,dt]
  have wp : W=H 0 • F.p 0 := (p 0 (Nat.zero_le _)).symm
  have cert:=SeparableLogisticGroupCertificate.angular x hx F A rn (fun j jr=>(vs j jr).1) en kp.le tn tu bpos.le bu tax cold
    q half (by rw [count];exact weights) W (feas 0 (Nat.zero_le _)) ap sp.le (scale 0 rn) base wp (raw 0 rn)
    u hu gp cg sep (by rw [wp,real_inner_smul_right];exact mul_le_mul_of_nonneg_left ws sp.le)
    (by rw [count];exact large) shortA bill
  let P:=k-‖∑ i∈A.G,x i‖^2+h
  rw [count] at cert
  change 0≤P ∧ P≤2*max 0 (c-C)+4*h+2*τ at cert
  have gap : max 0 (c-C)≤1/(128*n) := max_le (by positivity) (by linarith only [near])
  have gfee : (n:ℝ)*max 0 (c-C)≤1/128 := by
    have t:=mul_le_mul_of_nonneg_left gap np.le
    have eq : (n:ℝ)*(1/(128*n))=1/128 := by field_simp
    linarith only [t,eq]
  have add : r*τ≤h := by
    dsimp only [h];nlinarith only [mul_le_mul_of_nonneg_right kr (mul_nonneg (Nat.cast_nonneg r) tn),en,kp.le,mul_nonneg kr0.le en,mul_nonneg (Nat.cast_nonneg r) tn]
  have tiny : 12*P+2*r*τ≤1 := by
    apply (mul_le_mul_iff_right₀ np).mp
    nlinarith only [mul_le_mul_of_nonneg_left cert.2 np.le,gfee,fee,mul_le_mul_of_nonneg_left add np.le,n1,mul_nonneg nn hn,mul_nonneg nn tn]
  have angles:=SeparableLogisticGroupAngles.physical x hx F A bpos.le bu tax kp.le tn (fun j jr=>(vs j jr).1) tu cold
  dsimp only at angles;rw [count] at angles
  change (12*P+2*r*τ≤1) → _≤70*P+3*r*(k+2)*τ at angles
  refine ⟨A.G,A.count,fun i hi=>by linarith only [A.unit i hi,bu],?_,?_⟩
  · have safe : 2*r*(k+2)*τ≤h := by dsimp only [h];nlinarith only [en,kp.le,mul_nonneg kr0.le en]
    nlinarith only [angles tiny,cert.2,safe,le_max_left 0 (c-C),hn,tn]
  · intro t st tz i mem
    by_contra bad
    have hit:= (Finset.mem_filter.mp mem).2
    linarith only [hit,hot i bad t (by omega) tz.le,tp]

end LongTails.Proofs.SeparableLogisticGroupInterval

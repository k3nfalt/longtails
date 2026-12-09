import LongTails.Proofs.SeparableLogisticTimerExecution

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticSampleCounts
open LongTails.Proofs.SeparableLogisticLevelWeights

abbrev Groups (k : ℕ) := ((Bool × Site k × Bool) ⊕ (Bool × Bool)) ⊕ ((Bool × Bool) ⊕ Unit)
noncomputable def copiesCore (k n : ℕ) := 4*sumCount k (n/256)
def copiesGate (n : ℕ) := 2*(n/64)
def mover (n : ℕ) := (n+15)/16
noncomputable def seed (k n : ℕ) := n-(2*copiesCore k n+2*copiesGate n+4*mover n)
noncomputable def count (k n : ℕ) : Groups k → ℕ :=
  Sum.elim (Sum.elim (fun u => copies k (n/256) u.2.1.1) fun _ => n/64)
    (Sum.elim (fun _ => mover n) (fun _ => seed k n))

lemma statistics (k n : ℕ) (hN : k+1 ≤ n/256) (hn : 512 ≤ n) :
    (∑ i,count k n i)=n ∧ (∀ i,0<count k n i) ∧
    (copiesCore k n:ℝ)/n ∈ Set.Icc (1/128:ℝ) (5/32) ∧
    (copiesGate n:ℝ)/n ∈ Set.Icc (1/64:ℝ) (1/32) ∧
    (mover n:ℝ)/(4*n) ∈ Set.Icc (1/64:ℝ) (1/16) ∧ 1/3 ≤ (seed k n:ℝ)/n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have ht := total hN
  have low : n/256 ≤ sumCount k (n/256) := by exact_mod_cast ht.1
  have up : sumCount k (n/256) ≤ 10*(n/256) := by exact_mod_cast ht.2
  have ca : n ≤ 128*copiesCore k n := by unfold copiesCore; omega
  have cb : 32*copiesCore k n ≤ 5*n := by unfold copiesCore; omega
  have ga : n ≤ 64*copiesGate n := by unfold copiesGate; omega
  have gb : 32*copiesGate n ≤ n := by unfold copiesGate; omega
  have ma : n ≤ 16*mover n := by unfold mover; omega
  have mb : 4*mover n ≤ n := by unfold mover; omega
  have sc : 2*copiesCore k n+2*copiesGate n+4*mover n+seed k n=n := by unfold seed copiesGate mover; omega
  have sm : n ≤ 3*seed k n := by unfold seed copiesGate mover; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [count,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,Fintype.sum_bool,
      Fintype.sum_prod_type,Finset.sum_add_distrib]
    dsimp only [copiesCore,copiesGate,sumCount] at sc
    omega
  · intro i; rcases i with ((⟨_,i,_⟩|⟨_,_⟩)|(⟨_,_⟩|⟨⟩))
    · change 0<copies k (n/256) i.1
      have H := positive hN i.1
      have N : (0:ℝ)<sumCount k (n/256) := by exact_mod_cast (by omega : 0<sumCount k (n/256))
      have R := (div_pos_iff_of_pos_right (by positivity : (0:ℝ)<2*sumCount k (n/256))).mp H
      exact_mod_cast R
    · change 0<n/64; omega
    · change 0<mover n; omega
    · change 0<seed k n; omega
  · rw [Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]; constructor <;>
      linarith only [show (n:ℝ) ≤ 128*copiesCore k n by exact_mod_cast ca,show 32*(copiesCore k n:ℝ) ≤ 5*n by exact_mod_cast cb]
  · rw [Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]; constructor <;>
      linarith only [show (n:ℝ) ≤ 64*copiesGate n by exact_mod_cast ga,show 32*(copiesGate n:ℝ) ≤ n by exact_mod_cast gb]
  · rw [Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]; constructor <;>
      linarith only [show (n:ℝ) ≤ 16*mover n by exact_mod_cast ma,show 4*(mover n:ℝ) ≤ n by exact_mod_cast mb]
  · rw [le_div_iff₀ hp]; linarith only [show (n:ℝ) ≤ 3*seed k n by exact_mod_cast sm]

lemma burn (μ ν : ℝ) (hμ : μ ∈ Set.Icc (1/128:ℝ) (5/32)) (hν : ν ∈ Set.Icc (1/64:ℝ) (1/32)) :
    (μ/128+ν/8)/4 ∈ Set.Icc (1/2048:ℝ) (1/512) := by
  constructor <;> linarith only [hμ.1,hμ.2,hν.1,hν.2]


noncomputable def certWeight (π : Site k → ℝ) : Groups k → ℝ :=
  Sum.elim (Sum.elim (fun j => π j.2.1*(if j.2.2 then (95/512:ℝ) else 159/512)) (fun _ => 0))
    (Sum.elim (fun _ => 1/512) (fun _ => 0))

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def coreSite (x : Site k → E) (fast : Bool → Bool → E) (j : Bool × Site k × Bool) :=
  x j.2.1 + (if j.2.2 then (1/128:ℝ) else -(1/128)) • (fast j.1 true+fast j.1 false)

noncomputable def rows (x : Site k → E) (fast : Bool → Bool → E) (slow : Bool → E)
    (gate : Bool × Bool → E) (seed : E) : Groups k → E :=
  Sum.elim (Sum.elim (coreSite x fast) gate) (Sum.elim (fun j => slow j.1+(1/2:ℝ) • fast j.1 j.2) (fun _ => seed))

lemma cert_positive (π : Site k → ℝ) (hp : ∀ i,0 ≤ π i) (j : Groups k) : 0 ≤ certWeight π j := by
  rcases j with ((⟨b,i,f⟩|g)|(j|⟨⟩))
  · cases f <;> simp [certWeight] <;> positivity [hp i]
  · rfl
  · exact (by norm_num : (0:ℝ) ≤ 1/512)
  · rfl

lemma cert_mass (π : Site k → ℝ) (hπ : ∑ i,π i=1) : ∑ j,certWeight π j=1 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [certWeight,Fintype.sum_prod_type,Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,add_zero,Finset.sum_const_zero,Finset.sum_add_distrib,←Finset.sum_mul,hπ]
  norm_num

lemma cert_bank (π : Site k → ℝ) (hπ : ∑ i,π i=1) (x : Site k → E) (fast : Bool → Bool → E) (b : Bool) :
    (∑ j : Site k × Bool,((π j.1)*(if j.2 then (95/512:ℝ) else 159/512)) • coreSite x fast (b,j))=
      (127/256:ℝ) • (∑ i,π i • x i) - (1/1024:ℝ) • (fast b true+fast b false) := by
  let v := fast b true+fast b false
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,coreSite]
  have eqn (i : Site k) :
      (π i*(95/512)) • (x i+(1/128:ℝ) • v)+
      (π i*(159/512)) • (x i+(-(1/128:ℝ)) • v)=
        (127/256:ℝ) • (π i • x i) + (π i*(-(1/1024))) • v := by
    rw [smul_smul]
    module
  calc _ = ∑ i,((127/256:ℝ) • (π i • x i)+(π i*(-(1/1024))) • v) := by
          apply Finset.sum_congr rfl; intro i _; exact eqn i
       _ = _ := by rw [Finset.sum_add_distrib,← Finset.smul_sum,← Finset.sum_smul,← Finset.sum_mul,hπ,one_mul,neg_smul,sub_eq_add_neg]

lemma cert_mean (π : Site k → ℝ) (hπ : ∑ i,π i=1) (x : Site k → E) (fast : Bool → Bool → E)
    (slow : Bool → E) (gate : Bool × Bool → E) (seed : E) :
    (∑ j,certWeight π j • rows x fast slow gate seed j)=
      (127/128:ℝ) • (∑ i,π i • x i)+(1/256:ℝ) • (slow true+slow false) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type (f:=fun (j : Bool × Site k × Bool) =>
      certWeight π (Sum.inl (Sum.inl j)) • rows x fast slow gate seed (Sum.inl (Sum.inl j)))]
  simp only [Fintype.sum_bool,certWeight,rows,Sum.elim_inl,Sum.elim_inr,zero_smul,
    Finset.sum_const_zero,add_zero]
  rw [cert_bank π hπ x fast true,cert_bank π hπ x fast false]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,smul_add,smul_smul]
  module

end LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Layer
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts
open scoped RealInnerProductSpace
variable {J : Type*} [Fintype J] {k : ℕ}
abbrev A (J : Type*) := EuclideanSpace ℝ J
abbrev W (J : Type*) := EuclideanSpace ℝ (J ⊕ ((Bool × Bool) ⊕ (Bool ⊕ Unit)))

noncomputable def pack (v : A J) (f : Bool → Bool → ℝ) (s : Bool → ℝ) (d : ℝ) : W J :=
  WithLp.toLp 2 (Sum.elim (fun i => v i) (Sum.elim (fun j => f j.1 j.2) (Sum.elim s (fun _ => d))))

lemma dot (v u : A J) (f f' : Bool → Bool → ℝ) (s s' : Bool → ℝ) (d d' : ℝ) :
    ⟪pack v f s d,pack u f' s' d'⟫=⟪v,u⟫+(∑ b,∑ j,f b j*f' b j)+(∑ b,s b*s' b)+d*d' := by
  change (∑ i,(pack u f' s' d' i)*(pack v f s d i))=(∑ i,u i*v i)+_+_+_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [pack,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,Fintype.sum_bool]
  ring

noncomputable def coreLift : A J →ₗ[ℝ] W J where
  toFun v := pack v 0 0 0
  map_add' v w := by ext j; rcases j with (i|(j|(b|d))) <;> simp [pack]
  map_smul' c v := by ext j; rcases j with (i|(j|(b|d))) <;> simp [pack]

noncomputable def fast (b j : Bool) : W J :=
  pack 0 (fun e l => if e=b ∧ l=j then 1 else 0) 0 0

noncomputable def slow (g : ℝ) (b : Bool) : W J :=
  pack 0 0 (fun j => if j=b then 16*g else 0) 0

noncomputable def separator (u : A J) (r : ℝ) : W J := pack (r • u) 0 (fun _ => 1/16) 0

lemma unit_separator (u : A J) (hu : ‖u‖=1) {r : ℝ} (hr : r^2=127/128) :
    ‖separator u r‖=1 := by
  have H := dot (r • u) (r • u) (0 : Bool → Bool → ℝ) 0 (fun _ => (1/16:ℝ)) (fun _ => 1/16) 0 0
  rw [real_inner_self_eq_norm_sq] at H
  change ‖pack (r • u) 0 (fun _ => 1/16) 0‖=1
  simp only [Fintype.sum_bool,Pi.zero_apply,zero_mul,add_zero,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs,real_inner_self_eq_norm_sq] at H
  nlinarith only [H,hr,norm_nonneg (pack (r • u) 0 (fun _ => 1/16) 0)]

omit [Fintype J] in
lemma barycenter (u : A J) (x : Site k→A J) (π : Site k→ℝ) (hπ : ∑ i,π i=1) (t g r : ℝ)
    (ht : (127/128)*t=g*r) (hm : (∑ i,π i • x i)=t • u)
    (gate : Bool×Bool→W J) (seed : W J) :
    (∑ j,certWeight π j • rows (fun i => coreLift (x i)) fast (slow g) gate seed j)=g • separator u r := by
  rw [cert_mean π hπ]
  simp_rw [←map_smul]
  rw [←map_sum,hm]
  ext j
  rcases j with (i|(⟨b,f⟩|(b|d)))
  · change (127/128:ℝ)*(t*u i)+(1/256:ℝ)*(0+0)=g*(r*u i)
    rw [←mul_assoc,ht]; ring
  · cases b <;> cases f <;> simp [coreLift,pack,slow,separator]
  · cases b <;> simp [coreLift,pack,slow,separator] <;> ring
  · cases d; simp [coreLift,pack,slow,separator]


noncomputable def shifted (u : A J) (b : Bool) (a : ℝ) : W J :=
  pack u (fun j _ => if j=b then a else 0) 0 0

omit [Fintype J] in
lemma shifted_eq (u : A J) (b : Bool) (a : ℝ) :
    coreLift u+a • (fast b true+fast b false)=shifted u b a := by
  ext j
  rcases j with (i|(⟨j,l⟩|(j|d)))
  · simp [coreLift,fast,shifted,pack]
  · cases b <;> cases j <;> cases l <;> simp [coreLift,fast,shifted,pack]
  · simp [coreLift,fast,shifted,pack]
  · simp [coreLift,fast,shifted,pack]

lemma shifted_sq (u : A J) (b : Bool) (a : ℝ) : ‖shifted u b a‖^2=‖u‖^2+2*a^2 := by
  rw [← real_inner_self_eq_norm_sq,shifted,dot,real_inner_self_eq_norm_sq]
  cases b <;> simp <;> ring

lemma shifted_read (u x : A J) (b : Bool) (r a : ℝ) :
    ⟪separator u r,shifted x b a⟫=r*⟪u,x⟫ := by
  simp [separator,shifted,dot,real_inner_smul_left]

noncomputable def gateRow (u v : A J) (t pitch : ℝ) (b : Bool×Bool) : W J :=
  shifted ((pitch*t) • u+(if b.1 then v else -v)) b.1 (if b.2 then 1/8 else -(1/8))

noncomputable def seedRow (u : A J) (f : Bool → Bool → ℝ) : W J :=
  pack ((1/8:ℝ) • u) f (fun _ => 1/8) (1/2)

lemma norm_mover (g : ℝ) (hg : |g|≤1/64) (b l : Bool) :
    ‖(slow (J:=J) g b)+(1/2:ℝ) • fast b l‖≤1 := by
  have eq : slow g b+(1/2:ℝ) • fast b l=pack (0:A J) (fun j z => if j=b ∧ z=l then 1/2 else 0)
      (fun j => if j=b then 16*g else 0) 0 := by
    ext j; rcases j with (i|(⟨j,q⟩|(j|d)))
    · simp [slow,fast,pack]
    · cases b <;> cases l <;> cases j <;> cases q <;> simp [slow,fast,pack]
    · simp [slow,fast,pack]
    · simp [slow,fast,pack]
  rw [eq]
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq,dot]
  have H := pow_le_pow_left₀ (abs_nonneg g) hg 2
  rw [sq_abs] at H
  cases b <;> cases l <;> simp <;> nlinarith only [H]

lemma read_mover (u : A J) (r g : ℝ) (b l : Bool) : ⟪separator u r, slow g b+(1/2:ℝ) • fast b l⟫=g := by
  rw [inner_add_right,real_inner_smul_right,separator,slow,fast,dot,dot]
  cases b <;> cases l <;> simp

lemma norm_gate (u v : A J) (hu : ‖u‖=1) (hv : ‖v‖≤1/4) (ho : ⟪u,v⟫=0) {pitch t : ℝ}
    (hPitch : pitch∈Set.Icc (2:ℝ) 4) (ht : t∈Set.Icc (0:ℝ) (1/64)) (b : Bool×Bool) :
    ‖gateRow u v t pitch b‖≤1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [gateRow,shifted_sq,norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs]
  have H := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have P := mul_le_mul hPitch.2 ht.2 ht.1 (by norm_num)
  have P' := pow_le_pow_left₀ (mul_nonneg (by linarith only [hPitch.1]) ht.1) P 2
  rcases b with ⟨b,f⟩; cases b <;> cases f <;> simp [ho] <;> linarith only [H,P']

lemma read_gate (u v : A J) (hu : ‖u‖=1) (ho : ⟪u,v⟫=0) {r t g : ℝ} (hr : r*t=g) (pitch : ℝ) (b : Bool×Bool) :
    ⟪separator u r,gateRow u v t pitch b⟫=pitch*g := by
  rw [gateRow,shifted_read,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  rcases b with ⟨b,f⟩; cases b <;> simp [ho] <;> linarith only [congrArg (fun q : ℝ => pitch*q) hr]

lemma norm_seed (u : A J) (hu : ‖u‖=1) (f : Bool → Bool → ℝ) (hf : ∀ i j,|f i j|≤1/6) :
    ‖seedRow u f‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq,seedRow,dot,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu]
  simp only [Fintype.sum_bool]
  have H (a b : Bool) := pow_le_pow_left₀ (abs_nonneg _) (hf a b) 2
  have Q (a b : Bool) : (f a b)^2 ≤ (1/6:ℝ)^2 := by simpa only [sq_abs] using H a b
  nlinarith only [Q true false,Q true true,Q false false,Q false true]

lemma read_seed (u : A J) (hu : ‖u‖=1) (f : Bool → Bool → ℝ) (r : ℝ) :
    ⟪separator u r,seedRow u f⟫=r/8+1/64 := by
  rw [separator,seedRow,dot,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  simp; ring

end LongTails.Proofs.SeparableLogisticExtremeMargin.Layer
namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Empirical
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticGroupedData
open LongTails.Proofs.SeparableLogisticInstances LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticStable
open scoped RealInnerProductSpace

variable {J ι : Type*} [Fintype J] [Fintype ι] {p : Params}

lemma witness (x : ι→EuclideanSpace ℝ J) (u : EuclideanSpace ℝ J) (θ : ι→ℝ) (c : ι→ℕ)
    (hn : (∑ i,c i)=(p.n:ℕ)) (hc : ∀ i,0<c i) {g h η : ℝ} (hR : 0<p.R) (hg : 0<g) (hγ : p.R*g=p.γ)
    (hh : h=η*p.R^2) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) (sep : ∀ i,g≤⟪u,x i⟫)
    (rad : ∃ i,‖x i‖=1) (hθ : ∀ i,0≤θ i) (htot : ∑ i,θ i=1)
    (hm : (∑ i,θ i • x i)=g • u) (v : ℕ → EuclideanSpace ℝ J) (hv : v 0=0) (T : ℕ)
    (hrec : ∀ t<T,v (t+1)=v t+∑ i,(h*((c i:ℝ)/p.n)*Real.sigmoid (-⟪v t,x i⟫)) • x i)
    (hfail : ∀ j≤T,p.ε<∑ i,((c i:ℝ)/p.n)*term ⟪v j,x i⟫) :
    ∃ D : Instance p,∀ j≤T,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0) := by
  let e := LongTails.Proofs.SeparableLogisticGroupedData.index c (p:=p) hn
  let S := Submodule.span ℝ (Set.range x)
  have huS : u∈S := by
    have hi (i : ι) : x i∈S := Submodule.subset_span (Set.mem_range_self i)
    have H := S.sum_mem (t:=Finset.univ) (fun i _ => S.smul_mem (θ i) (hi i))
    rw [hm] at H
    simpa only [smul_smul,inv_mul_cancel₀ hg.ne',one_smul] using S.smul_mem g⁻¹ H
  obtain ⟨I,hunit,hnorm,hdot⟩ := LongTails.Proofs.SeparableLogisticRowSpan.compress p x u hu huS c hc hn
  let D := data p c e I x
  let idx := fun i : ι => e ⟨i,⟨0,hc i⟩⟩
  have hsep : margin D=p.γ := by
    rw [←hγ]
    apply margin_of_barycenter D (I u) idx θ (mul_nonneg hR.le hg.le) hunit
    · intro i; rw [signed_at,real_inner_smul_right,hdot]
      exact mul_le_mul_of_nonneg_left (sep _) hR.le
    · exact hθ
    · exact htot
    · have z := congrArg (fun v => p.R • I v) hm
      simp only [idx,D,signed_at,Equiv.symm_apply_apply]
      simpa only [map_sum,map_smul,Finset.smul_sum,smul_smul,mul_comm,mul_left_comm,mul_assoc] using z
  obtain ⟨r,hr⟩ := rad
  have hrad : radius D=p.R := by
    apply radius_of_witness D _ (idx r) _
    · intro i; change ‖p.R • I (x _)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,hnorm]
      simpa using mul_le_mul_of_nonneg_left (hx _) hR.le
    · change p.R ≤ ‖p.R • I (x (e.symm (e ⟨r,⟨0,hc r⟩⟩)).1)‖
      rw [Equiv.symm_apply_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hR,hnorm,hr,mul_one]
  have path (t : ℕ) (ht : t≤T) : (step D η)^[t] 0=p.R⁻¹ • I (v t) := by
    induction t with
    | zero => simp [hv]
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih (by omega),hrec t (by omega)]
      exact update c e I x hdot hR η h hh (v t)
  have miss (j : ℕ) (hj : j≤T) : p.ε<loss D ((step D η)^[j] 0) := by
    rw [path j hj,LongTails.Proofs.SeparableLogisticGroupedData.risk c e I x hdot hR]
    exact hfail j hj
  refine ⟨⟨D,hsep,hrad⟩,fun j hj => ?_⟩
  change p.ε<loss D ((stoppedStep D η)^[j] 0)
  rw [stopped_of_miss D η j (fun t ht => miss t (by omega))]
  exact miss j hj

end LongTails.Proofs.SeparableLogisticExtremeMargin.Empirical

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleInstance
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.Layer
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticStable
open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace
variable {k : ℕ} {J : Type*} [Fintype J] {p : Params}

noncomputable def dataset (u v : A J) (x : Site k → A J) (f : Bool → Bool → ℝ) (g t pitch : ℝ) :=
  rows (fun i => coreLift (x i)) fast (slow g) (gateRow u v t pitch) (seedRow u f)

lemma realize (u v : A J) (x : Site k → A J) (f : Bool → Bool → ℝ) (π : Site k → ℝ) (g t r pitch h η : ℝ)
    (hR : 0<p.R) (hγ : p.R*g=p.γ) (hh : h=η*p.R^2) (hg : 0<g) (hsmall : g ≤ 1/64)
    (ht : t ∈ Set.Icc (0:ℝ) (1/64)) (hpitch : pitch ∈ Set.Icc (2:ℝ) 4)
    (hr : r^2=127/128) (hpos : 0≤r) (hrt : r*t=g) (hu : ‖u‖=1) (hv : ‖v‖≤1/4) (ho : ⟪u,v⟫=0)
    (hf : ∀ i j,|f i j| ≤ 1/6) (hπ : ∀ i,0≤π i) (hπ' : ∑ i,π i=1)
    (hnorm : ∀ i,‖x i‖^2=1-2*(1/128:ℝ)^2) (hnax : ∀ i,⟪u,x i⟫=t) (hm : (∑ i,π i • x i)=t • u)
    (hn : 512≤(p.n:ℕ)) (hk : k+1≤(p.n:ℕ)/256) (T : ℕ) (w : ℕ→W J) (hw : w 0=0)
    (hrun : ∀ s<T,w (s+1)=w s+∑ j,(h*((count k p.n j:ℝ)/p.n)*Real.sigmoid (-⟪w s,dataset u v x f g t pitch j⟫)) • dataset u v x f g t pitch j)
    (hfail : ∀ s≤T,p.ε<∑ j,((count k p.n j:ℝ)/p.n)*term ⟪w s,dataset u v x f g t pitch j⟫) :
    ∃ D : Instance p,∀ s≤T,p.ε<loss D.val ((stoppedStep D.val η)^[s] 0) := by
  let y := dataset u v x f g t pitch
  have stats := statistics k p.n hk hn
  have hnuc (b : Bool) (i : Site k) (j : Bool) :
      y (.inl (.inl (b,i,j)))=shifted (x i) b (if j then (1/128:ℝ) else -(1/128)) := by
    exact shifted_eq (x i) b _
  have ncore (b : Bool) (i : Site k) (j : Bool) : ‖y (.inl (.inl (b,i,j)))‖=1 := by
    have H := shifted_sq (x i) b (if j then (1/128:ℝ) else -(1/128))
    rw [hnuc]; rw [hnorm i] at H
    have hs : (if j then (1/128:ℝ) else -(1/128))^2=(1/128:ℝ)^2 := by cases j <;> norm_num
    rw [hs] at H
    nlinarith only [H,norm_nonneg (shifted (x i) b (if j then (1/128:ℝ) else -(1/128)))]
  refine LongTails.Proofs.SeparableLogisticExtremeMargin.Empirical.witness y (separator u r) (certWeight π) (count k p.n) stats.1 stats.2.1 hR hg hγ hh
    (unit_separator u hu hr) ?_ ?_ ⟨.inl (.inl (true,(0,true),true)),ncore ..⟩ (cert_positive π hπ) (cert_mass π hπ') ?_ w hw T hrun hfail
  · rintro ((⟨b,i,j⟩|j)|(⟨b,j⟩|⟨⟩))
    · exact (ncore b i j).le
    · exact norm_gate u v hu hv ho hpitch ht j
    · exact norm_mover g (by rw [abs_of_pos hg]; exact hsmall) b j
    · exact norm_seed u hu f hf
  · rintro ((⟨b,i,j⟩|j)|(⟨b,j⟩|⟨⟩))
    · rw [hnuc,shifted_read,hnax,hrt]
    · change g≤⟪separator u r,gateRow u v t pitch j⟫
      rw [read_gate u v hu ho hrt]
      nlinarith only [mul_le_mul_of_nonneg_right hpitch.1 hg.le,hg]
    · exact (read_mover u r g b j).ge
    · change g≤⟪separator u r,seedRow u f⟫
      rw [read_seed u hu f]; linarith only [hsmall,hpos]
  · apply barycenter u x π hπ' t g r _ hm
    linarith only [congrArg (fun a : ℝ => a*t) hr,congrArg (fun a : ℝ => a*r) hrt]

end LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleInstance


namespace LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleLoss
open LongTails.Proofs.SeparableLogisticStable
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticTraceMoments
open LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleInstance LongTails.Proofs.SeparableLogisticExtremeMargin.Layer
open scoped RealInnerProductSpace
variable {k : ℕ} {J : Type*} [Fintype J]
noncomputable def risk (k n : ℕ) (score : Groups k → ℝ) := ∑ j,((count k n j:ℝ)/n)*term (score j)
lemma single (n : ℕ) (G : Groups k → ℝ) (j : Groups k) :
    ((count k n j:ℝ)/n)*Real.sigmoid (-G j) ≤ risk k n G := by
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun l : Groups k => ((count k n l:ℝ)/n)*term (G l))
    (fun l _ => mul_nonneg (by positivity) (term_pos _).le) (Finset.mem_univ j)
  exact (mul_le_mul_of_nonneg_left (weight_le_term _) (by positivity)).trans h

lemma burn (n : ℕ) (hn : 0<n) (b l : Bool) (G : Groups k → ℝ)
    (hc : G (.inr (.inl (b,l))) ≤ 16) : Real.sigmoid (-16)/16 ≤ risk k n G := by
  let j : Groups k := .inr (.inl (b,l))
  have m := single n G j
  have hh : (1:ℝ)/16 ≤ (count k n j:ℝ)/n := by
    change (1:ℝ)/16 ≤ (mover n:ℝ)/n
    rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)]
    have ha : (n:ℝ) ≤ 16*(mover n:ℝ) := by exact_mod_cast (by unfold mover; omega : n≤16*mover n)
    linarith only [ha]
  have hc' := Real.sigmoid_strictMono.monotone (neg_le_neg hc)
  simpa only [div_eq_inv_mul,mul_one] using (mul_le_mul hh hc' (Real.sigmoid_nonneg _) (by positivity)).trans m

lemma clone_pair (u v W : A J) (x : Site k → A J) (f y : Bool→Bool→ℝ) (z : Bool→ℝ) (d g t l : ℝ)
    (b : Bool) (i : Site k) : ∃ j : Bool,
    ⟪pack W y z d,dataset u v x f g t l (.inl (.inl (b,i,j)))⟫ ≤ ⟪W,x i⟫ := by
  let read := fun (j : Bool) => ⟪pack W y z d,dataset u v x f g t l (.inl (.inl (b,i,j)))⟫
  have ht (j : Bool) : read j=⟪W,x i⟫+(if j then (1/128:ℝ) else -(1/128))*(y b true+y b false) := by
    change ⟪pack W y z d,coreLift (x i)+(if j then (1/128:ℝ) else -(1/128)) • (fast b true+fast b false)⟫=_
    rw [shifted_eq,shifted,dot]
    cases b <;> simp <;> ring
  by_cases h : 0≤y b true+y b false
  · refine ⟨false,?_⟩
    change read false≤_
    rw [ht]; simp; linarith only [h]
  · refine ⟨true,?_⟩
    change read true≤_
    rw [ht]; simp; linarith only [h]

lemma main (F : Model k) (x : ℕ→Node F) (T n : ℕ) (hm : Move F (x T) (x (T+1)))
    (h : ℝ) (hh : 0<h) (G : Groups k→ℝ)
    (live : ∃ j : Groups k,G j ≤ score F (x (T+1)) (active x T)+1/8 ∧
      F.m (active x T) ≤ 4*h*((count k n j:ℝ)/n)) : F.b*F.M/(64*h) ≤ risk k n G := by
  obtain ⟨j,ht,hw⟩ := live
  let i := active x T
  let a := -(score F (x (T+1)) i+1/8)
  let b := -score F (x (T+1)) i
  have cr : |a-b|≤1/8 := by simp [a,b]
  have ratio := (LongTails.Proofs.SeparableLogisticSecants.relative (Real.sigmoid_pos a) (Real.sigmoid_pos b)
    ((LongTails.Proofs.SeparableLogisticSecants.log_change a b).2.trans cr)).1
  have old := LongTails.Proofs.SeparableLogisticLevelOccupancy.raw_pos F x T hm
  change F.b*F.w i.1/8 ≤ F.m i*Real.sigmoid b at old
  have hd := (mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ Real.exp (-(1/8:ℝ)) by
    linarith only [Real.add_one_le_exp (-(1/8:ℝ))]) (Real.sigmoid_nonneg b)).trans ratio
  have h₂ := Real.sigmoid_strictMono.monotone (neg_le_neg ht)
  have hlow : F.M≤F.w i.1 := F.env.base i.1
  have hmnew : F.m i*(1/2*Real.sigmoid b)≤F.m i*Real.sigmoid (-G j) := mul_le_mul_of_nonneg_left (hd.trans h₂) (F.positive i).le
  have cap : F.b*F.M/16 ≤ F.m i*Real.sigmoid (-G j) := by
    nlinarith only [old,hmnew,mul_le_mul_of_nonneg_left hlow F.hb.le]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [cap,mul_le_mul_of_nonneg_right hw (Real.sigmoid_nonneg (-G j)),mul_le_mul_of_nonneg_left (single n G j) hh.le]

end LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleLoss

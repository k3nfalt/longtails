import LongTails.Proofs.SeparableLogisticIsotonic.CalendarOrbit
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarScale

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarFrame
noncomputable section
open CalendarTrace CalendarLaunch LogisticRenewal.Motif SeparableLogisticPhysicalInverse
open scoped RealInnerProductSpace
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A:Trace I E) (w:E) (m:I→ℝ) (B Q b c:ℝ)

def vec : I⊕Bool→ CalendarLaunch.Space E := Sum.elim (fun i=>combine (A.row i) 0)
  (fun i=>if i then short A.axis b c else CalendarLaunch.radius)
def mass : I⊕Bool→ℝ := Sum.elim m (fun _=>B)
def site (t:ℕ):=raised (w+A.pos t) Q

omit [Fintype I] [DecidableEq I] in
lemma read (k:ℕ) (i:I) :
    ⟪site A w Q k,vec A b c (.inl i)⟫=⟪w,A.row i⟫+⟪A.pos k,A.row i⟫:=by
  simp only [site,vec,raised,Sum.elim_inl,dot,inner_zero_right,add_zero,inner_add_left]

omit [Fintype I] [DecidableEq I] in
lemma endows (size:∀i,‖A.row i‖≤1) (eq:‖A.axis‖^2+b^2=c) (cp:1≤c) (bp:4≤b):
    (∀i,‖vec A b c i‖≤1) ∧
      (∀i,1≤⟪normal A.axis b,vec A b c i⟫ ∧ ⟪normal A.axis b,vec A b c i⟫≤b) ∧
      ∀ i:I,‖vec A b c (.inl i)‖=‖A.row i‖:=by
  have norms (i:I):‖vec A b c (.inl i)‖=‖A.row i‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖combine (A.row i) (0:ℝ)‖^2=_
    rw [←real_inner_self_eq_norm_sq,dot,inner_zero_left,add_zero,real_inner_self_eq_norm_sq]
  have aux:=cert A.axis eq cp
  refine ⟨?_,?_,norms⟩
  · intro i;cases i with
    | inl i=>rw [norms];exact size i
    | inr i=>cases i with
      | true=>exact aux.2.1
      | false=>exact radius_norm.le
  · intro i;cases i with
    | inl i=>
      have v:⟪normal A.axis b,vec A b c (.inl i)⟫=1:=by rw [normal,vec,Sum.elim_inl,dot,inner_zero_right,A.sep,add_zero]
      rw [v];exact ⟨le_rfl,by linarith only [bp]⟩
    | inr i=>cases i with
      | true=>change 1≤⟪_,short _ _ _⟫ ∧ ⟪normal A.axis b,short A.axis b c⟫≤b;rw [aux.2.2];exact ⟨le_rfl,by linarith only [bp]⟩
      | false=>
        have eq':⟪normal A.axis b,vec A b c (.inr false)⟫=b:=by
          change ⟪combine _ _,combine _ _⟫=_
          rw [dot,inner_zero_right,Real.inner_apply];ring
        rw [eq'];exact ⟨by linarith only [bp],le_rfl⟩

omit [DecidableEq I] in
lemma massSum:(∑i,mass m B i)=(∑i,m i)+2*B:=by simp [mass,Fintype.sum_sum_type]

omit [Fintype I] [DecidableEq I] in
lemma score (s:I→ℝ) (bias:Reads A w (fun i=>s i-A.threshold i)) {k:ℕ} (hk:k<A.length):
    ⟪site A w Q k,vec A b c (.inl (A.event k))⟫=s (A.event k):=by
  rw [read,bias _,A.active k hk];ring

omit [Fintype I] [DecidableEq I] in
lemma cold (s:I→ℝ) (bias:Reads A w (fun i=>s i-A.threshold i)) (sn:∀i,0≤s i) (ort:⟪w,A.axis⟫=0)
    {G:ℝ} (gap:G≤A.gap) (cap:G≤Q/4) (cp:0<c) (pad:G*c≤Q/4*b) {k:ℕ} (hk:k<A.length):
    ∀i,i≠.inl (A.event k) → G≤⟪site A w Q k,vec A b c i⟫:=by
  intro i other
  cases i with
  | inl i=>
    have ne:i≠A.event k:=fun h=>other (congrArg Sum.inl h)
    rw [read,bias i];linarith only [sn i,gap,A.inactive k hk i ne]
  | inr i=>cases i with
    | false=>
      change _≤⟪combine _ _,combine (0:E) (1:ℝ)⟫
      rw [dot,inner_zero_right,Real.inner_apply,zero_add];linarith only [cap]
    | true=>
      change _≤⟪combine _ _,c⁻¹ • combine A.axis b⟫
      rw [real_inner_smul_right,←div_eq_inv_mul,le_div_iff₀ cp,dot,inner_add_left,ort,zero_add,Real.inner_apply]
      have p:0≤⟪A.pos k,A.axis⟫:=(extent A hk.le).1
      nlinarith only [p,pad]

omit [Fintype I] [DecidableEq I] in
lemma move {k:ℕ} (hk:k<A.length) :
    site A w Q (k+1)=site A w Q k+A.dose (A.event k) • vec A b c (.inl (A.event k)):=by
  apply WithLp.ofLp_injective 2
  simp [site,raised,vec,combine,A.move k hk,add_assoc]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarFrame

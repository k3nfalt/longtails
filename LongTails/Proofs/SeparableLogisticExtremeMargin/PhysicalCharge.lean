import LongTails.Proofs.SeparableLogisticExtremeMargin.CorePost
import LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleLoss
import LongTails.Proofs.SeparableLogisticExtremeMargin.GroupedWeights
import LongTails.Proofs.SeparableLogisticExtremeMargin.MatchedClock
import LongTails.Proofs.SeparableLogisticExtremeMargin.MatchedSeed

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticExtremeMargin.Layer LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleInstance LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k}
abbrev Key (k : ℕ) := Site k ⊕ (Site k × Site k) ⊕ Unit
abbrev Coords (E : Type*) := (ℝ×E) × (Bool×Bool→ℝ) × (Bool→ℝ) × ℝ

noncomputable def lift (F : Model k) (g g₀ ρ : ℝ) : Coords (centerSpace F) →ₗ[ℝ] W (Key k) where
  toFun c := pack ((c.1.1/g₀) • axis F+ρ⁻¹ • c.1.2.val) (fun j b => 2*c.2.1 (j,b))
    (fun j => c.2.2.1 j/(16*g)) (2*c.2.2.2)
  map_add' c d := by
    ext i
    rcases i with i|(⟨j,b⟩|j|e) <;> simp [pack,add_div,add_smul,smul_add,mul_add]
    ring
  map_smul' r c := by
    ext i
    rcases i with i|(⟨j,b⟩|j|e) <;> simp [pack,smul_smul] <;> ring

noncomputable def row (g g₀ ρ l : ℝ) (v : centerSpace F) (θ : Bool×Bool→ℝ) (y : Site k→centerSpace F) :
    Groups k→Coords (centerSpace F) :=
  Sum.elim (Sum.elim (fun (j,i,b) => ((g₀^2,ρ^2 • y i),(fun (a,_) => if a=j then LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip b/256 else 0),0,0))
    (fun (j,b) => ((l*g₀^2,(ρ*LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip j) • v),(fun (a,_) => if a=j then LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip b/16 else 0),0,0)))
    (Sum.elim (fun (j,b) => ((0,0),fun e => if e=(j,b) then 1/4 else 0,fun a => if a=j then (16*g)^2 else 0,0))
      (fun _ => ((g₀/8,0),fun e => θ e/2,fun _ => 2*g,1/4)))

noncomputable def xs (F : Model k) (g₀ ρ : ℝ) (y : Site k→centerSpace F) (i : Site k) :=
  g₀ • axis F+ρ • (y i).val

lemma image (F : Model k) {g g₀ ρ : ℝ} (hg : g≠0) (h₀ : g₀≠0) (hr : ρ≠0)
    (l : ℝ) (v : centerSpace F) (θ : Bool×Bool→ℝ) (y : Site k→centerSpace F) (s : Groups k) :
    lift F g g₀ ρ (row g g₀ ρ l v θ y s)=
    dataset (axis F) v.val (xs F g₀ ρ y) (fun j b => θ (j,b)) g g₀ l s := by
  rcases s with ((⟨j,i,b⟩|⟨j,b⟩)|(⟨j,b⟩|⟨⟩))
  · change _=coreLift _+(if b then (1/128:ℝ) else -(1/128)) • (LongTails.Proofs.SeparableLogisticExtremeMargin.Layer.fast j true+LongTails.Proofs.SeparableLogisticExtremeMargin.Layer.fast j false)
    rw [shifted_eq];ext e
    rcases e with e|(⟨a,d⟩|a|u)
    · simp [lift,row,shifted,xs,pack,h₀,pow_two];field_simp
    · cases b <;> simp [lift,row,shifted,pack,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip] <;> split <;> norm_num
    · simp [lift,row,shifted,pack]
    · simp [lift,row,shifted,pack]
  · change _=gateRow _ _ _ _ _
    ext e
    rcases e with e|(⟨a,d⟩|a|u)
    · cases j <;> simp [lift,row,gateRow,shifted,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip,pack,pow_two,hr] <;> field_simp <;> ring <;> simp
    · cases b <;> simp [lift,row,gateRow,shifted,pack,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip] <;> split <;> norm_num
    · simp [lift,row,gateRow,shifted,pack]
    · simp [lift,row,gateRow,shifted,pack]
  · ext e
    rcases e with e|(⟨a,d⟩|a|u)
    · simp [lift,row,dataset,rows,LongTails.Proofs.SeparableLogisticExtremeMargin.Layer.fast,slow,pack]
    · cases j <;> cases b <;> cases a <;> cases d <;> norm_num [lift,row,dataset,rows,LongTails.Proofs.SeparableLogisticExtremeMargin.Layer.fast,slow,pack]
    · cases j <;> cases a <;> simp [lift,row,dataset,rows,LongTails.Proofs.SeparableLogisticExtremeMargin.Layer.fast,slow,pack,pow_two,hg]
    · simp [lift,row,dataset,rows,LongTails.Proofs.SeparableLogisticExtremeMargin.Layer.fast,slow,pack]
  · ext e
    rcases e with e|(⟨a,d⟩|a|u)
    · simp [lift,row,dataset,rows,seedRow,pack];field_simp;ring; simp
    · simp [lift,row,dataset,rows,seedRow,pack];ring
    · simp [lift,row,dataset,rows,seedRow,pack];field_simp;ring
    · norm_num [lift,row,dataset,rows,seedRow,pack]
end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticExtremeMargin.Layer LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleInstance LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k}

noncomputable def score (g g₀ ρ l : ℝ) (v : centerSpace F) (θ : Bool×Bool→ℝ) (y : Site k→centerSpace F)
    (c : Coords (centerSpace F)) : Groups k→ℝ :=
  let S := fun (j : Bool) => c.2.1 (j,true)+c.2.1 (j,false)
  Sum.elim (Sum.elim (fun (j,i,b) => c.1.1+⟪c.1.2,y i⟫+LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip b*S j/64)
    (fun (j,b) => l*c.1.1+LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip j*⟪v,c.1.2⟫/ρ+LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip b*S j/4))
    (Sum.elim (fun (j,b) => c.2.2.1 j+c.2.1 (j,b))
      (fun _ => c.2.2.2+c.1.1/(8*g₀)+(∑ j,c.2.2.1 j)/(128*g)+2*∑ i,θ i*c.2.1 i))

lemma axial_inner {u v : centerSpace F} (hn : (∑ i : Site k,F.π i.1)=1) (a b c d : ℝ) :
    ⟪a • axis F+b • u.val,c • axis F+d • v.val⟫=a*c+b*d*⟪u,v⟫ := by
  have ua := u.property.2
  have av := v.property.2
  rw [real_inner_comm] at av
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,ua,av,real_inner_self_eq_norm_sq,
    (projected F hn).1]
  change _=a*c+b*d*⟪u.val,v.val⟫;ring

lemma physical_read {g g₀ ρ l : ℝ} (hg : g≠0) (h₀ : g₀≠0) (hr : ρ≠0)
    (hn : (∑ i : Site k,F.π i.1)=1) (v : centerSpace F) (θ : Bool×Bool→ℝ) (y : Site k→centerSpace F)
    (c : Coords (centerSpace F)) (s : Groups k) :
    ⟪lift F g g₀ ρ c,dataset (axis F) v.val (xs F g₀ ρ y) (fun j b => θ (j,b)) g g₀ l s⟫ =
    score g g₀ ρ l v θ y c s := by
  let z := c.1.2
  let Z := (c.1.1/g₀) • axis F+ρ⁻¹ • z.val
  let X := fun j b => 2*c.2.1 (j,b)
  let U := fun j => c.2.2.1 j/(16*g)
  have act (i : Site k) : ⟪Z,xs F g₀ ρ y i⟫=c.1.1+⟪c.1.2,y i⟫ := by
    rw [show ⟪Z,xs F g₀ ρ y i⟫=_ from axial_inner hn _ _ _ _]
    field_simp;rfl
  have ax : ⟪Z,axis F⟫=c.1.1/g₀ := by
    dsimp only [Z];rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,z.property.2,real_inner_self_eq_norm_sq,(projected F hn).1];ring
  have vv : ⟪Z,v.val⟫=⟪v,c.1.2⟫/ρ := by
    have e := v.property.2;rw [real_inner_comm] at e
    dsimp only [Z];rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,e]
    change _=⟪v.val,z.val⟫/ρ
    rw [real_inner_comm v.val z.val];ring
  rcases s with ((⟨j,i,b⟩|⟨j,b⟩)|(⟨j,b⟩|⟨⟩))
  · change ⟪pack Z X U _,coreLift _+(if b then (1/128:ℝ) else -(1/128)) • (LongTails.Proofs.SeparableLogisticExtremeMargin.Layer.fast j true+LongTails.Proofs.SeparableLogisticExtremeMargin.Layer.fast j false)⟫=_
    rw [shifted_eq,shifted,dot,act]
    cases j <;> cases b <;> simp [score,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip,X] <;> ring
  · change ⟪pack Z X U _,gateRow _ _ _ _ _⟫=_
    unfold gateRow shifted;rw [dot,inner_add_right,real_inner_smul_right,ax]
    cases j <;> cases b <;> simp [score,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip,X,vv,inner_neg_right] <;> field_simp <;> ring
  · change ⟪pack Z X U _,slow _ _+(1/2:ℝ) • LongTails.Proofs.SeparableLogisticExtremeMargin.Layer.fast _ _⟫=_
    rw [inner_add_right,real_inner_smul_right,slow,LongTails.Proofs.SeparableLogisticExtremeMargin.Layer.fast,dot,dot]
    cases j <;> cases b <;> simp [score,X,U,hg]
  · change ⟪pack Z X U (2*c.2.2.2),seedRow (axis F) (fun j b => θ (j,b))⟫=_
    rw [seedRow,dot,real_inner_smul_right,ax]
    simp only [score,Sum.elim_inr,Fintype.sum_prod_type,Fintype.sum_bool,X,U]
    field_simp;ring
end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k} {p : Shell (centerSpace F)} {B : BulkFrame (Site k) p}
variable {D : MainData F B} {a : Anchor p} {w : Full p}

noncomputable def bcoord (B : BulkFrame (Site k) p) (a : Anchor p) (w : Full p) (t : ℕ) : Coords (centerSpace F) :=
  ((Cmean B w t,Ccenter a w t),w.sl t,Cslow B w t,Cseed w t)
noncomputable def logits (B : BulkFrame (Site k) p) (w : Full p) (c : Coords (centerSpace F)) :=
  score p.g p.g₀ B.ρ w.gate.1.out w.gate.2.out w.shape B.y c
noncomputable def prob (B : BulkFrame (Site k) p) (w : Full p) (c : Coords (centerSpace F)) :=
  fun i => Real.sigmoid (-(logits B w c i))

lemma bcore (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) (j b : Bool) (i : Site k) :
    prob B w (bcoord B a w t) (.inl (.inl (j,i,b))) =
    Real.sigmoid (biasTemp (trueMean w.signals t) (w.S t j) 64 b-⟪w.z t,B.y i⟫) := by
  change Real.sigmoid (-(Cmean B w t+⟪Ccenter a w t,B.y i⟫+LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip b*w.S t j/64))=_
  rw [(z.burn_read t ht).1,Ccenter,ite_eq_left ht];unfold biasTemp;congr 1;ring

lemma bgate (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) (j b : Bool) :
    prob B w (bcoord B a w t) (.inl (.inr (j,b)))=(B.read w t).2 j b := by
  change Real.sigmoid (-(w.gate.1.out*Cmean B w t+LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip j*⟪w.gate.2.out,Ccenter a w t⟫/B.ρ+
    LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip b*w.S t j/4))=Real.sigmoid (biasTemp (w.G B.ρ t j) (w.S t j) 4 b)
  rw [(z.burn_read t ht).1,Ccenter,ite_eq_left ht];unfold Full.G gateBase biasTemp;congr 1;ring

lemma bmover (t : ℕ) (j b : Bool) :
    prob B w (bcoord B a w t) (.inr (.inl (j,b)))=Real.sigmoid (-(Cslow B w t j+w.sl t (j,b))) := rfl

lemma bseed (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) :
    prob B w (bcoord B a w t) (.inr (.inr ()))=massNow w.signals t := (z.seed_read t ht).symm

end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticExtremeMargin.Layer LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.GroupedWeights LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k}
noncomputable def C (q : Groups k→ℝ) (j b : Bool) (i : Site k) := q (.inl (.inl (j,i,b)))
noncomputable def G (q : Groups k→ℝ) (j b : Bool) := q (.inl (.inr (j,b)))
noncomputable def M (q : Groups k→ℝ) (j b : Bool) := q (.inr (.inl (j,b)))
noncomputable def ξ (q : Groups k→ℝ) := q (.inr (.inr ()))
noncomputable def R (q : Groups k→ℝ) (f : Site k→ℝ) : Read :=
  (fun j b => ∑ i,f i*C q j b i,G q)
noncomputable def impulse (g g₀ ρ l : ℝ) (v : centerSpace F) (θ : Bool×Bool→ℝ) (y : Site k→centerSpace F)
    (q : Groups k→ℝ) (f : Site k→ℝ) (h μ ν P ζ : ℝ) :=
  ∑ i,(h*freq f μ ν P ζ i*q i) • row g g₀ ρ l v θ y i

lemma collect {I : Type*} [Fintype I] (f : I→ℝ) (q : I→ℝ) (x y : ℝ) :
    (∑ i,(x*f i*q i)*y)=(x*y)*(∑ i,f i*q i) := by
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro;intros;ring

variable (g g₀ ρ l : ℝ) (v : centerSpace F) (θ : Bool×Bool→ℝ) (y : Site k→centerSpace F)
  (q : Groups k→ℝ) (f : Site k→ℝ) (h μ ν P ζ : ℝ)

lemma mass_axis : (impulse g g₀ ρ l v θ y q f h μ ν P ζ).1.1 =
    h*g₀^2*(N μ (R q f).1+l*N ν (R q f).2)+(g₀/8)*(h*ζ*ξ q) := by
  rw [impulse,weighted]
  simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,smul_eq_mul,row,Sum.elim_inl,Sum.elim_inr,Fintype.sum_bool,
    N,R,Finset.sum_add_distrib]
  simp_rw [←mul_assoc h (μ/2),collect]
  unfold C G ξ;ring

lemma mass_fast (j b : Bool) : (impulse g g₀ ρ l v θ y q f h μ ν P ζ).2.1 (j,b) =
    h*(P*M q j b+LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.F μ ν (R q f) j)+(θ (j,b)/2)*(h*ζ*ξ q) := by
  rw [impulse,weighted]
  cases j <;> cases b <;> simp only [Prod.snd_add,Prod.fst_add,Prod.snd_sum,Prod.fst_sum,Prod.smul_fst,Prod.smul_snd,
    Pi.smul_apply,Pi.add_apply,Finset.sum_apply,smul_eq_mul,row,Sum.elim_inl,Sum.elim_inr,Fintype.sum_bool,
    R,Finset.sum_add_distrib,LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.F,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip] <;>
    simp_rw [←mul_assoc h (μ/2),collect] <;> unfold C G ξ M <;> simp <;> ring_nf <;> rw [collect] <;> ring

lemma mass_slow (j : Bool) : (impulse g g₀ ρ l v θ y q f h μ ν P ζ).2.2.1 j =
    (16*g)^2*h*(4*P)*(M q j true+M q j false)+2*g*(h*ζ*ξ q) := by
  rw [impulse,weighted]
  cases j <;> simp [Prod.snd_sum,row,M,ξ] <;> ring

lemma mass_seed : (impulse g g₀ ρ l v θ y q f h μ ν P ζ).2.2.2 = h*ζ*ξ q/4 := by
  rw [impulse,weighted]
  simp [Prod.snd_sum,row,ξ];ring

lemma collect_vec {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
    (f r : I→ℝ) (y : I→V) (a b : ℝ) :
    (∑ i,(a*f i*r i) • (b • y i))=(a*b) • (∑ i,(f i*r i) • y i) := by
  rw [Finset.smul_sum];simp_rw [smul_smul]
  apply Finset.sum_congr rfl;intro i _;congr 1;ring

lemma mass_center : (impulse g g₀ ρ l v θ y q f h μ ν P ζ).1.2 =
    (∑ j : Bool,∑ b : Bool,(h*ρ^2*(μ/2)) • (∑ i,(f i*C q j b i) • y i))+
    (h*ρ*(ν/2)*flux (R q f)) • v := by
  rw [impulse,weighted]
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,row,Sum.elim_inl,
    Sum.elim_inr,Fintype.sum_bool,Finset.sum_add_distrib,smul_zero,add_zero]
  simp_rw [←mul_assoc h (μ/2),collect_vec]
  simp only [flux,R,G,C,Fintype.sum_bool,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip,ite_true,Bool.false_eq_true,ite_false,
    mul_one,smul_smul]
  module
end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k} {p : Shell (centerSpace F)} {B : BulkFrame (Site k) p}
variable {D : MainData F B} {a : Anchor p} {w : Full p}

noncomputable def cold (D : MainData F B) (w : Full p) := shape B.aux (D.input w).θ
noncomputable def mst (D : MainData F B) (w : Full p) := trajectory (cold D w) (rawRead D.mean w.core.1.out) (D.input w).z
noncomputable def pcoord (D : MainData F B) (w : Full p) (t : ℕ) : Coords (centerSpace F) :=
  let u := sample w.core.1.out t
  let s := mst D w t
  ((D.mean t+u.1.1,D.center t+u.1.2),fun (j,b) => 32*u.2 j+LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip b*s.2.1 j/2,s.1,s.2.2)

lemma p_gate (t : ℕ) (j b : Bool) :
    G (prob B w (pcoord D w t)) j b=Real.sigmoid (-(gateRead (D.G w) w.gate.1.out B.ρ w.gate.2.out w.core.1.out t j b)) := by
  unfold G prob logits score pcoord gateRead MainData.G
  simp only [Sum.elim_inl,Sum.elim_inr,inner_add_right]
  congr 2
  cases j <;> cases b <;> simp [sign,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip] <;> ring

lemma p_mover (t : ℕ) (j b : Bool) :
    M (prob B w (pcoord D w t)) j b=Real.sigmoid (moverLogit (rawRead D.mean w.core.1.out t) (mst D w t) j (!b)) := by
  unfold M prob logits score pcoord moverLogit moverBias rawRead
  simp only [Sum.elim_inl,Sum.elim_inr]
  apply congrArg Real.sigmoid
  cases b <;> simp [LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip] <;> ring

lemma p_seed (t : ℕ) :
    ξ (prob B w (pcoord D w t))=Real.sigmoid (-(scoreSeed (cold D w) (rawRead D.mean w.core.1.out t) (mst D w t))) := by
  unfold ξ prob logits score pcoord scoreSeed seedPair rawRead
  simp only [Sum.elim_inr,Fintype.sum_prod_type,Fintype.sum_bool]
  congr 2
  change _=(D.mean t+(sample w.core.1.out t).1.1)/(8*p.g₀)+
    ((mst D w t).1 true/(128*p.g)+64*(w.shape (true,true)+w.shape (true,false))*(sample w.core.1.out t).2 true+
      (w.shape (true,true)-w.shape (true,false))*(mst D w t).2.1 true)+
    ((mst D w t).1 false/(128*p.g)+64*(w.shape (false,true)+w.shape (false,false))*(sample w.core.1.out t).2 false+
      (w.shape (false,true)-w.shape (false,false))*(mst D w t).2.1 false)+(mst D w t).2.2
  simp [LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip];ring

lemma main_handoff (z : Matched D a w) (hm : D.mean 0=p.win.target) (hc : D.center 0=a.center) :
    bcoord B a w (p.win.time+1)=pcoord D w 0 := by
  apply Prod.ext
  · apply Prod.ext
    · change Cmean B w (p.win.time+1)=D.mean 0+_;rw [hm,z.mean_exit]
    · change Ccenter a w (p.win.time+1)=D.center 0+_;rw [Ccenter,ite_eq_right (by omega),hc];rfl
  · apply Prod.ext
    · funext ⟨j,b⟩;rw [show (bcoord B a w (p.win.time+1)).2.1 (j,b)=w.sl (p.win.time+1) (j,b) by rfl,z.slot_exit]
      change _=32*_+LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip b*0/2;ring
    · apply Prod.ext
      · funext j;exact (z.slow_exit j).1
      · change Cseed w (p.win.time+1)=w.entry.2.2.out/p.g
        rw [eq_div_iff p.gp.ne',mul_comm];exact (z.slow_exit true).2

lemma sample_rev {T : ℕ} (u : Fin (T+1)→Channel (centerSpace F)) (t : Fin T) :
    sample u t.rev.val=u t.succ := by
  simp only [sample,dite_eq_left t.rev.isLt,Fin.eta,Fin.rev_rev]

lemma sample_after {T : ℕ} (u : Fin (T+1)→Channel (centerSpace F)) (hu : u 0=0) (t : Fin T) :
    sample u (t.rev.val+1)=u t.castSucc := by
  by_cases H : t.rev.val+1<T
  · rw [sample,dite_eq_left H];congr 1
    apply Fin.ext
    have ht := t.isLt; simp [Fin.rev] at H ⊢;omega
  · rw [sample,dite_eq_right H,show t.castSucc=0 by
      apply Fin.ext;have ht := t.isLt; simp [Fin.rev] at H ⊢;omega,hu]
end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k} {p : Shell (centerSpace F)} {B : BulkFrame (Site k) p}
variable {D : MainData F B} {a : Anchor p} {w : Full p}

noncomputable def push (B : BulkFrame (Site k) p) (w : Full p) (q : Groups k→ℝ) :=
  impulse p.g p.g₀ B.ρ w.gate.1.out w.gate.2.out w.shape B.y q B.f p.h p.win.μ p.win.νG B.mover p.ν

lemma burn_sum (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) :
    R (prob B w (bcoord B a w t)) B.f=B.read w t := by
  apply Prod.ext
  · funext j b
    change (∑ i,B.f i*prob B w (bcoord B a w t) (.inl (.inl (j,i,b))))=_
    simp_rw [bcore z t ht];rfl
  · funext j b;exact bgate z t ht j b

lemma burn_succ (z : Matched D a w) (t : ℕ) (ht : t≤p.win.time) :
    bcoord B a w (t+1)=bcoord B a w t+push B w (prob B w (bcoord B a w t)) := by
  let q := prob B w (bcoord B a w t)
  have Rq : R q B.f=B.read w t := burn_sum z t ht
  have sq : ξ q=massNow w.signals t := bseed z t ht
  have mq (j b) : M q j b=Real.sigmoid (-(Cslow B w t j+w.sl t (j,b))) := bmover t j b
  have cq (j b i) : C q j b i=Real.sigmoid (biasTemp (trueMean w.signals t) (w.S t j) 64 b-⟪w.z t,B.y i⟫) :=
    bcore z t ht j b i
  apply Prod.ext
  · apply Prod.ext
    · change Cmean B w (t+1)=Cmean B w t+(push B w q).1.1
      rw [push,mass_axis,Rq,sq,Cmean_succ];ring
    · change Ccenter a w (t+1)=Ccenter a w t+(push B w q).1.2
      rw [push,mass_center,Rq,z.center_succ t ht,Ccenter,ite_eq_left ht]
      unfold LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.regular mixedCloud
      simp only [Fintype.sum_prod_type,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.field,cloudBias,cq,add_assoc]

      rfl
  · apply Prod.ext
    · funext ⟨j,b⟩
      change w.sl (t+1) (j,b)=w.sl t (j,b)+(push B w q).2.1 (j,b)
      rw [push,mass_fast,Rq,sq,mq,z.slot_succ t ht j b];ring
    · apply Prod.ext
      · funext j
        change Cslow B w (t+1) j=Cslow B w t j+(push B w q).2.2.1 j
        rw [push,mass_slow,sq,mq,mq,z.slow_succ t ht j];ring
      · change Cseed w (t+1)=Cseed w t+(push B w q).2.2.2
        rw [push,mass_seed,sq,seed_succ]

lemma burn_first (z : Matched D a w) :
    bcoord B a w 0=push B w (fun _ => 1/2) := by
  let q : Groups k→ℝ := fun _ => 1/2
  have r : R q B.f = (fun _ _ => 1/2,fun _ _ => 1/2) := by
    apply Prod.ext
    · funext j b;change (∑ i,B.f i*(1/2))=1/2;rw [←Finset.sum_mul,B.fn,one_mul]
    · rfl
  have s := z.initial
  apply Prod.ext
  · apply Prod.ext
    · change Cmean B w 0=(push B w q).1.1
      rw [push,mass_axis,r,s.1]
      simp [q,N,ξ];ring
    · change Ccenter a w 0=(push B w q).1.2
      rw [push,mass_center,r,z.center_initial]
      have zer (j b) : (∑ i,(B.f i*C q j b i) • B.y i)=0 := by
        change (∑ i,(B.f i*(1/2)) • B.y i)=_
        simp_rw [mul_comm _ (1/2:ℝ),mul_smul];rw [←Finset.smul_sum,B.meanZero,smul_zero]
      simp [zer,flux]
  · apply Prod.ext
    · funext ⟨j,b⟩
      change w.sl 0 (j,b)=(push B w q).2.1 (j,b)
      rw [push,mass_fast,r,s.2.2.2];simp [q,M,ξ,LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.F];ring
    · apply Prod.ext
      · funext j;change Cslow B w 0 j=(push B w q).2.2.1 j
        rw [push,mass_slow,s.2.1];simp [q,M,ξ];ring
      · change Cseed w 0=(push B w q).2.2.2
        rw [push,mass_seed,s.2.2.1];simp [q,ξ];ring
end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticPriority
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

noncomputable def auxCharge (a : AuxData) (q : Groups k→ℝ) : WeakSite→ℝ :=
  Sum.elim (fun (j,b) => M q j (!b)) (Sum.elim (fun (j,b) => G q j b) (fun _ => ξ q/a.g))

noncomputable def weak (a : AuxData) (ρ l ν : ℝ) (v : E) (q : Groups k→ℝ) :=
  aggregate (physicalPulse a ρ l (ν/2) v) (auxCharge a q)

lemma weak_axis (a : AuxData) (ρ l ν : ℝ) (v : E) (q : Groups k→ℝ) :
    (weak a ρ l ν v q).1.1 =
      -(a.h*ρ^2*l*(ν/2)*(∑ j : Bool,∑ b : Bool,G q j b)+a.h*ρ^2*a.ν*ξ q/(8*a.g₀)) := by
  simp only [weak,aggregate,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_unique,
    auxCharge,physicalPulse,Sum.elim_inl,Sum.elim_inr,Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,add_zero]
  field_simp [a.gpos.ne'];ring

lemma weak_center (a : AuxData) (ρ l ν : ℝ) (v : E) (q : Groups k→ℝ) :
    (weak a ρ l ν v q).1.2 =
      (-(a.h*ρ*(ν/2)*((∑ b : Bool,G q true b)-(∑ b : Bool,G q false b)))) • v := by
  simp only [weak,aggregate,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_unique,
    auxCharge,physicalPulse,Sum.elim_inl,Sum.elim_inr,Prod.fst_add,Prod.snd_add,Prod.smul_snd,Prod.smul_fst,
    smul_zero,zero_add,add_zero,smul_smul,sign,ite_true,Bool.false_eq_true,ite_false];module

lemma weak_side (a : AuxData) (ρ l ν : ℝ) (v : E) (q : Groups k→ℝ) (j : Bool) :
    (weak a ρ l ν v q).2 j= -(a.h*a.μ*(M q j true+M q j false)/256+
      a.h*ν*(G q j true-G q j false)/1024+a.h*a.ν*(a.θ j true+a.θ j false)*ξ q/128) := by
  cases j <;>
    simp [weak,aggregate,Fintype.sum_sum_type,Fintype.sum_prod_type,auxCharge,physicalPulse,
      sign,slot] <;> field_simp [a.gpos.ne'] <;> ring
end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

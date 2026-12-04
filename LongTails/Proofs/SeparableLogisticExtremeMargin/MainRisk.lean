import LongTails.Proofs.SeparableLogisticExtremeMargin.NominalStep
import LongTails.Proofs.SeparableLogisticExtremeMargin.PhysicalCharge

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k}

noncomputable def averageMass (F : Model k) (q : Groups k→ℝ) (i : Site k) :=
  (F.m i/4)*(∑ j : Bool,∑ b : Bool,C q j b i)
noncomputable def differenceMass (F : Model k) (q : Groups k→ℝ) (j : Bool) (i : Site k) :=
  (F.m i/2)*(C q j false i-C q j true i)

lemma mean_sum {h ρ μ : ℝ} (f : Site k→ℝ) (m : ∀ i,F.m i=2*h*ρ^2*μ*f i) (q : Groups k→ℝ) :
    (∑ i,averageMass F q i)=h*ρ^2*N μ (R q f).1 := by
  simp only [averageMass,N,R,Fintype.sum_bool,m,mul_add,Finset.sum_add_distrib]
  have scalar (j b) : (∑ i,((2*h*ρ^2*μ*f i)/4)*C q j b i) =
      (h*ρ^2)*((μ/2)*(∑ i,f i*C q j b i)) := by
    rw [Finset.mul_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
  simp_rw [scalar]


lemma store_sum {h ρ μ : ℝ} (f : Site k→ℝ) (y : Site k→centerSpace F) (m : ∀ i,F.m i=2*h*ρ^2*μ*f i) (q : Groups k→ℝ) :
    (∑ i,averageMass F q i • y i)=∑ j : Bool,∑ b : Bool,(h*ρ^2*(μ/2)) • (∑ i,(f i*C q j b i) • y i) := by
  simp only [averageMass,Fintype.sum_bool,Finset.smul_sum,smul_smul,m,mul_add,add_smul,Finset.sum_add_distrib]
  have scalar (j b) : (∑ i,((2*h*ρ^2*μ*f i)/4*C q j b i) • y i)=
      ∑ i,(h*ρ^2*(μ/2)*(f i*C q j b i)) • y i := by
    apply Finset.sum_congr rfl;intro i _;congr 1;ring
  simp_rw [scalar]

lemma diff_sum {h ρ μ : ℝ} (ρp : ρ≠0) (f : Site k→ℝ) (m : ∀ i,F.m i=2*h*ρ^2*μ*f i) (q : Groups k→ℝ) (j : Bool) :
    -(32*((1/128:ℝ)^2/ρ^2))*(∑ i,differenceMass F q j i)=h*(μ/512)*((R q f).1 j true-(R q f).1 j false) := by
  simp only [differenceMass,m,R,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;field_simp;ring
end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticTimerLift LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k} {p : Shell (centerSpace F)} {B : BulkFrame (Site k) p}
variable {D : MainData F B} {a : Anchor p} {w : Full p}

structure Physical (D : MainData F B) : Prop where
  rows : B.y=centeredRow F D.normalized
  masses : ∀ i,F.m i=2*p.h*B.ρ^2*p.win.μ*B.f i
  scale : F.s*B.ρ^2=p.g₀^2
  mean : ∀ s,D.mean s=A F D.x (p.Tm-s)
  center : ∀ s,D.center s=Z F D.normalized D.x (p.Tm-s)
  moves : ∀ t<p.Tm,Move F (D.x t) (D.x (t+1))

lemma reverse_nat {T : ℕ} (t : Fin T) :
    T-t.rev.val=t.val+1 ∧ T-(t.rev.val+1)=t.val := by
  have := t.isLt;simp [Fin.rev];omega

lemma core_read (m : Physical D) (t : Fin p.Tm) (j b : Bool) (i : Site k) :
    C (prob B w (pcoord D w t.rev.val)) j b i=Real.sigmoid
      (LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse.logits F D.x t i+
        shift (w.core.1.out t.succ) (B.y i)-LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip b*(w.core.1.out t.succ).2 j) := by
  have r := (reverse_nat t).1
  have base : D.mean t.rev.val+⟪D.center t.rev.val,B.y i⟫=LongTails.Proofs.SeparableLogisticActiveLift.score F (D.x (t.val+1)) i := by
    rw [m.mean,m.center,r,m.rows];exact reconstruct F D.normalized _ i
  have raw := scores F (D.x (t.val+1)) i
  unfold C prob LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates.logits score pcoord
  simp only [Sum.elim_inl,sample_rev,inner_add_left]
  apply congrArg Real.sigmoid
  simp only [LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse.logits,raw,LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear.shift,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip,ite_true,Bool.false_eq_true,
    ite_false,one_mul,neg_one_mul]
  rw [←base];ring

lemma weak_exact (t : Fin p.Tm) : D.force w t =
    weak (cold D w) B.ρ w.gate.1.out p.win.νG w.gate.2.out (prob B w (pcoord D w t.rev.val)) := by
  change aggregate _ (charge (cold D w) _ _ _)=aggregate _ (auxCharge (cold D w) _)
  congr 1
  funext i
  rcases i with (⟨j,b⟩|⟨j,b⟩|⟨⟩)
  · change Real.sigmoid (moverLogit (rawRead D.mean w.core.1.out t.rev.val) (mst D w t.rev.val) j b)=M (prob B w (pcoord D w t.rev.val)) j (!b)
    rw [p_mover,Bool.not_not]
  · exact (p_gate (D:=D) (w:=w) t.rev.val j b).symm
  · change Real.sigmoid _/(cold D w).g=ξ _/(cold D w).g;rw [p_seed];rfl

lemma cold_next (t : ℕ) :
    let q := prob B w (pcoord D w t)
    (∀ j,(mst D w (t+1)).1 j=(mst D w t).1 j +(16*p.g)^2*p.h*(4*B.mover)*(M q j true+M q j false)+2*p.g*(p.h*p.ν*ξ q)) ∧
    (∀ j,(mst D w (t+1)).2.1 j=(mst D w t).2.1 j+p.h*B.mover*(M q j true-M q j false)+
      (p.h*p.ν/2)*(w.shape (j,true)-w.shape (j,false))*ξ q) ∧
    (mst D w (t+1)).2.2=(mst D w t).2.2+p.h*p.ν*ξ q/4 := by
  dsimp only
  have K : mst D w (t+1)=LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.advance (cold D w) (rawRead D.mean w.core.1.out t) (mst D w t) := rfl
  rw [K,p_seed]
  constructor
  · intro j;rw [p_mover,p_mover]
    unfold LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.advance slowStep LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.mass moverLogit;dsimp only
    change (mst D w t).1 j+256*p.h*p.g^2*(4*B.mover)*_+2*p.h*p.g*p.ν*_=_
    norm_num only [Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,neg_one_mul,one_mul];ring_nf
  · constructor
    · intro j;rw [p_mover,p_mover];unfold LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.advance oddStep LongTails.Proofs.SeparableLogisticExtremeMargin.BurnOffsets.diffStep moverLogit
      dsimp only
      change (mst D w t).2.1 j+(p.h*(4*B.mover)/4)*_+p.h*p.ν*(w.shape (j,true)-w.shape (j,false))/2*_=_
      norm_num only [Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,neg_one_mul,one_mul];ring_nf
    · change (mst D w t).2.2+p.h*p.ν/4*_=_
      ring

end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticTimerLift LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k} {p : Shell (centerSpace F)} {B : BulkFrame (Site k) p}
variable {D : MainData F B} {a : Anchor p} {w : Full p}

lemma response (m : Physical D) (t : Fin p.Tm) (i : Site k) :
    let X := LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse.logits F D.x t
    let u := w.core.1.out t.succ
    let q := prob B w (pcoord D w t.rev.val)
    combined X F.m B.y u i=averageMass F q i-siteMass F D.x t i ∧
    ∀ j,F.m i*average (X i) (LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear.shift u (B.y i)) (u.2 j) true=differenceMass F q j i := by
  dsimp only
  simp only [combined,average,differenceMass,averageMass,Fintype.sum_bool,siteMass,
    core_read (w:=w) m t,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,sub_neg_eq_add]
  constructor
  · ring
  · intro j;ring

lemma corrected_post (z : Matched D a w) (m : Physical D) (t : Fin p.Tm) :
    let s := t.rev.val
    let c := pcoord D w s
    let c' := pcoord D w (s+1)
    let q := prob B w c
    let e := weak (cold D w) B.ρ w.gate.1.out p.win.νG w.gate.2.out q
    c'.1.1=c.1.1+F.s*((∑ i,averageMass F q i)-e.1.1) ∧
    c'.1.2=c.1.2+(∑ i,averageMass F q i • B.y i)-e.1.2 ∧
    ∀ j,(sample w.core.1.out (s+1)).2 j=(sample w.core.1.out s).2 j-
      ((1/128:ℝ)^2/B.ρ^2)*(∑ i,differenceMass F q j i)-e.2 j := by
  dsimp only
  let q := prob B w (pcoord D w t.rev.val)
  let e := weak (cold D w) B.ρ w.gate.1.out p.win.νG w.gate.2.out q
  let u := w.core.1.out t.succ
  let V := w.core.1.out t.castSucc
  have h := regen_exact D.kernel w.core.1.out (D.force w) z.post
  have d := h.2 t
  rw [weak_exact,←m.rows] at d
  change LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear.forward _ F.m B.y _ _ u=V+weight F.s e at d
  have o := nominal_step F D.normalized D.x p.Tm m.moves t t.isLt
  have nA : D.mean (t.rev.val+1)=D.mean t.rev.val+F.s*∑ i,siteMass F D.x t i := by
    simpa only [m.mean,(reverse_nat t).1,(reverse_nat t).2] using o.1
  have nZ : D.center (t.rev.val+1)=D.center t.rev.val+∑ i,siteMass F D.x t i • B.y i := by
    simpa only [m.center,(reverse_nat t).1,(reverse_nat t).2,m.rows] using o.2
  have av (i) := (response (w:=w) m t i).1
  have df (j i) := (response (w:=w) m t i).2 j
  change D.mean _+(sample _ _).1.1=D.mean _+(sample _ _).1.1+_ ∧
    D.center _+(sample _ _).1.2=D.center _+(sample _ _).1.2+_-_ ∧ _
  rw [sample_after _ h.1,sample_rev,nA,nZ]
  constructor
  · have ha := congrArg (fun r : Channel (centerSpace F) => r.1.1) d
    change u.1.1+F.s*∑ i,combined _ F.m B.y u i=V.1.1+F.s*e.1.1 at ha
    dsimp only [u] at ha
    simp only [av,Finset.sum_sub_distrib] at ha
    dsimp only [V,u,e,q] at ha;linarith only [ha]
  constructor
  · have hc := congrArg (fun r : Channel (centerSpace F) => r.1.2) d
    change u.1.2+∑ i,combined _ F.m B.y u i • B.y i=V.1.2+e.1.2 at hc
    dsimp only [u] at hc
    simp only [av,sub_smul,Finset.sum_sub_distrib] at hc
    dsimp only [V,u,e,q] at hc;abel_nf at hc ⊢;linear_combination (norm := module) -hc
  · intro j
    have hj := congrArg (fun r : Channel (centerSpace F) => r.2 j) d
    change u.2 j-_*∑ i,F.m i*average _ _ _ true=V.2 j+e.2 j at hj
    dsimp only [u] at hj
    simp only [df] at hj
    dsimp only [V,u,e,q] at hj;linarith only [hj]

end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k} {p : Shell (centerSpace F)} {B : BulkFrame (Site k) p}
variable {D : MainData F B} {a : Anchor p} {w : Full p}

lemma physical_succ (z : Matched D a w) (m : Physical D) (s : ℕ) (hs : s<p.Tm) :
    pcoord D w (s+1)=pcoord D w s+push B w (prob B w (pcoord D w s)) := by
  let t := (⟨s,hs⟩ : Fin p.Tm).rev
  have T : t.rev.val=s := by simp [t]
  have u := corrected_post z m t
  dsimp only at u;rw [T] at u
  let q := prob B w (pcoord D w s)
  have hd := cold_next (D:=D) (w:=w) s
  have hρ : 0<B.ρ := by linarith only [B.ratio.1]
  have g₀ : 0<p.g₀ := p.gp.trans_le p.frame.1
  have sf : F.s=p.g₀^2/B.ρ^2 := (eq_div_iff (sq_pos_of_pos hρ).ne').mpr m.scale
  apply Prod.ext
  · apply Prod.ext
    · change _=(pcoord D w s).1.1+(push B w q).1.1
      rw [u.1,push,mass_axis,mean_sum B.f m.masses,weak_axis,sf]
      change _+p.g₀^2/B.ρ^2*(p.h*B.ρ^2*N p.win.μ (R q B.f).1-
        -(p.h*B.ρ^2*w.gate.1.out*(p.win.νG/2)*(∑ j,∑ b,G q j b)+p.h*B.ρ^2*p.ν*ξ q/(8*p.g₀)))=_
      change _=_+(p.h*p.g₀^2*(N p.win.μ (R q B.f).1+w.gate.1.out*((p.win.νG/2)*(∑ j,∑ b,G q j b)))+
        (p.g₀/8)*(p.h*p.ν*ξ q))
      field_simp [g₀.ne',hρ.ne'];ring
    · change _=(pcoord D w s).1.2+(push B w q).1.2
      rw [u.2.1,push,mass_center,store_sum B.f B.y m.masses,weak_center]
      change _+_-(-(p.h*B.ρ*(p.win.νG/2)*flux (R q B.f))) • w.gate.2.out=_
      rw [neg_smul,sub_neg_eq_add,add_assoc]
  · apply Prod.ext
    · funext ⟨j,b⟩
      have d := diff_sum hρ.ne' B.f m.masses q j
      have a := u.2.2 j
      rw [weak_side] at a
      have A : 32*(sample w.core.1.out (s+1)).2 j=32*(sample w.core.1.out s).2 j+
          p.h*(p.win.μ/512)*((R q B.f).1 j true-(R q B.f).1 j false)+
          32*(p.h*(4*B.mover)*(M q j true+M q j false)/256+
              p.h*p.win.νG*(G q j true-G q j false)/1024+
              p.h*p.ν*(w.shape (j,true)+w.shape (j,false))*ξ q/128) := by
        change _=_-_* (∑ i,differenceMass F q j i)-
          -(p.h*(4*B.mover)*(M q j true+M q j false)/256+
            p.h*p.win.νG*(G q j true-G q j false)/1024+
            p.h*p.ν*(w.shape (j,true)+w.shape (j,false))*ξ q/128) at a
        linear_combination 32*a+d
      change 32*(sample w.core.1.out (s+1)).2 j+LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip b*(mst D w (s+1)).2.1 j/2=
        (32*(sample w.core.1.out s).2 j+LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip b*(mst D w s).2.1 j/2)+(push B w q).2.1 (j,b)
      rw [A,hd.2.1 j,push,mass_fast]
      change _=_+(p.h*(B.mover*M q j b+(p.win.μ/512*((R q B.f).1 j true-(R q B.f).1 j false)+
        p.win.νG/32*(G q j true-G q j false)))+w.shape (j,b)/2*(p.h*p.ν*ξ q))
      dsimp only [q]
      cases b <;> simp only [LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip,ite_true,Bool.false_eq_true,ite_false] <;> ring
    · apply Prod.ext
      · funext j
        change (mst D w (s+1)).1 j=(mst D w s).1 j+(push B w q).2.2.1 j
        rw [hd.1 j,push,mass_slow];ring
      · change (mst D w (s+1)).2.2=(mst D w s).2.2+(push B w q).2.2.2
        rw [hd.2.2,push,mass_seed]
end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleInstance LongTails.Proofs.SeparableLogisticExtremeMargin.GroupedWeights
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k} {p : Shell (centerSpace F)} {B : BulkFrame (Site k) p}
variable {D : MainData F B} {a : Anchor p} {w : Full p}

noncomputable def actual (B : BulkFrame (Site k) p) (w : Full p) :=
  dataset (axis F) w.gate.2.out.val (xs F p.g₀ B.ρ B.y) (fun j b => w.shape (j,b)) p.g p.g₀ w.gate.1.out
noncomputable def packCoord (B : BulkFrame (Site k) p) := lift F p.g p.g₀ B.ρ

lemma pack_read (D : MainData F B) (w : Full p) (c : Coords (centerSpace F)) (i : Groups k) :
    ⟪packCoord B c,actual B w i⟫=logits B w c i :=
  physical_read p.gp.ne' (p.gp.trans_le p.frame.1).ne' (by linarith only [B.ratio.1]) D.normalized _ _ _ _ _

lemma pack_step (D : MainData F B) (w : Full p) (n : ℕ)
    (hf : ∀ i,freq B.f p.win.μ p.win.νG B.mover p.ν i=(count k n i:ℝ)/n) (c d : Coords (centerSpace F))
    (eq : d=c+push B w (prob B w c)) :
    packCoord B d=packCoord B c+∑ i,(p.h*((count k n i:ℝ)/n)*Real.sigmoid (-⟪packCoord B c,actual B w i⟫)) • actual B w i := by
  rw [eq,map_add];unfold push impulse;rw [map_sum];simp_rw [map_smul]
  congr 1;apply Finset.sum_congr rfl;intro i _;rw [hf,pack_read D]
  apply congrArg
  exact image F p.gp.ne' (p.gp.trans_le p.frame.1).ne' (by linarith only [B.ratio.1]) _ _ _ _ i

lemma prob_zero (B : BulkFrame (Site k) p) (w : Full p) :
    prob B w 0=(fun _ => 1/2) := by
  funext i;rcases i with ((⟨j,i,b⟩|⟨j,b⟩)|(⟨j,b⟩|⟨⟩)) <;> simp [prob,logits,score,Real.sigmoid_def]
  all_goals ring

lemma row_scale (D : MainData F B) (m : Physical D) (i : Site k) :
    xs F p.g₀ B.ρ B.y i=B.ρ • rowVec F i := by
  have hρ : 0<B.ρ := by linarith only [B.ratio.1]
  have g₀ := p.gp.trans_le p.frame.1
  have eq : B.ρ*Real.sqrt F.s=p.g₀ := by
    apply (sq_eq_sq₀ (mul_nonneg hρ.le (Real.sqrt_nonneg _)) g₀.le).mp
    rw [mul_pow,Real.sq_sqrt F.hs.le,mul_comm,m.scale]
  rw [m.rows]
  change p.g₀ • axis F+B.ρ • (rowVec F i-Real.sqrt F.s • axis F)=_
  rw [smul_sub,smul_smul,eq];abel

lemma row_data (D : MainData F B) (m : Physical D) :
    (∀ i,‖xs F p.g₀ B.ρ B.y i‖=B.ρ) ∧ (∀ i,⟪axis F,xs F p.g₀ B.ρ B.y i⟫=p.g₀) ∧
    (∑ i,B.f i • xs F p.g₀ B.ρ B.y i)=p.g₀ • axis F := by
  have hρ : 0<B.ρ := by linarith only [B.ratio.1]
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · rw [row_scale D m,norm_smul,unit_length,Real.norm_eq_abs,abs_of_pos hρ,mul_one]
  · have e := (B.y i).property.2
    rw [real_inner_comm] at e
    unfold xs;rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,(projected F D.normalized).1,
      e];ring
  · have a : (∑ i,B.f i • (B.y i).val)=0 := by
      have h := congrArg (fun z : centerSpace F => z.val) B.meanZero
      simpa only [Submodule.coe_sum,Submodule.coe_zero,SetLike.val_smul] using h
    simp only [xs,smul_add,smul_smul,Finset.sum_add_distrib,←Finset.sum_smul,←Finset.sum_mul,B.fn,one_mul]
    have t : (∑ i,(B.f i*B.ρ) • (B.y i).val)=B.ρ • ∑ i,B.f i • (B.y i).val := by
      rw [Finset.smul_sum];simp_rw [smul_smul,mul_comm B.ρ]
    rw [t,a,smul_zero,add_zero]
end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticTimerLift LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open LongTails.Proofs.SeparableLogisticExtremeMargin.GroupedWeights LongTails.Proofs.SeparableLogisticTraceMoments
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k} {p : Shell (centerSpace F)} {B : BulkFrame (Site k) p}
variable {D : MainData F B} {a : Anchor p} {w : Full p} {n : ℕ}

lemma burn_risk (z : Matched D a w) (hn : 0<n) (t : ℕ) (ht : t≤p.win.time) :
    Real.sigmoid (-16)/16≤LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleLoss.risk k n (logits B w (bcoord B a w t)) := by
  obtain ⟨b,h⟩ := (z.regular t true (by by_cases h:t<p.win.time;exact Or.inl h;exact Or.inr ⟨rfl,by omega⟩)).2
  apply LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleLoss.burn _ hn true b
  change Cslow B w t true+w.sl t (true,b)≤16
  linarith only [h.1]

lemma close_clone (m : Physical D) (t : Fin p.Tm) (i : Site k) :
    ∃ b : Bool,logits B w (pcoord D w t.rev.val) (.inl (.inl (true,i,b)))≤
      LongTails.Proofs.SeparableLogisticActiveLift.score F (D.x (t.val+1)) i+1/8 := by
  let u := w.core.1.out t.succ
  let E := pcoord D w t.rev.val
  have hh : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have one : 16≤p.h^100 := by
    have H := pow_le_pow_right₀ (show 1≤p.h by linarith only [p.toBurnEnv.hp]) (show 1≤100 by norm_num)
    rw [pow_one] at H;linarith only [p.toBurnEnv.hp,H]
  have us : ‖u‖≤1/16 := (norm_le_pi_norm w.core.1.out t.succ).trans <|
    w.tube.1.trans (one_div_le_one_div_of_le (by norm_num) one)
  have ua := (norm_fst_le u.1).trans ((norm_fst_le u).trans us)
  have uz := (norm_snd_le u.1).trans ((norm_fst_le u).trans us)
  have iy := (abs_real_inner_le_norm u.1.2 (B.y i)).trans <| (mul_le_of_le_one_right (norm_nonneg _) (B.unit i)).trans uz
  have base : D.mean t.rev.val+⟪D.center t.rev.val,B.y i⟫=LongTails.Proofs.SeparableLogisticActiveLift.score F (D.x (t.val+1)) i := by
    rw [m.mean,m.center,(reverse_nat t).1,m.rows];exact reconstruct F D.normalized _ i
  have H : E.1.1+⟪E.1.2,B.y i⟫≤LongTails.Proofs.SeparableLogisticActiveLift.score F (D.x (t.val+1)) i+1/8 := by
    change D.mean _+(sample _ _).1.1+⟪D.center _+(sample _ _).1.2,B.y i⟫≤_
    rw [inner_add_left,sample_rev]
    dsimp only [u] at ua iy;rw [Real.norm_eq_abs] at ua
    linarith only [(abs_le.mp ua).2,(abs_le.mp iy).2,base]
  let S := E.2.1 (true,true)+E.2.1 (true,false)
  by_cases h : 0≤S
  · refine ⟨false,?_⟩;change E.1.1+⟪E.1.2,B.y i⟫+(-1)*S/64≤_;linarith
  · refine ⟨true,?_⟩;change E.1.1+⟪E.1.2,B.y i⟫+1*S/64≤_;linarith

lemma main_risk (m : Physical D) (_hn : 0<n)
    (hf : ∀ i,freq B.f p.win.μ p.win.νG B.mover p.ν i=(count k n i:ℝ)/n)
    (s : ℕ) (hs : s<p.Tm) : F.b*F.M/(64*p.h)≤LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleLoss.risk k n (logits B w (pcoord D w s)) := by
  let t := (⟨s,hs⟩ : Fin p.Tm).rev
  have ht : t.rev.val=s := by simp [t]
  let i := active D.x t
  obtain ⟨b,h⟩ := close_clone (w:=w) m t i
  rw [ht] at h
  let j : Groups k := .inl (.inl (true,i,b))
  apply LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleLoss.main F D.x t n (m.moves t t.isLt) p.h (by linarith only [p.toBurnEnv.hp])
  refine ⟨j,h,?_⟩
  have hh : 0≤p.h := by linarith only [p.toBurnEnv.hp]
  have hμ : 0≤p.win.μ := by linarith only [p.win.μbox.1]
  have small : B.ρ^2≤1 := (pow_le_pow_left₀ (by linarith only [B.ratio.1]) B.ratio.2 2).trans (by norm_num)
  rw [←hf,m.masses]
  change _≤4*p.h*(p.win.μ/2*B.f i)
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small (mul_nonneg hh hμ)) (B.fpos i)]

end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

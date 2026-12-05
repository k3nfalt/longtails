import LongTails.Proofs.SeparableLogisticIsotonic.PeriodLaunchCost
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodEntry
namespace LogisticRenewal.Motif.Segments.Choice
noncomputable section
open LogisticRenewal.Period LogisticRenewal.Period.Pack LogisticRenewal.Period.Clock
open scoped RealInnerProductSpace
variable {a:ℕ→ℝ} {T J N:ℕ} {A b c Q target L B P ε g:ℝ} (X:Choice a T J A b c Q)
variable (C:X.CoarseBank) (F:X.FineBank) (h:PhysicalGuards N J A b c Q target L B P ε)
local notation "aa" => Size.a L
local notation "dd" => Size.d L
local notation "z" => physicalScale L
local notation "heat" => (20*Real.log P+2)
local notation "zp" => scale_pos (PhysicalGuards.ll h)
local notation "Z" => X.table C F aa dd heat z zp
local notation "Y" => C.scaled z (le_of_lt (scale_pos (PhysicalGuards.ll h)))
local notation "V" => F.scaled z (le_of_lt (scale_pos (PhysicalGuards.ll h)))
lemma funded (gp:0<g) (cg:g^2*target=1) (bd:∀i<T,0≤a i ∧ a i≤A)
    (cap:(∑i∈Finset.range T,a i)≤c*A):
    ∃u:Spatial C.E F.E (X.fine.N+1) X.G.N,∃k:ℕ,Bounds Z u k g target B P
      ∧ 1+(k+∑i,samples Z B i)=N:=by
  classical
  have cn:=X.paid.1.trans X.paid.2
  obtain ⟨lm,N32,P16,tp,kn,zp',bp,ba,bP,tim⟩:=h.dimensions cn
  have hL:=h.ll;have sg:=Size.gains lm
  have tube:=X.controls C F aa dd heat z zp h.b1 ba sg.2.1 kn bd cap
  let u:=Table.sep (n:=X.fine.N+1) (m:=X.G.N) (aa⁻¹ • (Y).u) (aa⁻¹ • (V).u)
  have ax:=X.axis C F aa dd heat z zp sg.2.2.1.ne' tube.ap
  have shelf:16+‖u‖^2≤target:=by rw [show ‖u‖^2=_ from ax.2];exact Size.axis lm h.paid (X.dualSum h.axis)
  have pulse:=X.G.pulseBounds bp ba (by linarith only [X.fp]) bd cap
  have z1:2≤z:=by
    unfold physicalScale Size.gain
    nlinarith only [mul_nonneg (show 0≤L by linarith) (show 0≤L^2-1 by nlinarith only [sq_nonneg (L-1),lm]),lm]
  have doses(i):1≤(Z).dose i:=by
    cases i with
    | inl i=>change 1≤z*X.fine.f i;nlinarith only [mul_le_mul_of_nonneg_left (X.fine.low i) zp'.le, z1]
    | inr j=>
      change 1≤z*X.G.r j
      have q:1≤X.G.r j:=by linarith only [(pulse j).2.2.1,h.b1]
      exact one_le_mul_of_one_le_of_one_le (by linarith) q
  have sizes:=X.sizes h.b1 h.bal h.sj
  have label:=X.labelMass C F aa dd heat z zp
  have count:(X.fine.N+1+X.G.N:ℝ)+2*((∑i,(Z).f i)+(∑j,(Z).a j))/B≤N/32:=by
    have mass : (∑i,(Z).f i)+(∑j,(Z).a j)≤z*(64*c*A):=by rw [add_comm];exact label
    have q:=counts (n:=X.fine.N+1) sizes.1 sizes.2 h.many h.gain h.step cn h.cs (mul_nonneg zp'.le (bp.le.trans ba)) mass
    simpa only [Nat.cast_add,Nat.cast_one] using q
  let m:=∑i,samples Z B i
  let k:=N-(1+m)
  have total:(m:ℝ)≤(N:ℝ)/32:=by
    have p:=(Pack.total Z B (zero_lt_one.trans_le h.step) doses).trans (by simpa only [Nat.cast_add,Nat.cast_one] using count)
    simpa only [m,Nat.cast_sum] using p
  have nN:1+m≤N:=by
    have cut:1+(m:ℝ)≤N:=by linarith only [total,N32]
    exact_mod_cast cut
  have pay:1+(k+m)=N:=by dsimp only [k];omega
  have re:(1:ℝ)+((k:ℝ)+(m:ℝ))=N:=by exact_mod_cast pay
  have half:(N:ℝ)/2≤k:=by linarith only [re,N32,total]
  have cLog:Real.log (1+B)≤Real.log P:=Real.log_le_log (by have w:=h.step;positivity) bP
  have log0:0≤Real.log P:=Real.log_nonneg (by linarith)
  have odds:Real.log (1+B)≤L:=cLog.trans (by linarith only [h.heat,log0])
  have bases:=X.baseBounds C F h.ll h.cs h.b1 ba kn h.heat bd cap
  have mix:(∀j,∑i,|(Z).mix j i|≤1):=by
    apply (Z).mix_size tube.fp tube.ap;intro j sel;rw [X.fineMass C F aa dd heat z zp]
    apply mul_le_mul_of_nonneg_left _ zp'.le
    linarith only [(pulse j).2.2.2.2.2 sel,X.fp]
  have norms:=normBounds Z lm h.b1 sizes.1 sizes.2 rfl sg.2.1 mix bases.1 bases.2 (zero_lt_one.trans_le h.step) doses odds
  have ent:=X.entry C F h.ll h.cs h.b1 ba h.bal kn h.heat bd cap
  have realMass:=X.trueMass C F aa dd heat z zp
  have finances:=h.launch half cn shelf (norm_nonneg u) (norms.1.trans (add_le_add ent (le_refl _))) norms.2.1
    (norm_nonneg _) (norm_nonneg _) realMass
  refine ⟨u,k,?_,pay⟩
  refine ⟨gp,cg,shelf,ax.1,X.unitRows C F h.ll h.aq h.cs h.b1 ba h.bal kn h.heat bd cap,h.step,?_,doses,?_,finances.1,P16,finances.2.1,?_,?_,?_,finances.2.2.2.1,cLog,le_rfl,?_,finances.2.2.2.2.2⟩
  · linarith only [half,N32]
  · simpa only [Nat.cast_add,Nat.cast_one] using count.trans (show (N:ℝ)/32≤k/8 by linarith only [half,N32])
  · intro i;exact (norms.2.2 i).trans finances.2.2.1
  · have fineReal : (X.fine.N:ℝ)+1≤L*b:=by simpa only [Nat.cast_add,Nat.cast_one] using sizes.1
    have subtotal:(X.fine.N+1+X.G.N+2:ℝ)≤P:=by linarith only [fineReal,sizes.2,h.many,h.big,tim]
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using subtotal
  · have time:=X.callUpper C F aa dd heat z zp (fun i=>doses (.inl i)) (fun j=>doses (.inr j))
    have big:z*(64*c*A)≤P:=by
      have cL:c≤L:=by nlinarith only [h.cs,sq_nonneg c,cn]
      have q:=mul_le_mul_of_nonneg_right cL (mul_nonneg zp'.le (bp.le.trans ba))
      nlinarith only [q,h.gain,h.big,tim,N32,mul_nonneg zp'.le (mul_nonneg (by linarith only [lm]:0≤L) (bp.le.trans ba))]
    exact time.trans big
  · have eq: B*(k:ℝ)/target=B*k*g^2:=by field_simp [show target≠0 by linarith];linear_combination -(B*k)*cg
    rw [←eq];exact finances.2.2.2.2.1
end
end LogisticRenewal.Motif.Segments.Choice

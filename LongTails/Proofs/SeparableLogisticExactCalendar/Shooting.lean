import LongTails.Proofs.SeparableLogisticExactCalendar.Bounds
open Real LongTails.Proofs.SeparableLogisticObtuse LongTails.Proofs.SeparableLogisticBoxInverse
namespace LongTails.Proofs.SeparableLogisticExactCalendar
variable {I:Type*} [Fintype I] [DecidableEq I]
noncomputable section
lemma shoot {G:I→I→ℝ}{f s A B ζ δ M m:ℝ}(net:Network G f s)(C:Gates (Fintype.card I) f s A B ζ δ M)
    (v:I→ℝ)(vn:∀i,0≤v i)(mass:∑i,v i≤M)(T:ℕ)(act:ℕ→I)(pivot:∀t<T,δ≤plan ζ G v act t (act t))
    (mp:0≤m)(g:ℝ)(w:(I→ℝ)→I→ℝ)(cw:Continuous w)(wn:∀a,(∀i,0≤a i ∧ a i≤M)→∀i,0≤w a i):
    ∃x:bank I T→ℝ, x∈Set.Icc 0 (cap M (ζ*δ/2) (exp (-(B*f*δ/2))) (exp (-(B*A))) T act) ∧ update G s m g A B v act w x=x:=by
  let U:=cap M (ζ*δ/2) (exp (-(B*f*δ/2))) (exp (-(B*A))) T act
  let box:=Set.Icc 0 U
  let F:=update (T:=T) G s m g A B v act w
  have ok(x:box):F x∈box ∧ ∀t:Fin T,δ/2≤dose G s (anchor x.val) v act (read x.val) t (act t) ∧ dose G s (anchor x.val) v act (read x.val) t (act t)≤1/2:=
    gates net C v vn mass T act pivot mp g w wn x.val x.property
  have fc:Continuous (fun x:box=>F x.val):=by
    apply continuous_pi
    intro j;cases j with
    | inl i=>exact (pathContinuous G s v act T i).comp continuous_subtype_val
    | inr b=>rcases b with ⟨t,_|j⟩
             · exact continuous_sigmoid.comp ((continuous_const.mul ((passiveContinuous G s m g A v act w cw t).comp continuous_subtype_val)).neg)
             · by_cases eq:j=act t
               · subst j
                 let q:=fun x:box=>dose G s (anchor x.val) v act (read x.val) t (act t)
                 have qc:Continuous q:=(doseContinuous G s v act t (act t)).comp continuous_subtype_val
                 have qp(x:box):0<q x:=(half_pos C.pivot).trans_le ((ok x).2 t).1
                 have c1(x:box):0<1-q x:=by linarith only [((ok x).2 t).2,show q x=dose G s (anchor x.val) v act (read x.val) t (act t) from rfl]
                 have od:Continuous (fun x:box=>log ((1-q x)/q x)):=((continuous_const.sub qc).div qc (fun x=>(qp x).ne')).log (fun x=>(div_pos (c1 x) (qp x)).ne')
                 simpa only [F,update,ite_true,odds,q] using od.div_const B
               · simp only [F,update,ite_eq_right eq]
                 exact continuous_sigmoid.comp ((continuous_const.mul ((pathContinuous G s v act (t+1) j).comp continuous_subtype_val)).neg)
  have hi:(0:bank I T→ℝ)≤U:=by
    intro j;cases j with
    | inl i=>exact C.mass
    | inr b=>rcases b with ⟨t,_|j⟩
             · exact (exp_pos _).le
             · dsimp only [U,cap];split
               · change 0≤ζ*δ/2;positivity [C.angle,C.pivot]
               · exact (exp_pos _).le
  let F':C(box,box):=⟨fun x=>⟨F x.val,(ok x).1⟩,fc.subtype_mk _⟩
  obtain ⟨x,fix⟩:=brouwer_fixed_point box (convex_Icc ..) isCompact_Icc ⟨0,le_rfl,hi⟩ F'
  exact ⟨x.val,x.property,congrArg Subtype.val fix⟩

lemma scores {G:I→I→ℝ}{f s A B ζ δ M m:ℝ}(net:Network G f s)(C:Gates (Fintype.card I) f s A B ζ δ M)
    (v:I→ℝ)(vn:∀i,0≤v i)(mass:∑i,v i≤M)(T:ℕ)(act:ℕ→I)(pivot:∀t<T,δ≤plan ζ G v act t (act t))
    (mp:0≤m)(g:ℝ)(w:(I→ℝ)→I→ℝ)(cw:Continuous w)(wn:∀a,(∀i,0≤a i ∧ a i≤M)→∀i,0≤w a i):
    ∃x:bank I T→ℝ,
      (∀i,0≤anchor x i ∧ anchor x i≤M) ∧
      (path G s (anchor x) v act (read x) T=anchor x) ∧
      ∀t:Fin T,(read x t none=sigmoid (-(B*passive G s m g A v act w x t))) ∧
        (∀i,dose G s (anchor x) v act (read x) t i=sigmoid (-(B*path G s (anchor x) v act (read x) (t+1) i))) ∧
        δ/2≤dose G s (anchor x) v act (read x) t (act t):=by
  obtain ⟨x,mem,fix⟩:=shoot net C v vn mass T act pivot mp g w cw wn
  let Q:=dose G s (anchor x) v act (read x)
  let Y:=path G s (anchor x) v act (read x)
  have valid:= (gates net C v vn mass T act pivot mp g w wn x mem).2
  refine ⟨x,fun i=>⟨mem.1 (.inl i),mem.2 (.inl i)⟩,funext (fun i=>congrFun fix (.inl i)),?_⟩
  intro t
  have rd(j:Option I):read x t j=x (.inr (t,j)):=by simp [read]
  refine ⟨(rd none).trans (congrFun fix (.inr (t,none))).symm,?_,(valid t).1⟩
  intro j
  by_cases eq:j=act t
  · subst j
    let i:=act t
    have q0:0<Q t i:=(half_pos C.pivot).trans_le (valid t).1
    have q1:Q t i<1:=lt_of_le_of_lt (valid t).2 (by norm_num)
    have hit:Y (t+1) i=read x t (some i):=by
      change Y t i-(∑k,Q t k*G k i)+(s-2*anchor x i)*read x t none=_
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),net.unit]
      have r(k)(h:k∈Finset.univ.erase i):Q t k=read x t (some k):=by simp only [Q,dose,amount,ite_eq_right (show k≠act t from Finset.ne_of_mem_erase h)]
      rw [Finset.sum_congr rfl (fun k hk=>congrArg (fun z:ℝ=>z*G k i) (r k hk))]
      have bill:Q t i=Y t i-read x t (some i)-(∑k∈Finset.univ.erase i,read x t (some k)*G k i)+(s-2*anchor x i)*read x t none:=by simp [Q,Y,dose,amount,i]
      linarith only [bill]
    have fix':odds (Q t i)/B=read x t (some i):=by
      have h:=congrFun fix (.inr (t,some i))
      rw [rd];simpa [update,Q,i] using h
    change Q t i=sigmoid (-(B*Y (t+1) i))
    rw [hit,←fix',show B*(odds (Q t i)/B)=odds (Q t i) by field_simp [C.hot.ne'],sigmoid_def,neg_neg,odds,exp_log (div_pos (by linarith only [q1]) q0)]
    field_simp;ring
  · have h:=congrFun fix (.inr (t,some j))
    simpa only [dose,amount,ite_eq_right eq,update,rd] using h.symm
end
end LongTails.Proofs.SeparableLogisticExactCalendar

import LongTails.Proofs.SeparableLogisticNestedLifts.Original

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
open SeparableLogisticBoxInverse (odds)
noncomputable section

variable {e:Env} {x:e.X}
def Env.corrected (e:Env) (x:e.X) (t:ℕ) (i:Fin 9):=e.raw x t i+e.error x t i
def Env.ok (e:Env) (x:e.X) (t:ℕ) (i:Fin 9):=Family.Agreement e.B (1/e.d^20) (e.nine x t i) (e.corrected x t i) (e.tag₉ t i)

lemma Data.errSmall (Z:Data e) (x:e.X) {t:ℕ} (tc:t<e.horizon) (i:Fin 9):|e.error x t i|≤1/e.d^20:=by
  have d:1≤e.d:=by linarith only [Z.size.2.2.2.2.1]
  have hot:=ThermalResolution.above (one_le_pow₀ d) Z.hot
  exact (Z.ghost x tc.le i).trans (one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le d) _) (by linarith only [Z.seed.posB,hot]))

lemma Matched.nativeAgreement (A:Matched e x) {t:ℕ} (live:t<e.f e.C) (i:Fin 9):e.ok x (e.finalDate t) i:=by
  have Z:=A.data
  have pp:0<e.f 0:=by rw [show e.f 0=e.burn+1 from Dates.origin ..];omega
  have Fp:e.F 0=e.f 0:=by simp [Env.F,StackClock.next]
  have lp:0<e.L:=Z.seed.lp
  have mid:e.middleDate t<e.F e.C₂:=by rw [show e.F e.C₂=edge e.f (2*e.L) e.C from boundary _ _ _ (by omega)];exact (stamp_bounds _ live).2
  have ok:e.finalDate t<e.horizon:=(stamp_bounds (2*e.M) mid).2
  have acts:=(Z.actions x).1 t live
  have origin (z:t=0) (v:Fin 9):Family.Agreement e.B (1/e.d^20) (1/2) (e.corrected x (e.finalDate t) v) none:=by
    have at':e.finalDate t=0:=by rw [z];simp [Env.finalDate,Env.middleDate,stamp,ite_eq_left pp,Fp]
    change 1/2=Real.sigmoid (-(e.B*(e.raw x (e.finalDate t) v+e.error x (e.finalDate t) v)))
    rw [at'];change 1/2=Real.sigmoid (-(e.B*(0+0)));simp [one_div]
  unfold Env.ok
  rw [acts.1,acts.2]
  have newer (a:Fin 9) (young:a.val<4):
      Family.Agreement e.B (1/e.d^20) (if t=0 then 1/2 else 0) (e.corrected x (e.finalDate t) a) (if t=0 then none else some false):=by
    by_cases z:t=0
    · simpa only [ite_eq_left z] using origin z a
    simp only [ite_eq_right z]
    apply And.intro rfl
    apply Family.guarded false _ (Z.errSmall x ok a)
    change 2*(1/e.d^20)≤_
    rw [show 2*(1/e.d^20)=2/e.d^20 by ring]
    apply A.extraGuard ok a young
    rw [acts.1,ite_eq_right z]
    rcases support e a young with ⟨b,rfl⟩|⟨b,rfl⟩ <;> cases b <;> rfl
  refine Fin.cases (newer 0 (by decide)) (fun j=>Fin.cases (newer 1 (by decide)) (fun a=>?_) j) i
  refine Fin.cases (newer _ (by decide)) (fun j=>Fin.cases (newer _ (by decide)) (fun a=>?_) j) a
  let v:Fin (ExpandedClock.horizon e.burn e.K e.P e.J):=⟨t,by exact (Dates.endDate e.burn e.K e.P e.J Z.seed.pp Z.seed.jp) ▸ live⟩
  let w:=e.W x
  change Family.Agreement _ _ (w.amount (w.calendarMark e.N e.burn t a)) _ (tailAt (K:=e.K) (P:=e.P) («J»:=e.J) e.N e.burn t a)
  erw [tail_eq w]
  cases mark:w.calendarMark e.N e.burn t a with
  | half=>exact origin (half_zero w e.N e.burn v a mark) _
  | sat h=>
    refine ⟨rfl,Family.guarded h ?_ (Z.errSmall x ok _)⟩
    rw [show 2*(1/e.d^20)=2/e.d^20 by ring]
    by_cases late:e.burn<t
    · exact A.postGuard (t:=v) late a h mark
    · have nz:t≠0:=by intro eq;rw [eq,start_mark] at mark;contradiction
      obtain ⟨j,js⟩:=Nat.exists_eq_succ_of_ne_zero nz
      rw [js] at mark ⊢
      exact A.burnGuard (by omega:j<e.burn) a h mark
  | gate p=>
    have loc:=gateAddress w _ _ v a p mark
    have hit:=A.baseContact p
    dsimp only at hit;erw [loc] at hit
    change w.weight p=Real.sigmoid (-(e.B*(e.raw x (e.finalDate t) _+e.error x (e.finalDate t) _)))
    change e.raw x (e.finalDate t) a.succ.succ.succ.succ+e.error x (e.finalDate t) a.succ.succ.succ.succ=_ at hit
    rw [hit]
    apply (LogisticUniformCollision.HighBox.inverse Z.seed.posB _).symm
    have w':=Model.all_weights (tuned Z.seed.scales (e.core x)) p
    exact ⟨(one_div_pos.mpr (by linarith only [Z.seed.scales.large]:0<e.Q)).trans_le ((unit_weight Z.seed.scales (e.core x)).trans w'.1),w'.2.trans_lt (by norm_num)⟩

lemma join_pick {α:Type*} {n:ℕ} (b:Bool) (x z:α) (i:Fin (n+2+2)):
    join z z (injection b x z) i=if i=(row (n:=n) b).succ.succ then x else z:=by
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun s=>?_) j) i
  · simp only [join,Fin.cons_zero];split
    · rename_i eq;have bad:=congrArg Fin.val eq;change 0=(row (n:=n) b).val+1+1 at bad;omega
    · rfl
  · simp only [join,Fin.cons_succ,Fin.cons_zero];split
    · rename_i eq;have bad:=congrArg Fin.val eq;change 1=(row (n:=n) b).val+1+1 at bad;omega
    · rfl
  · simpa only [join,Fin.cons_succ,Fin.succ_inj] using pick b x z s

lemma Matched.pulseAgreement (A:Matched e x) {h t:ℕ} (hc:h<e.C) (live:t<e.horizon)
    (in₁:blockStart e.f (2*e.L) (2*e.M) h≤t) (in₂:t<blockStop e.f (2*e.L) (2*e.M) h)
    (active:Fin 9) {w:ℝ} (unit:w∈Set.Ioo 0 1)
    (amount:∀i,e.nine x t i=if i=active then w else 0) (tagged:∀i,e.tag₉ t i=if i=active then none else some false)
    (hit:e.raw x t active+e.error x t active=odds w/e.B) (i:Fin 9):e.ok x t i:=by
  unfold Env.ok;rw [amount,tagged]
  by_cases yes:i=active
  · subst i;simp only [ite_true]
    change w=Real.sigmoid (-(e.B*(_+_)));rw [hit]
    exact (LogisticUniformCollision.HighBox.inverse A.data.seed.posB unit).symm
  · simp only [ite_eq_right yes]
    refine ⟨rfl,Family.guarded false ?_ (A.data.errSmall x live i)⟩
    change 2*(1/e.d^20)≤_
    rw [show 2*(1/e.d^20)=2/e.d^20 by ring]
    by_cases young:i.val<4
    · exact A.extraGuard live i young (by rw [amount,ite_eq_right yes])
    · let j:Fin 5:=⟨i.val-4,by have:=i.isLt;omega⟩
      have eq:i=j.succ.succ.succ.succ:=by apply Fin.ext;change i.val=i.val-4+1+1+1+1;omega
      rw [eq];exact A.zoneGuard hc in₁ in₂ j

lemma Matched.agreement (A:Matched e x) {t:ℕ} (live:t<e.horizon) (i:Fin 9):e.ok x t i:=by
  have Z:=A.data
  have dp:0<e.d:=by linarith only [Z.size.2.2.2.2.1]
  obtain ⟨_,mid,last⟩:=Z.actions x
  rcases Z.decompose live with ⟨s,sc,rfl⟩|(⟨h,hc,j,jc,b,rfl⟩|⟨h,hc,j,jc,b,rfl⟩)
  · exact A.nativeAgreement sc i
  · obtain ⟨u,uc,lo,hi⟩:=Z.zones.1 _ hc _ jc b
    have steps:=mid _ hc _ jc b
    have amt:=(Z.both x).first.active _ hc _ jc b
    apply A.pulseAgreement uc live lo hi (row (n:=5) b).succ.succ
      ⟨(one_div_pos.mpr (pow_pos dp _)).trans_le amt.1,amt.2.trans_lt (by norm_num)⟩ _ _ (A.innerContact hc jc b) i
    · intro a;rw [steps.1];exact join_pick ..
    · intro a;rw [steps.2];exact join_pick ..
  · obtain ⟨u,uc,lo,hi⟩:=Z.zones.2 _ hc j b
    have steps:=last _ hc _ jc b
    have amt:=(Z.both x).second.active _ hc _ jc b
    apply A.pulseAgreement uc live lo hi (row b)
      ⟨(one_div_pos.mpr (pow_pos dp _)).trans_le amt.1,amt.2.trans_lt (by norm_num)⟩ _ _ (A.outerContact hc jc b) i
    · intro a;rw [steps.1];exact pick ..
    · intro a;rw [steps.2];exact pick ..

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticTrajectory (point)
open scoped RealInnerProductSpace
noncomputable section

variable {e:Env} {x:e.X}

lemma Matched.run (A:Matched e x) (real:ℕ→Fin 9→ℝ) (T:ℕ) (live:T<e.horizon) (init:∀i,real 0 i=0)
    (step:∀j<T,∀i,real (j+1) i=real j i+∑a,Real.sigmoid (-(e.B*real j a))*e.A₉ x a i):
    ∀j≤T,∀i,real j i=e.corrected x j i:=by
  apply corrected_run e.tag₉ (e.A₉ x) (e.raw x) real (e.nine x) T (fun i=>init i) step (fun _ _ _=>rfl)
  · intro t ht i h
    have q:=A.agreement (ht.trans live) i
    unfold Env.ok at q;rw [h] at q;exact q
  · intro t ht i b h
    have q:=A.agreement (ht.trans live) i
    unfold Env.ok at q;rw [h] at q;exact q

lemma Matched.witness (A:Matched e x) (t:ℕ) (tc:t<e.horizon):
    ∃i,1/e.d^12≤Real.sigmoid (-(e.B*e.corrected x t i)):=by
  obtain ⟨i,paid⟩:=(A.data.funding x t tc).2
  refine ⟨i,?_⟩
  have qr:=A.agreement tc i
  have Z:=A.data
  have dp:1≤e.d:=by linarith only [Z.size.2.2.2.2.1]
  have pp:0<1/e.d^12:=one_div_pos.mpr (pow_pos (zero_lt_one.trans_le dp) _)
  unfold Env.ok at qr
  cases tag:e.tag₉ t i with
  | none =>rw [tag] at qr;exact paid.trans_eq qr
  | some b=>
    rw [tag] at qr
    cases b
    · have no:e.nine x t i=0:=qr.1
      linarith only [no,pp,paid]
    · have guard:e.corrected x t i≤ -(1/e.d^20):=qr.2
      have non:e.corrected x t i≤0:=guard.trans (neg_nonpos.mpr (one_div_pos.mpr (pow_pos (zero_lt_one.trans_le dp) _)).le)
      have above:Real.sigmoid 0≤Real.sigmoid (-(e.B*e.corrected x t i)):=
        Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos Z.seed.posB.le non))
      have half:1/e.d^12≤1/2:=one_div_le_one_div_of_le (by norm_num)
        ((show 2≤e.d by linarith only [Z.size.2.2.2.2.1]).trans (by simpa using pow_le_pow_right₀ dp (show 1≤12 by decide)))
      exact half.trans (by simpa [one_div] using above)

lemma Matched.miss (A:Matched e x) {p:Params} (hn:(p.n:ℕ)=9) {g:ℝ}
    (gp:0<g) (rp:0<p.R) (actual:p.R*g=p.γ) (fee:e.d*g^2=1) (gap:9*p.ε<1/e.d^12)
    (T:ℕ) (live:T<e.horizon):
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val (e.B*(p.n:ℝ)/p.R^2))^[t] 0):=by
  obtain ⟨r₀,valid,dot⟩:=A.physical hn gp rp actual fee
  let D₀:=SeparableLogisticPairExtension.data hn r₀
  let idx:=index hn
  let ξ(i:Fin p.n):=embed hn (r₀ (idx.symm i))
  let z (j:ℕ) (i:Fin 9):=⟪point ξ e.B j,ξ (idx i)⟫
  have prod(i a:Fin 9):⟪ξ (idx a),ξ (idx i)⟫=e.A₉ x a i:=by
    simp only [ξ,idx.symm_apply_apply,LinearIsometry.inner_map_map,dot]
  have recurrence (j:ℕ) (_:j<T) (i:Fin 9):
      z (j+1) i=z j i+∑a,Real.sigmoid (-(e.B*z j a))*e.A₉ x a i:=by
    simp only [z,point,inner_add_left,sum_inner,real_inner_smul_left]
    rw [←idx.sum_comp (fun a=>Real.sigmoid (-(e.B*⟪point ξ e.B j,ξ a⟫))*⟪ξ a,ξ (idx i)⟫)]
    simp only [prod]
  have re:=A.run z T live (fun i=>by simp [z,point]) recurrence
  have norm(i:Fin p.n):signed D₀ i=p.R • ξ i:=signed_data hn r₀ i
  have rn:(p.n:ℝ)=9:=by exact_mod_cast hn
  have raw (j:ℕ) (jt:j≤T):p.ε<loss D₀ ((step D₀ (e.B*(p.n:ℝ)/p.R^2))^[j] 0):=by
    obtain ⟨i,hi⟩:=A.witness j (jt.trans_lt live)
    rw [←re j jt i] at hi
    have lo:=SeparableLogisticActiveData.row_loss D₀ ((e.B/p.R) • point ξ e.B j) (idx i)
    rw [SeparableLogisticNormalization.score_scaled D₀ ξ rp.ne' norm e.B,rn] at lo
    rw [SeparableLogisticNormalization.path_scaled D₀ ξ rp.ne' norm]
    change Real.sigmoid (-(e.B*z j i))/9≤_ at lo
    linarith only [lo,hi,gap]
  refine ⟨⟨D₀,valid⟩,fun t ht=>?_⟩
  change p.ε<loss D₀ ((stoppedStep D₀ _)^[t] 0)
  rw [stopped_of_miss D₀ _ t (fun j hj=>raw j (by omega))]
  exact raw t ht


end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

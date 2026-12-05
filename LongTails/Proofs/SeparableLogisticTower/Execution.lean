import LongTails.Proofs.SeparableLogisticTower.OriginalClock
import LongTails.Proofs.SeparableLogisticTower.OriginalScores
import LongTails.Proofs.SeparableLogisticTower.OriginalGeometry

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open SeparableLogisticBoxInverse (odds)
noncomputable section
variable {e:Five} {x:e.X}

lemma Run.smallError (A:Run e x) {t:ℕ} (tc:t<e.layout.stop) (i:Fin (countRows 5 e.depth)):
    |e.family.error x t i|≤1/e.H:=by
  have Z:=A.ready.bounded
  have hh:1≤e.H:=by have c:4≤e.H:=Z.Hpos;linarith only [c]
  have hb:=ThermalResolution.above hh A.ready.hot
  exact (Z.budget x tc.le i).trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hh) (by change e.H≤10*e.B;linarith only [hb,hh]))

lemma Run.nativeAgreement (A:Run e x) {t:ℕ} (tc:t<e.layout.f e.layout.C) (i:Fin 5):
    e.family.agree x (e.day t) (e.axis i):=by
  have Z:=A.ready
  have F:=Z.bounded.feasible x
  have jp:=fun j (h:j<e.layout.r)=>F.length h
  have ok:e.day t<e.layout.stop:=live tc e.depth jp
  obtain ⟨a,b⟩:=native_action (bits:=e.family.bits) (w:=e.family.w x) A.ready.physics.order A.origin.1 F.len jp tc i
  change e.family.action x (e.day t) (e.axis i)=_ at a
  change e.family.mark (e.day t) (e.axis i)=_ at b
  unfold Family.agree
  rw [a,b]
  let v:Fin (ExpandedClock.horizon e.b e.K e.P e.J):=⟨t,by exact (Dates.endDate e.b e.K e.P e.J Z.seed.pp Z.seed.jp) ▸ tc⟩
  let w:=e.model x
  change SeparableLogisticPairExtension.Family.Agreement _ _ (w.amount (w.calendarMark e.N e.b t i)) _ (tailAt (K:=e.K) (P:=e.P) («J»:=e.J) e.N e.b t i)
  erw [tail_eq w]
  cases mark:w.calendarMark e.N e.b t i with
  | half=>
    have zero:=half_zero w e.N e.b v i mark
    have date:e.day t=0:=by change t=0 at zero;rw [zero];exact before A.origin.1 _
    change 1/2=Real.sigmoid (-(e.B*(e.family.raw x (e.day t) _+e.family.error x (e.day t) _)))
    rw [date];change 1/2=Real.sigmoid (-(e.B*(0+0)));simp [one_div]
  | sat h=>
    refine ⟨rfl,SeparableLogisticPairExtension.Family.guarded h ?_ (A.smallError ok _)⟩
    change Model.signedGuard h (2*(1/e.H)) (e.family.raw x (e.day t) (e.axis i))
    rw [show 2*(1/e.H)=2/e.H by ring]
    by_cases late:e.b<t
    · exact A.postGuard (t:=v) late i h mark
    · have nz:t≠0:=by intro eq;rw [eq,start_mark] at mark;contradiction
      obtain ⟨j,js⟩:=Nat.exists_eq_succ_of_ne_zero nz
      rw [js] at mark ⊢
      exact A.burnGuard (by omega:j<e.b) i h mark
  | gate p=>
    have loc:=Nine.gateAddress w _ _ v i p mark
    have hit:=A.seed_contact p
    dsimp only at hit;erw [loc] at hit
    change w.weight p=Real.sigmoid (-(e.B*(e.family.raw x (e.day t) _+e.family.error x (e.day t) _)))
    change e.family.raw x (e.day t) (e.axis i)+e.family.error x (e.day t) (e.axis i)=_ at hit
    rw [hit]
    apply (LogisticUniformCollision.HighBox.inverse Z.seed.posB _).symm
    have w':=Model.all_weights (tuned Z.seed.scales (e.core x)) p
    exact ⟨(one_div_pos.mpr (by linarith only [Z.seed.scales.large]:0<e.Q)).trans_le ((unit_weight Z.seed.scales (e.core x)).trans w'.1),w'.2.trans_lt (by norm_num)⟩

lemma Run.anchor (A:Run e x) {h:ℕ} (hc:h<e.layout.C) (i:Fin 5):
    -(1/e.H)≤e.family.raw x (e.day (e.layout.f h)) (e.axis i):=by
  have Z:=A.ready
  have F:=Z.bounded.feasible x
  obtain ⟨t,k,s,j,b,eq,visit⟩:=Dates.active e.N e.b h hc Z.seed.pp Z.seed.jp
  change t.val=e.layout.f h at eq
  have kind:=Nine.auxMarks (e.model x) _ _ t visit i
  have late:e.b<t.val:=by
    have fp:e.layout.f 0=e.b+1:=Dates.origin ..
    have le:=Z.physics.order.monotone (Nat.zero_le h);omega
  rw [←eq]
  have hh:4≤e.H:=Z.bounded.Hpos
  rcases kind with no|yes
  · have g:=A.postGuard late i false no
    change 2/e.H≤_ at g
    exact ((neg_nonpos.mpr (by positivity : 0≤1/e.H)).trans (by positivity : 0≤2/e.H)).trans g
  · let p:=Pivot.aux k s j b
    have loc:=Nine.gateAddress (e.model x) _ _ t i p yes
    have at':=A.seed_contact p
    dsimp only at at';erw [loc] at at'
    have w:=Model.all_weights (tuned Z.seed.scales (e.core x)) p
    have qp:0<e.Q:=by linarith only [Z.seed.scales.large]
    have lo:=one_div_le_one_div_of_le qp (show e.Q≤e.H by linarith only [Z.qscale,qp])
    have tc:t.val<e.layout.f e.layout.C:=eq ▸ Z.physics.order hc
    have stop:e.day t<e.layout.stop:=live tc e.depth (fun j h=>F.length h)
    have fine:=ThermalResolution.inverse hh Z.hot (lo.trans ((unit_weight Z.seed.scales (e.core x)).trans w.1)) w.2 (Z.bounded.budget x stop.le (e.axis i))
    change e.family.raw x (e.day t) (e.axis i)+e.family.error x (e.day t) (e.axis i)=_ at at'
    exact (abs_le.mp (by rw [eq_sub_of_add_eq at'];exact fine.1 : |e.family.raw x (e.day t) (e.axis i)|≤1/e.H)).1
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
noncomputable section
variable {e:Five} {x:e.X}
lemma originalRow {n r:ℕ} (v:Fin (countRows n r)) (older:2*r≤v.val):
    ∃i:Fin n,index i r=v:=by
  have cap:v.val<n+2*r:=v.isLt.trans_le (rows_formula n r).le
  let i:Fin n:=⟨v.val-2*r,by omega⟩
  refine ⟨i,Fin.ext ?_⟩
  rw [index_number];change v.val-2*r+2*r=v.val;omega

lemma Run.silent (A:Run e x) {t h:ℕ} (tc:t<e.layout.stop)
    (lo:rootStart e.layout.f (extraDays e.layout.J e.depth) h≤t)
    (hi:t<rootStop e.layout.f (extraDays e.layout.J e.depth) h) (i:Fin 5):
    e.family.action x t (e.axis i)=0 ∧ e.family.mark t (e.axis i)=some false:=by
  have F:=A.ready.bounded.feasible x
  have jp:=fun j (h:j<e.layout.r)=>F.length h
  apply inserted_action A.ready.physics.order A.origin.1 F.len jp tc _ i
  intro s sc same
  exact root_disjoint A.ready.physics.order jp sc ⟨same ▸ lo,same ▸ hi⟩

lemma seedPrice {P H:ℝ} {m:ℕ} (big:6≤P) (heat:P^(m+6)≤H):
    2/H+1/H≤1/(2*P^2)*(1/P^m):=by
  have pp:0<P:=by linarith only [big]
  have hp:0<H:=(pow_pos pp _).trans_le heat
  have p4:6≤P^4:=big.trans (by simpa only [pow_one] using pow_le_pow_right₀ (show 1≤P by linarith only [big]) (show 1≤4 by decide))
  have prod:=mul_le_mul_of_nonneg_right p4 (mul_nonneg (pow_nonneg pp.le m) (sq_nonneg P))
  rw [pow_add] at heat
  field_simp
  nlinarith only [prod,heat]

lemma Run.intervalGuard (A:Run e x) {h t:ℕ} (hc:h<e.layout.C)
    (lo:rootStart e.layout.f (extraDays e.layout.J e.depth) h≤t)
    (hi:t<rootStop e.layout.f (extraDays e.layout.J e.depth) h) (i:Fin 5):
    2/e.H≤e.family.raw x t (e.axis i):=by
  let Z:=A.ready.bounded
  let F:=Z.feasible x
  let T:=e.family.A x
  let G:=grams (e.family.G x) T.u T.k e.depth
  let d:=extraDays e.layout.J e.depth
  let end':=rootStop e.layout.f d h
  let count:=end'-t
  have jp:=fun j (h:j<e.layout.r)=>F.length h
  have at':e.day (e.layout.f h)=end':=root_date A.ready.physics.order hc le_rfl (A.ready.physics.order (Nat.lt_succ_self h)) e.depth jp
  have sc:end'<e.layout.stop:=at' ▸ live (A.ready.physics.order hc) e.depth jp
  have top:t<end':=hi
  have add:t+count=end':=Nat.add_sub_of_le top.le
  have floor:=A.anchor hc i
  rw [at',←add] at floor
  have nn(s:ℕ)(u:Fin (countRows 5 e.depth)):0≤e.family.action x s u:=F.nonneg le_rfl s u
  obtain ⟨q⟩:=A.geometry (le_refl e.depth)
  have neg(s:ℕ)(st:s<count)(u:Fin (countRows 5 e.depth))(hot:0<e.family.action x (t+s) u):
      G u (e.axis i)≤ -(1/(2*e.d^2)):=by
    have inr:t+s<end':=by omega
    have young:u.val<2*e.depth:=by
      by_contra! old
      obtain ⟨a,eq⟩:=originalRow u old
      have inactive:=(A.silent (inr.trans sc) (lo.trans (Nat.le_add_right ..)) inr a).1
      change e.family.action x (t+s) (index a e.depth)=0 at inactive
      rw [eq] at inactive;exact hot.ne' inactive
    have ne:e.axis i≠u:=by
      intro eq
      have id:=congrArg Fin.val eq
      change (index i e.depth).val=u.val at id
      rw [index_number] at id;omega
    have symmetry:G u (e.axis i)=G (e.axis i) u:=(q.dot ..).symm.trans ((real_inner_comm ..).trans (q.dot ..))
    rw [symmetry];exact uniform_angles Z x u young _ ne
  obtain ⟨j,cash⟩:=Z.amountAt x A.origin.1 (fun _ h=>A.seed_supply h) (top.trans sc)
  have paid:=cash.trans (Finset.single_le_sum (s:=Finset.univ) (f:=e.family.action x t) (fun a _=>nn t a) (Finset.mem_univ j))
  have p:10^6≤e.d:=A.ready.physics.price
  have cap:=seedPrice (by linarith only [p]:6≤e.d) A.ready.heat
  exact accumulated_guard (raw:=e.family.raw x) (d:=e.family.action x) (G:=G) (first:=t) (count:=count)
    (by positivity:0≤1/(2*e.d^2)) (fun _ _=>rfl) (fun s _=>nn (t+s)) neg floor (s:=0) (by omega)
    (cap.trans (mul_le_mul_of_nonneg_left paid (by positivity)))

lemma Run.agreement (A:Run e x) {t:ℕ} (tc:t<e.layout.stop) (i:Fin (countRows 5 e.depth)):e.family.agree x t i:=by
  by_cases young:i.val<2*e.depth
  · exact A.extra tc i young
  obtain ⟨j,rfl⟩:=originalRow i (Nat.le_of_not_gt young)
  have F:=A.ready.bounded.feasible x
  rcases root_division A.ready.physics.order (fun j (h:j<e.layout.r)=>F.length h) tc with ⟨s,sc,time⟩|⟨h,hc,lo,hi⟩
  · exact time ▸ A.nativeAgreement sc j
  · obtain ⟨none,tag⟩:=A.silent tc lo hi j
    change SeparableLogisticPairExtension.Family.Agreement _ _ (e.family.action x t (e.axis j)) _ (e.family.mark t (e.axis j))
    rw [none,tag]
    refine ⟨rfl,?_⟩
    change 1/e.H≤e.family.raw x t (e.axis j)+e.family.error x t (e.axis j)
    have guard:=A.intervalGuard hc lo hi j
    linarith only [guard,(abs_le.mp (A.smallError tc (e.axis j))).1,show 2/e.H=2*(1/e.H) by ring]
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticTrajectory (point)
open scoped RealInnerProductSpace
noncomputable section

variable {e:Five} {x:e.X}

def Five.gram (e:Five) (x:e.X):=grams (e.family.G x) (e.family.A x).u (e.family.A x).k e.depth
def Five.corrected (e:Five) (x:e.X) (t:ℕ) (i:Fin (countRows 5 e.depth)):=e.family.raw x t i+e.family.error x t i

lemma Run.run (A:Run e x) (real:ℕ→Fin (countRows 5 e.depth)→ℝ) (T:ℕ) (live:T<e.layout.stop) (init:∀i,real 0 i=0)
    (step:∀j<T,∀i,real (j+1) i=real j i+∑a,Real.sigmoid (-(e.B*real j a))*(e.gram x) a i):
    ∀j≤T,∀i,real j i=(e.corrected x) j i:=by
  apply corrected_run e.family.mark ((e.gram x)) ((e.family.raw x)) real ((e.family.action x)) T (fun i=>init i) step (fun _ _ _=>rfl)
  · intro t ht i h
    have q:=A.agreement (ht.trans live) i
    unfold Family.agree at q;rw [h] at q;exact q
  · intro t ht i b h
    have q:=A.agreement (ht.trans live) i
    unfold Family.agree at q;rw [h] at q;exact q

lemma Run.witness (A:Run e x) (t:ℕ) (tc:t<e.layout.stop):
    ∃i,1/e.d^(4+4*e.depth)≤Real.sigmoid (-(e.B*(e.corrected x) t i)):=by
  obtain ⟨i,paid⟩:=A.ready.bounded.amountAt x A.origin.1 (fun _ h=>A.seed_supply h) tc
  change 1/e.d^(4+4*e.depth)≤e.family.action x t i at paid
  refine ⟨i,?_⟩
  have qr:=A.agreement tc i
  have Z:=A.ready
  have cap:10^6≤e.d:=Z.physics.price
  have dp:1≤e.d:=by linarith only [cap]
  have pp:0<1/e.d^(4+4*e.depth):=one_div_pos.mpr (pow_pos (zero_lt_one.trans_le dp) _)
  unfold Family.agree at qr
  cases tag:e.family.mark t i with
  | none =>rw [tag] at qr;exact paid.trans_eq qr
  | some b=>
    rw [tag] at qr
    cases b
    · have no:(e.family.action x) t i=0:=qr.1
      linarith only [no,pp,paid]
    · have guard:(e.corrected x) t i≤ -(1/e.H):=qr.2
      have non:(e.corrected x) t i≤0:=guard.trans (neg_nonpos.mpr (one_div_pos.mpr ((by have h:4≤e.H:=Z.bounded.Hpos;linarith only [h]:0<e.H))).le)
      have above:Real.sigmoid 0≤Real.sigmoid (-(e.B*(e.corrected x) t i)):=
        Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos Z.seed.posB.le non))
      have half:1/e.d^(4+4*e.depth)≤1/2:=one_div_le_one_div_of_le (by norm_num)
        ((show 2≤e.d by linarith only [cap]).trans (by simpa using pow_le_pow_right₀ dp (show 1≤4+4*e.depth by omega)))
      exact half.trans (by simpa [one_div] using above)

section
variable {base:Five} {l:ℕ}
def Five.levels (base:Five) (l:ℕ):Five:={base with depth:=l+1}
variable {y:(base.levels l).X}
lemma missDepth (A:Run (base.levels l) y) {p:Params} (hn:(p.n:ℕ)=countRows 5 (base.levels l).depth) {g:ℝ}
    (gp:0<g) (rp:0<p.R) (actual:p.R*g=p.γ) (fee:(base.levels l).priceAt (base.levels l).depth*g^2=1) (gap:(p.n:ℝ)*p.ε<1/(base.levels l).d^(4+4*(base.levels l).depth))
    (T:ℕ) (live:T<(base.levels l).layout.stop):
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val ((base.levels l).B*(p.n:ℝ)/p.R^2))^[t] 0):=by
  obtain ⟨r₀,valid,dot⟩:=A.physical (show l<(base.levels l).depth by change l<l+1;omega) hn gp rp actual fee
  let D₀:=SeparableLogisticPairExtension.data hn r₀
  let idx:=SeparableLogisticPairExtension.index hn
  let ξ(i:Fin p.n):=embed hn (r₀ (idx.symm i))
  let z (j:ℕ) (i:Fin (countRows 5 l+2)):=⟪point ξ (base.levels l).B j,ξ (idx i)⟫
  have prod(i a:Fin (countRows 5 l+2)):⟪ξ (idx a),ξ (idx i)⟫=((base.levels l).gram y) a i:=by
    change ⟪(embed hn) (r₀ (idx.symm (idx a))), (embed hn) (r₀ (idx.symm (idx i)))⟫=_
    rw [idx.symm_apply_apply,idx.symm_apply_apply];exact ((embed hn).inner_map_map (r₀ a) (r₀ i)).trans (dot a i)
  have recurrence (j:ℕ) (_:j<T) (i:Fin (countRows 5 l+2)):
      z (j+1) i=z j i+∑a,Real.sigmoid (-((base.levels l).B*z j a))*((base.levels l).gram y) a i:=by
    simp only [z,point,inner_add_left,sum_inner,real_inner_smul_left]
    rw [←idx.sum_comp (fun a=>Real.sigmoid (-((base.levels l).B*⟪point ξ (base.levels l).B j,ξ a⟫))*⟪ξ a,ξ (idx i)⟫)]
    simp only [prod]
  have re:=A.run z T live (fun i=>by simp [z,point]) recurrence
  have norm(i:Fin p.n):signed D₀ i=p.R • ξ i:=signed_data hn r₀ i
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have raw (j:ℕ) (jt:j≤T):p.ε<loss D₀ ((step D₀ ((base.levels l).B*(p.n:ℝ)/p.R^2))^[j] 0):=by
    obtain ⟨i,hi⟩:=A.witness j (jt.trans_lt live)
    rw [←re j jt i] at hi
    have lo:=SeparableLogisticActiveData.row_loss D₀ (((base.levels l).B/p.R) • point ξ (base.levels l).B j) (idx i)
    rw [SeparableLogisticNormalization.score_scaled D₀ ξ rp.ne' norm (base.levels l).B] at lo
    rw [SeparableLogisticNormalization.path_scaled D₀ ξ rp.ne' norm]
    change Real.sigmoid (-((base.levels l).B*z j i))/(p.n:ℝ)≤_ at lo
    exact ((lt_div_iff₀ np).mpr (by linarith only [hi,gap,show p.ε*(p.n:ℝ)=(p.n:ℝ)*p.ε by ring])).trans_le lo
  refine ⟨⟨D₀,valid⟩,fun t ht=>?_⟩
  change p.ε<loss D₀ ((stoppedStep D₀ _)^[t] 0)
  rw [stopped_of_miss D₀ _ t (fun j hj=>raw j (by omega))]
  exact raw t ht


end
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

import LongTails.Proofs.SeparableLogisticPositiveSupport.Trace
import LongTails.Proofs.SeparableLogisticPositiveSupport.Volume

open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]{m k:ℕ}
lemma geometry (x:Fin m → E)(li:LinearIndependent ℝ x)(unit:∀i,‖x i‖=1)
    (off:∀i j,i≠j → ⟪x i,x j⟫ ≤ 0)(b z:Fin k → E){t R:ℝ}(tp:0 < t)
    (zu:∀j,‖z j‖ ≤ 1)(good:∀j i,⟪z j,x i⟫=0)(bad:∀s r,⟪z s,b r⟫=if s=r then t else 0)
    (rad:∀j,‖b j‖ ≤ R)(cross:∀j i,⟪x i,b j⟫ ≤ 0)
    (a:ℕ → Fin m → ℝ)(vbad:ℕ → Fin k → ℝ)(pos:∀u i,0 ≤ a u i)(bn:∀u j,0 ≤ vbad u j)
    (quiet:∀u i,u ≤ i.val → a u i=0)
    (read:Fin m → ℝ)(rp:∀i,0 < read i)
    (P:ℕ → E)(rep:∀u,P u=(∑j,a u j • x j)+(∑j,vbad u j • b j))
    (active:∀u i,i.val < u → ⟪x i,P u⟫=read i)(P0:P 0=0)
    (pot:ℕ → ℝ)(work:∀s v,s ≤ v → ‖P v-P s‖^2 ≤ pot v-pot s)
    {l:ℕ}{C W:ℝ}(depth:m ≤ 2^l)(cap:pot (2^l)-pot 0 ≤ C)
    (wp:0 < W)(budget:(3+2*((l:ℝ)+1)^2)*C ≤ (m:ℝ)*W^2):
    ∏i,a (i.val+1) i ≤ (exp 3*W)^m*(R/t)^(2*k):=by
  classical
  let full:=Fin.append b x
  let e:=gramSchmidtNormed ℝ x
  let v:=fun i:Fin m=>gramSchmidtNormed ℝ full (Fin.natAdd k i)
  let d:=fun i=>‖gramSchmidt ℝ x i‖
  let f:=fun i:Fin m=>‖gramSchmidt ℝ full (Fin.natAdd k i)‖
  have ir:=taggedIndependent x li b z tp good bad
  obtain ⟨ifl,_⟩:=reorder x b ir
  have vol:=tagVolume x li b z tp zu good bad rad
  have fp(i):0 < f i:=(vol.1 i).1
  have dp(i):0 < d i:=norm_pos_iff.mpr (gramSchmidt_ne_zero _ li)
  have inflate(i):1 ≤ (d i/f i)^2:=one_le_pow₀ ((one_le_div (fp i)).mpr (vol.1 i).2)
  let U:=P m
  let V:=fun u=>U-∑j,vbad u j • b j
  have mar u i:read i ≤ ⟪x i,V u⟫:=by
    dsimp only [V,U];rw [inner_sub_right,active m i i.isLt,inner_sum]
    have neg:∑j,⟪x i,vbad u j • b j⟫ ≤ 0:=Finset.sum_nonpos fun j _=>by
      rw [real_inner_smul_right];exact mul_nonpos_of_nonneg_of_nonpos (bn _ _) (cross _ _)
    linarith only [neg]
  have wpick(i:Fin m)(u:ℕ):0 < ⟪e i,V u⟫:=by
    have ge:=LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.normalizedCone x off i (V u-(read i/2) • x i) (fun j ji=>by
      rw [inner_sub_left,real_inner_smul_left,real_inner_comm (x j)]
      by_cases eq:j=i
      · subst j;rw [real_inner_self_eq_norm_sq,unit];nlinarith only [mar u i,rp i]
      · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by linarith only [rp i]) (off _ _ (Ne.symm eq))).trans ((rp j).le.trans (mar u j))))
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm (gramSchmidtNormed ℝ x i) (x i),LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.diagonal x li i,real_inner_comm (gramSchmidtNormed ℝ x i) (V u)] at ge
    change 0 < ⟪gramSchmidtNormed ℝ x i,V u⟫
    nlinarith only [ge,mul_pos (rp i) (dp i)]
  choose date mem highest using fun i:Fin m=>(Finset.range (i.val+2)).exists_max_image (fun u=>⟪e i,V u⟫) (by simp)
  have selected i:date i ≤ i.val+1:=by have a:=Finset.mem_range.mp (mem i);omega
  have top i u (h:u ≤ i.val+1):⟪e i,V u⟫ ≤ ⟪e i,V (date i)⟫:=highest i u (Finset.mem_range.mpr (by omega))
  have prev(i:Fin m)(u:ℕ)(h:u ≤ i.val):⟪e i,V u⟫=⟪e i,U-P u⟫:=by
    rw [rep];simp only [V,inner_sub_right,inner_add_right]
    have drop:⟪e i,∑j,a u j • x j⟫=0:=by
      rw [inner_sum];apply Finset.sum_eq_zero;intro j _
      rw [real_inner_smul_right];by_cases prior:j < i
      · dsimp only [e,gramSchmidtNormed];rw [real_inner_smul_left,gramSchmidt_inv_triangular ℝ x prior,mul_zero,mul_zero]
      · rw [quiet _ _ (h.trans (le_of_not_gt prior)),zero_mul]
    rw [drop,zero_add]
  have atEntry (i:Fin m):⟪e i,V (i.val+1)⟫=a (i.val+1) i*d i:=by
    have eqRead(j:Fin m)(ji:j ≤ i):⟪x j,U⟫=⟪x j,P (i.val+1)⟫:=by
      dsimp only [U];rw [active m j j.isLt,active _ j (Nat.lt_succ_of_le ji)]
    have same:⟪e i,U⟫=⟪e i,P (i.val+1)⟫:=by
      have eq(k:Fin m)(ki:k ≤ i):⟪U-P (i.val+1),x k⟫=0:=by rw [inner_sub_left,real_inner_comm (x k) U,real_inner_comm (x k) (P (i.val+1)),eqRead _ ki,sub_self]
      have ne:=LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.normalizedCone x off i (U-P (i.val+1)) (fun j ji=>(eq j ji).ge)
      have rev:=LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.normalizedCone x off i (-(U-P (i.val+1))) (fun j ji=>by rw [inner_neg_left,eq j ji,neg_zero])
      rw [inner_neg_left,inner_sub_left] at rev
      rw [inner_sub_left,real_inner_comm (gramSchmidtNormed ℝ x i) U,real_inner_comm (gramSchmidtNormed ℝ x i) (P (i.val+1))] at ne
      rw [real_inner_comm (gramSchmidtNormed ℝ x i) U,real_inner_comm (gramSchmidtNormed ℝ x i) (P (i.val+1))] at rev
      change ⟪gramSchmidtNormed ℝ x i,U⟫=⟪gramSchmidtNormed ℝ x i,P (i.val+1)⟫;linarith
    have onlyX:⟪e i,∑j,a (i.val+1) j • x j⟫=a (i.val+1) i*d i:=by
      rw [inner_sum,Finset.sum_eq_single i,real_inner_smul_right,LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.diagonal x li i]
      · intro j _ ne;rw [real_inner_smul_right];rcases lt_or_gt_of_ne ne with old|later
        · dsimp only [e,gramSchmidtNormed];rw [real_inner_smul_left,gramSchmidt_inv_triangular ℝ x old,mul_zero,mul_zero]
        · rw [quiet _ _ later,zero_mul]
      · simp
    dsimp only [V];rw [inner_sub_right,same,rep,inner_add_right,onlyX,add_sub_cancel_right]
  have oldFrame (i:Fin m)(j:Fin m)(h:j < i):⟪v i,x j⟫=0:=by
    have ord:Fin.natAdd k j < Fin.natAdd k i:=by rw [Fin.natAdd_lt_natAdd_iff];exact h
    have none:=gramSchmidt_inv_triangular ℝ full ord
    dsimp only [v,gramSchmidtNormed];rw [real_inner_smul_left];simp only [full,Fin.append_right] at none;rw [none,mul_zero]
  have allBad(i:Fin m)(j:Fin k):⟪v i,b j⟫=0:=by
    have ord:j.castAdd m < Fin.natAdd k i:=by change j.val < k+i.val;omega
    have none:=gramSchmidt_inv_triangular ℝ full ord
    dsimp only [v,gramSchmidtNormed];rw [real_inner_smul_left];simp only [full,Fin.append_left] at none;rw [none,mul_zero]
  have row(i:Fin m)(u:ℕ)(h:u ≤ i.val+1):⟪v i,P u⟫=a u i*f i:=by
    rw [rep,inner_add_right,inner_sum,inner_sum];simp only [real_inner_smul_right,allBad,mul_zero,Finset.sum_const_zero,add_zero]
    have hit:=LongTails.Proofs.SeparableLogisticObtuseRates.CancellationProduct.diagonal full ifl (Fin.natAdd k i)
    change ⟪v i,full (Fin.natAdd k i)⟫=f i at hit;dsimp only [full] at hit;rw [Fin.append_right] at hit
    rw [Finset.sum_eq_single i,hit]
    · intro j _ ne;rcases lt_or_gt_of_ne ne with old|later
      · rw [oldFrame i j old,mul_zero]
      · rw [quiet u j (h.trans later),zero_mul]
    · simp
  have imp(i:Fin m):a (i.val+1) i*f i ≤ ‖P (i.val+1)-P i.val‖:=by
    have r:=real_inner_le_norm (v i) (P (i.val+1)-P i.val)
    rw [gramSchmidtNormed_unit_length _ ifl,one_mul,inner_sub_right,row _ _ le_rfl,row _ _ (Nat.le_succ _),quiet _ _ le_rfl,zero_mul,sub_zero] at r
    exact r
  have cU:‖U‖^2 ≤ C:=by
    have ec:=work 0 m (Nat.zero_le _);rw [P0,sub_zero] at ec
    have mc:=work m (2^l) depth;linarith only [ec,cap,mc,sq_nonneg (‖P (2^l)-P m‖)]
  have E0:0 ≤ pot (2^l)-pot m:=(sq_nonneg _).trans (work m _ depth)
  have sums:(∑i:Fin m,(pot (i.val+1)-pot i.val)) ≤ C:=by
    rw [Fin.sum_univ_eq_sum_range (fun j=>pot (j+1)-pot j)];rw [Finset.sum_range_sub]
    linarith only [cap,E0]
  apply (retrospective x li unit off V (fun u i=>(rp i).le.trans (mar u i)) P P0 U pot C l work cap cU
    (fun i=>i.val+1) (fun _ _ h=>Nat.succ_le_succ h) date selected (fun i=>i.isLt.trans_le depth) top (fun i=>wpick i _)
    (fun i old=>prev i _ (Nat.le_of_lt_succ old))
    (fun i=>(d i/f i)^2) (fun i=>pot (i.val+1)-pot i.val) inflate (fun i hit=>by
      rw [hit,atEntry]
      have sq:=pow_le_pow_left₀ (mul_nonneg (pos _ _) (fp i).le) (imp i) 2
      have eq:(a (i.val+1) i*d i)^2/(d i/f i)^2=(a (i.val+1) i*f i)^2:=by field_simp [(dp i).ne',(fp i).ne']
      rw [eq];exact sq.trans (work _ _ (Nat.le_succ _)))
    (fun i=>(sq_nonneg _).trans (work i.val _ (Nat.le_succ _))) sums (fun i=>a (i.val+1) i) (fun i=>pos _ i)
    (fun i=>by rw [←atEntry i];exact top i _ le_rfl) wp budget).trans
  exact mul_le_mul_of_nonneg_left vol.2 (pow_nonneg (mul_nonneg (exp_pos _).le wp.le) _)
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real Matrix InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq I] [Fintype I] {m k:ℕ}
lemma weightsOnWord (X:I → E) (e:Fin m ⊕ Fin k ≃ I) (u:E)(un:‖u‖ ≤ 1)
    (G:ℕ → Finset I)(inc:Monotone G)(first:G 0=∅)
    (word:∀i t,e (.inl i)∈G t ↔ i.val < t)
    (a:Finset I → I → ℝ){C g W R γ:ℝ} (D:∀F,Dual X C F (a F))
    (gp:0 < g)(wp:0 < W)(γp:0 < γ)(sep:∀i,g ≤ ⟪u,X (e (.inl i))⟫)
    (rad:∀i,‖X (e (.inl i))‖ ≤ 1)(br:∀s,‖X (e (.inr s))‖ ≤ R)
    (off:∀i j,j≠e (.inl i) → ⟪X j,X (e (.inl i))⟫ ≤ 0)
    (z:Fin k → E)(zu:∀s,‖z s‖ ≤ 1)(zero:∀s i,⟪z s,X (e (.inl i))⟫=0)
    (own:∀s r,⟪z s,X (e (.inr r))⟫=if s=r then γ else 0)
    (l:ℕ)(depth:m ≤ 2^l)(tune:(3+2*((l:ℝ)+1)^2)*C ≤ (m:ℝ)*W^2):
    ∏i:Fin m,(a (G (i.val+1)) (e (.inl i))*‖X (e (.inl i))‖^2)
       ≤ (exp 3*W)^m*(R/γ)^(2*k):=by
  classical
  let x:=fun i:Fin m=>X (e (.inl i))
  let b:=fun s:Fin k=>X (e (.inr s))
  let h:=fun i=>‖x i‖
  let y:=fun i=>(h i)⁻¹ • x i
  have hp i:0 < h i:=gp.trans_le ((sep i).trans ((real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) un)))
  have unit i:‖y i‖=1:=by simp [y,h,norm_smul,(hp i).ne']
  have rid i:h i • y i=x i:=by simp [y,smul_smul,(hp i).ne']
  have margin i:g ≤ ⟪u,y i⟫:=by
    dsimp only [y];rw [real_inner_smul_right,←div_eq_inv_mul,le_div_iff₀ (hp i)]
    exact (mul_le_of_le_one_right gp.le (rad i)).trans (sep i)
  have non i j (ne:i≠j):⟪y i,y j⟫ ≤ 0:=by
    dsimp only [y];rw [real_inner_smul_left,real_inner_smul_right]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hp i)).le
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hp j)).le (off j _ (fun eq=>ne (Sum.inl.inj (e.injective eq))))
  have pd:=LongTails.Proofs.SeparableLogisticMarked.ObtuseClock.definite (gram ℝ y) (isHermitian_gram ..)
    non g gp (LongTails.Proofs.SeparableLogisticMarked.ObtuseClock.marginEnergy y u un g gp.le margin)
  let α:=fun t i=>a (G t) (e (.inl i))*h i
  let β:=fun t s=>a (G t) (e (.inr s))
  let P:=fun t=>Simplex.mix X (a (G t))
  have rep t:P t=(∑i,α t i • y i)+(∑s,β t s • b s):=by
    change (∑j,a (G t) j • X j)=_
    rw [←e.sum_comp (fun j=>a (G t) j • X j),Fintype.sum_sum_type]
    simp only [α,β,mul_smul,rid,x,b]
  have init:P 0=0:=by
    have az j:a (G 0) j=0:=(D _).zero j (by simp [first])
    simp [P,Simplex.mix,az]
  have exactRead t i (it:i.val < t):⟪y i,P t⟫=(h i)⁻¹:=by
    have hot:=forcing X (D _) ((word i t).2 it) (fun j ne=>by rw [real_inner_comm];exact off i j ne)
    dsimp only [y];rw [real_inner_smul_left]
    rw [show ⟪x i,P t⟫=∑j,a (G t) j*⟪X (e (.inl i)),X j⟫ from Simplex.rowread X _ _]
    rw [(D _).paid _ hot.2,mul_one]
  let pot:=fun t=>∑i,a (G t) i
  have cap:pot (2^l)-pot 0 ≤ C:=sub_le_iff_le_add.mpr (((D _).cap).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>(D _).nn i))))
  have canon:=geometry y (linearIndependent_of_posDef_gram pd) unit non b z γp zu
    (fun s i=>by dsimp only [y,x];rw [real_inner_smul_right,zero,mul_zero]) own br
    (fun s i=>by dsimp only [y];rw [real_inner_smul_left,real_inner_comm]
                 exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hp i)).le (off i _
                   (fun eq=>by cases e.injective eq)))
    α β (fun t i=>mul_nonneg ((D _).nn _) (hp i).le) (fun t s=>(D _).nn _)
    (fun t i invis=>by dsimp only [α];rw [(D _).zero _ (fun mem=>invis.not_gt ((word i t).1 mem)),zero_mul])
    (fun i=>(h i)⁻¹) (fun i=>inv_pos.mpr (hp i)) P rep exactRead init pot
    (fun s t st=>dualNested X (D _) (D _) (inc st)) depth cap wp tune
  exact (Finset.prod_le_prod₀ (fun i _=>mul_nonneg ((D _).nn _) (sq_nonneg _)) (fun i _=>mul_le_mul_of_nonneg_left
      (show ‖X (e (.inl i))‖^2 ≤ h i by rw [sq];exact mul_le_of_le_one_right (norm_nonneg _) (rad i)) ((D _).nn _))).trans canon
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E I:Type*} [NormedAddCommGroup E][InnerProductSpace ℝ E][DecidableEq I][Fintype I]{m k:ℕ}
lemma actualGeometry (x:I → E) (B:Finset I)(e:Fin m ⊕ Fin k ≃ I)(u:E)(un:‖u‖ ≤ 1)
    (outside:∀i,e (.inl i)∉B)(inside:∀s,e (.inr s)∈B)
    (G:ℕ → Finset I)(inc:Monotone G)(first:G 0=∅)(word:∀i t,e (.inl i)∈G t ↔ i.val < t)
    {g W:ℝ}(gp:0 < g)(gu:g ≤ 1)(wp:0 < W)(sep:∀i,g ≤ ⟪u,x i⟫)(rad:∀i,‖x i‖ ≤ 1)
    (off:∀i,i∉B → ∀j,j≠i → ⟪x j,x i⟫ ≤ 0)
    (a:Finset I → I → ℝ)(audit:∀F,Dual (tagged x B (g/2)) (1/g^2) F (a F))
    (l:ℕ)(depth:m ≤ 2^l)(tune:(3+2*((l:ℝ)+1)^2)*(1/g^2) ≤ (m:ℝ)*W^2):
    ∏i:Fin m,(a (G (i.val+1)) (e (.inl i))*‖x (e (.inl i))‖^2)
       ≤ (exp 3*W)^m*(4/g)^(2*k):=by
  let X:=tagged x B (g/2)
  let H:=fun (v:E)=> (WithLp.toLp 2 (v,(0:EuclideanSpace ℝ I)))
  let z:=fun j:Fin k=>(WithLp.toLp 2 ((0:E),EuclideanSpace.single (e (.inr j)) (1:ℝ)))
  have norm(v:E):‖H v‖=‖v‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq];simp [H]
  have id(i):X (e (.inl i))=H (x (e (.inl i))):=by simp [X,H,tagged,outside i]
  have zn(s):‖z s‖ ≤ 1:=by
    have eq:‖z s‖^2=1:=by rw [←real_inner_self_eq_norm_sq];change ⟪(0:E),0⟫+_=_;simp [z]
    nlinarith only [eq]
  have br(s):‖X (e (.inr s))‖ ≤ 2:=by
    have eq:=tagged_read x B (g/2) (e (.inr s)) (e (.inr s))
    simp only [real_inner_self_eq_norm_sq,eq_self,inside s,and_self,ite_true] at eq
    change ‖tagged x B (g/2) (e (.inr s))‖ ≤ 2
    nlinarith only [eq,sq_le_sq₀ (norm_nonneg _) zero_le_one |>.mpr (rad (e (.inr s))),sq_le_sq₀ gp.le zero_le_one |>.mpr gu]
  have neg(i)(j:I)(ne:j≠e (.inl i)):⟪X j,X (e (.inl i))⟫ ≤ 0:=by
    rw [tagged_read,ite_eq_right (fun h=>ne h.1),add_zero];exact off _ (outside i) _ ne
  have cross(s i):⟪z s,X (e (.inl i))⟫=0:=by rw [id i];simp [z,H]
  have diag(s r):⟪z s,X (e (.inr r))⟫=if s=r then g/2 else 0:=by
    change ⟪(0:E),x _⟫+⟪EuclideanSpace.single _ (1:ℝ),if _ then EuclideanSpace.single _ (g/2) else 0⟫=_
    simp [inside r,EuclideanSpace.inner_single_left,PiLp.single_apply]
  have take:=weightsOnWord X e (H u) ((norm u).trans_le un) G inc first word a audit gp wp
    (show 0 < g/2 by positivity) (fun i=>by rw [id];simpa [H] using sep (e (.inl i)))
    (fun i=>by rw [id,norm];exact rad _) br neg z zn cross diag l depth tune
  simp only [id,norm] at take
  convert take using 2
  ring
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

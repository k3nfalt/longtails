import LongTails.Proofs.SeparableLogisticPositiveSupport.Geometry
import LongTails.Proofs.SeparableLogisticObtuseRates.Order

open Real InnerProductSpace
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticObtuseRates
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E I:Type*} [NormedAddCommGroup E][InnerProductSpace ℝ E][DecidableEq I][Fintype I]{n:ℕ}
lemma orderedTariffs (x:I → E)(B:Finset I)(u:E)(un:‖u‖ ≤ 1)
    {g W:ℝ}(gp:0 < g)(gu:g ≤ 1)(wp:0 < W)(sep:∀i,g ≤ ⟪u,x i⟫)(rad:∀i,‖x i‖ ≤ 1)
    (off:∀i,i∉B → ∀j,j≠i → ⟪x j,x i⟫ ≤ 0)
    (a:Finset I → I → ℝ)(audit:∀F,Dual (tagged x B (g/2)) (1/g^2) F (a F))
    (p:Fin n ≃ I)(l:ℕ)(depth:n-B.card ≤ 2^l)
    (tune:(3+2*((l:ℝ)+1)^2)*(1/g^2) ≤ ((n-B.card:ℕ):ℝ)*W^2):
    ∏i,supportFee x B (fun F j=>2*a F j) (FaceWords.pre p i) (p i)
       ≤ (2*exp 3*W)^(n-B.card)*(4/g)^(2*B.card)*(2*(B.card+1:ℝ)/g^2)^B.card:=by
  classical
  let K:=B.map p.symm.toEmbedding
  let H:=Kᶜ
  let k:=B.card
  let m:=n-B.card
  have kc:K.card=k:=Finset.card_map ..
  have hc:H.card=m:=by simp [H,Finset.card_compl,kc,m,k]
  let b:=K.orderIsoOfFin kc
  let h:=H.orderIsoOfFin hc
  let v:Fin m ⊕ Fin k → Fin n:=Sum.elim (fun i=>(h i).val) (fun s=>(b s).val)
  have hm(i:Fin m):(h i).val∉K:=Finset.mem_compl.mp (h i).property
  have bm(s:Fin k):(b s).val∈K:=(b s).property
  have vinj:Function.Injective v:=by
    rintro (i|s) (j|r) hit
    · exact congrArg Sum.inl (h.injective (Subtype.ext hit))
    · change (h i).val=(b r).val at hit;exact False.elim (hm i (hit.symm ▸ bm r))
    · change (b s).val=(h j).val at hit;exact False.elim (hm j (hit ▸ bm s))
    · exact congrArg Sum.inr (b.injective (Subtype.ext hit))
  have sur:Function.Surjective v:=by
    intro j;by_cases bmem:j∈K
    · exact ⟨.inr (b.symm ⟨j,bmem⟩),congrArg Subtype.val (b.apply_symm_apply _)⟩
    · exact ⟨.inl (h.symm ⟨j,Finset.mem_compl.mpr bmem⟩),congrArg Subtype.val (h.apply_symm_apply _)⟩
  let v':=Equiv.ofBijective v ⟨vinj,sur⟩
  let e:=v'.trans p
  have out(i:Fin m):e (.inl i)∉B:=by
    intro mem;apply hm i;exact Finset.mem_map.mpr ⟨_,mem,p.symm_apply_apply _⟩
  have ins(s:Fin k):e (.inr s)∈B:=by
    obtain ⟨j,mem,eq⟩:=Finset.mem_map.mp (bm s)
    change p (b s).val∈B;rw [←eq];exact (p.apply_symm_apply j).symm ▸ mem
  let G:ℕ → Finset I:=fun t=>Finset.univ.filter (fun j=>∃i:Fin m,i.val < t ∧ p.symm j ≤ (h i).val)
  have mem(t:ℕ)(j:I):j∈G t ↔ ∃i:Fin m, i.val < t ∧ p.symm j ≤ (h i).val:=by simp [G]
  have inc:Monotone G:=by intro s t st j js;obtain ⟨i,old,bound⟩:=(mem _ _).mp js;exact (mem _ _).mpr ⟨i,old.trans_le st,bound⟩
  have first:G 0=∅:=by simp [G]
  have word(i:Fin m)(t):e (.inl i)∈G t ↔ i.val < t:=by
    rw [mem];change (∃j:Fin m,j.val < t ∧ p.symm (p (h i).val) ≤ (h j).val) ↔ _;rw [p.symm_apply_apply]
    constructor
    · rintro ⟨j,hj,order⟩;exact lt_of_le_of_lt (h.le_iff_le.mp (show h i ≤ h j from order)) hj
    · exact fun hi=>⟨i,hi,le_rfl⟩
  have canon:=actualGeometry x B e u un out ins G inc first word gp gu wp sep rad off a audit l depth tune
  have coincide(i:Fin m):G (i.val+1)=FaceWords.pre p (h i).val:=by
    ext j;rw [mem];simp only [FaceWords.pre,Finset.mem_image,Finset.mem_Iic]
    constructor
    · rintro ⟨z,zi,js⟩;exact ⟨p.symm j,js.trans (h.monotone (Nat.le_of_lt_succ zi)),p.apply_symm_apply _⟩
    · rintro ⟨j,order,rfl⟩;exact ⟨i,Nat.lt_succ_self _,by simpa only [p.symm_apply_apply] using order⟩
  let f:=fun j=>supportFee x B (fun F i=>2*a F i) (FaceWords.pre p j) (p j)
  have normalized (i:Fin m):f (v (.inl i))=2*(a (G (i.val+1)) (e (.inl i))*‖x (e (.inl i))‖^2):=by
    have quiet(j:I)(ne:j≠e (.inl i)):⟪tagged x B (g/2) (e (.inl i)),tagged x B (g/2) j⟫ ≤ 0:=by
      rw [tagged_read,ite_eq_right (fun eq=>out i eq.2),add_zero,real_inner_comm];exact off _ (out i) _ ne
    have on:=forcing (tagged x B (g/2)) (audit _) ((word i _).mpr (Nat.lt_succ_self _)) quiet
    have raw:‖tagged x B (g/2) (e (.inl i))‖^2=‖x (e (.inl i))‖^2:=by
      rw [←real_inner_self_eq_norm_sq,tagged_read,ite_eq_right (fun eq=>out i eq.2),add_zero,real_inner_self_eq_norm_sq]
    rw [raw] at on
    change max 1 (if e (.inl i)∈B then _ else 2*a (FaceWords.pre p (h i).val) _*_) =_
    rw [ite_eq_right (out i),←coincide,mul_assoc]
    change max 1 (2*(a (G (i.val+1)) (e (.inl i))*‖x (e (.inl i))‖^2))=_
    apply max_eq_right
    change 1 ≤ a (G (i.val+1)) (e (.inl i))*‖x (e (.inl i))‖^2 ∧ _ at on
    linarith only [on.1]
  have C1:1 ≤ 1/g^2:=(one_le_div (sq_pos_of_pos gp)).mpr (pow_le_one₀ gp.le gu)
  have limit(s:Fin k): f (v (.inr s)) ≤ 2*(B.card+1:ℝ)/g^2:=by
    have cert:=audit (FaceWords.pre p (v (.inr s)))
    have cap: a (FaceWords.pre p (v (.inr s))) (e (.inr s)) ≤ 1/g^2:=(Finset.single_le_sum (fun j _=>cert.nn j) (Finset.mem_univ _)).trans cert.cap
    change max 1 (if e (.inr s)∈B then _ else _) ≤ _
    rw [ite_eq_left (ins s)];apply max_le
    · rw [show 2*(B.card+1:ℝ)/g^2= (2*((B.card:ℝ)+1))*(1/g^2) by ring]
      exact one_le_mul_of_one_le_of_one_le (by linarith only [Nat.cast_nonneg (α:=ℝ) B.card]) C1
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap (by norm_num :0 ≤ (2:ℝ))) (by positivity :0 ≤ (B.card:ℝ)+1)).trans_eq (by ring)
  change ∏j,f j ≤ _
  rw [←v'.prod_comp f,Fintype.prod_sum_type]
  change (∏i:Fin m,f (v (.inl i)))*(∏s:Fin k,f (v (.inr s))) ≤ _
  simp_rw [normalized];rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have assist:(∏s:Fin k,f (v (.inr s))) ≤ (2*(B.card+1:ℝ)/g^2)^k:=by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun s=>f (v (.inr s))) (fun s _=>zero_le_one.trans (le_max_left ..)) (fun s _=>limit s)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left canon (by positivity :0 ≤ (2:ℝ)^m)) assist (Finset.prod_nonneg fun s _=>zero_le_one.trans (le_max_left ..)) (by positivity)).trans_eq
  change 2^m*((exp 3*W)^m*(4/g)^(2*k))*(2*(B.card+1:ℝ)/g^2)^k=(2*exp 3*W)^m*(4/g)^(2*k)*(2*(B.card+1:ℝ)/g^2)^k
  rw [mul_assoc 2 (exp 3) W,mul_pow];ring
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

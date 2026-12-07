import LongTails.Proofs.SeparableLogisticIntervals.Horizon

open LongTails.Proofs.SeparableLogisticIntervals
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticSignedInteraction.Moments
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
lemma weak (u:E)(v:ℕ→E)(M q:ℕ→ℝ)(k:ℕ){g b:ℝ}(gp:0<g)(un:‖u‖≤1)(b1:1≤b)
    (pos:∀i<k,0<M i)(sep:∀i<k,g*M i≤⟪u,v i⟫)
    (diag:∀i<k,q i^2*‖v i‖^2≤(M i)^2)(qn:∀i<k,1≤q i)
    (cross:∀i j,i<j→j<k→⟪v i,v j⟫≤2*(M j)^2)
    (shrink:∀i,i+1<k→2*q i*M (i+1)≤M i):
    let A:=(Finset.range k).filter (fun i=>b≤q i)
    g^2*b^2*(A.card:ℝ)≤10:=by
  intro A
  let h:=(A.card+1)/2
  let sel (j:ℕ):ℕ:=if hj:j<A.card then A.orderEmbOfFin rfl ⟨j,hj⟩ else 0
  have choice j (hj:j<A.card):sel j∈A:=by dsimp only [sel];rw [dite_eq_left hj];exact Finset.orderEmbOfFin_mem ..
  have ord j t (jt:j<t)(tc:t<A.card):sel j<sel t:=by
    dsimp only [sel];rw [dite_eq_left (jt.trans tc),dite_eq_left tc]
    exact (A.orderEmbOfFin rfl).strictMono jt
  have shorter {j i:ℕ}(ji:j≤ i)(ik:i<k):M i≤M j:=by
    induction i,ji using Nat.le_induction with
    | base=>rfl
    | succ t jt ih=>
      have shr:=shrink t ik
      have qt:=qn t (by omega)
      have add:=mul_le_mul_of_nonneg_right qt (pos _ ik).le
      have next:M (t+1)≤M t:=by nlinarith only [shr,add,(pos _ ik).le]
      exact next.trans (ih (by omega))
  have weighted {j t:ℕ}(jm:j∈A)(jt:j<t)(tk:t<k):2*b*M t≤M j:=by
    obtain ⟨jk,qb⟩:=Finset.mem_filter.mp jm
    have sh:=shrink j (by omega)
    have mon:=shorter jt tk
    have h0:0≤q j:=(zero_le_one.trans b1).trans qb
    nlinarith only [sh,mul_le_mul_of_nonneg_left mon h0,mul_le_mul_of_nonneg_right qb (pos t tk).le]
  let a (j:ℕ):=sel (2*j)
  have ia j (hj:j<h):a j∈A:=choice _ (by dsimp only [h] at hj;omega)
  have ak j (hj:j<h):a j<k:=Finset.mem_range.mp (Finset.mem_filter.mp (ia j hj)).1
  have ab j (hj:j<h):b≤q (a j):=(Finset.mem_filter.mp (ia j hj)).2
  have bo:0≤b:=zero_le_one.trans b1
  have tr:=sumPrice u (fun j=>v (a j)) (fun j=>M (a j)) (fun _=>b^2) h gp un
    (fun j hj=>pos _ (ak j hj)) (fun _ _=>one_le_pow₀ b1)
    (fun j hj=>(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bo (ab j hj) 2) (sq_nonneg ‖v (a j)‖)).trans (diag _ (ak j hj)))
    (fun j hj=>sep _ (ak j hj)) (fun j t jt th=>cross _ _ (ord _ _ (by omega) (by dsimp only [h] at th;omega)) (ak t th)) (fun j jh=>by
      have jc:2*(j+1)<A.card:=by dsimp only [h] at jh;omega
      let mid:=sel (2*j+1)
      have item:mid∈A:=choice _ (by omega)
      have mk:mid<k:=Finset.mem_range.mp (Finset.mem_filter.mp item).1
      have u:=weighted (ia j (by omega)) (ord _ _ (by omega : 2*j<2*j+1) (by omega)) mk
      have w:=weighted item (ord (2*j+1) (2*(j+1)) (by omega) jc) (ak _ jh)
      change 2*b*M mid≤M (a j) at u
      change 2*b*M (a (j+1))≤M mid at w
      nlinarith only [u,mul_le_mul_of_nonneg_left w bo,mul_nonneg (sq_nonneg b) (pos _ (ak _ jh)).le])
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at tr
  have card:(A.card:ℝ)≤2*(h:ℝ):=by exact_mod_cast (show A.card≤2*h by dsimp only [h];omega)
  nlinarith only [tr,mul_le_mul_of_nonneg_left card (mul_nonneg (sq_nonneg g) (sq_nonneg b))]
end
end LongTails.Proofs.SeparableLogisticSignedInteraction.Moments

open scoped Real
namespace LongTails.Proofs.SeparableLogisticSignedInteraction.Moments
noncomputable section
def har (k:ℕ):ℝ:=∑j∈Finset.range k,1/((j:ℝ)+1)
lemma logHar {k:ℕ}(kp:0<k):har k≤1+Real.log k:=by
  induction k with
  | zero=>omega
  | succ k ih=>
    rcases Nat.eq_zero_or_pos k with z|pos
    · subst k;norm_num [har]
    have p:0<(k:ℝ):=Nat.cast_pos.mpr pos
    have p1:0<(k:ℝ)+1:=by positivity
    have h:=Real.log_le_sub_one_of_pos (div_pos p p1)
    rw [Real.log_div p.ne' p1.ne'] at h
    have add:(k:ℝ)/((k:ℝ)+1)+1/((k:ℝ)+1)=1:=by rw [←add_div,div_self p1.ne']
    have prev:=ih pos
    dsimp only [har];rw [Finset.sum_range_succ,Nat.cast_succ]
    change har k+1/((k:ℝ)+1)≤_
    linarith only [h,add,prev]
lemma moments {I:Type*}[DecidableEq I](A:Finset I)(q:I→ℝ){C:ℝ}(cp:0<C)
    (qn:∀i∈A,1≤q i)(tail:∀b:ℝ,1≤b→b^2*((A.filter (fun i=>b≤q i)).card:ℝ)≤C):
    (∑i∈A,q i)≤2*Real.sqrt C*Real.sqrt A.card ∧ (∑i∈A,(q i)^2)≤C*har A.card:=by
  classical
  induction A using Finset.strongInduction with
  | H A ih=>
    by_cases ne:A.Nonempty
    · obtain ⟨i,im,minimal⟩:=Finset.exists_min_image A q ne
      have cut:(A.filter (fun j=>q i≤q j))=A:=Finset.filter_eq_self.mpr minimal
      have ti:=tail (q i) (qn i im)
      rw [cut] at ti
      let F:=A.erase i
      have ss:F⊂A:=Finset.erase_ssubset im
      have sub:F⊆A:=Finset.erase_subset ..
      obtain ⟨first,second⟩:=ih F ss (fun j jm=>qn j (sub jm)) (fun b bp=>by
        have le:(F.filter (fun i=>b≤q i)).card≤(A.filter (fun i=>b≤q i)).card:=
          Finset.card_le_card (Finset.filter_subset_filter _ sub)
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (sq_nonneg b)).trans (tail b bp))
      have card:A.card=F.card+1:=by dsimp only [F];rw [Finset.card_erase_add_one im]
      have sc:(A.card:ℝ)=(F.card:ℝ)+1:=by exact_mod_cast card
      have a:0<(A.card:ℝ):=Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
      have ra:=Real.sq_sqrt a.le
      have rf:=Real.sq_sqrt (Nat.cast_nonneg F.card)
      have rr:Real.sqrt F.card≤Real.sqrt A.card:=Real.sqrt_le_sqrt (by linarith only [sc])
      have qt: q i*Real.sqrt A.card≤Real.sqrt C:=by
        by_contra! gt
        have sq:=mul_self_lt_mul_self (Real.sqrt_nonneg C) gt
        have eq: (q i*Real.sqrt A.card)^2=(q i)^2*(A.card:ℝ):=by rw [mul_pow,ra]
        nlinarith only [sq,Real.sq_sqrt cp.le,eq,ti]
      have step:2*(Real.sqrt A.card-Real.sqrt F.card)*Real.sqrt A.card≥1:=by
        nlinarith only [ra,rf,sc,sq_nonneg (Real.sqrt A.card-Real.sqrt F.card)]
      have incr:q i≤2*Real.sqrt C*(Real.sqrt A.card-Real.sqrt F.card):=by
        apply (mul_le_mul_iff_of_pos_right (Real.sqrt_pos.mpr a)).mp
        nlinarith only [qt,mul_le_mul_of_nonneg_left step (Real.sqrt_nonneg C)]
      have sum1:=Finset.add_sum_erase A q im
      have sum2:=Finset.add_sum_erase A (fun i=>(q i)^2) im
      change q i+∑j∈F,q j=_ at sum1
      change (q i)^2+∑j∈F,(q j)^2=_ at sum2
      have hc:har A.card=har F.card+1/(A.card:ℝ):=by
        rw [card];simp only [har,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
      have price: (q i)^2≤C/(A.card:ℝ):=(le_div_iff₀ a).mpr ti
      rw [←sum1,←sum2,hc,mul_add,mul_one_div]
      exact ⟨by linarith only [first,incr],add_le_add price second |>.trans_eq (add_comm ..)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne];simp [har]
end
end LongTails.Proofs.SeparableLogisticSignedInteraction.Moments

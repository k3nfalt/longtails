import LongTails.Proofs.SeparableLogisticIsotonic.PeriodCoarse
namespace LogisticRenewal.Motif.Segments
noncomputable section
open LogisticRenewal.Thermal
variable {a:ℕ→ℝ} {b A:ℝ} {T:ℕ}
variable (D:Division a b T)
def wanted (S:Finset (Fin D.J)) (j:ℕ):Prop:=∃h:j<D.J,(⟨j,h⟩:Fin D.J)∈S
lemma wanted_eq (S:Finset (Fin D.J)) (j:Fin D.J):wanted D S j ↔ j∈S:=by
  constructor
  · rintro ⟨_,mem⟩;exact mem
  · intro mem;exact ⟨j.isLt,mem⟩
structure Layout (S:Finset (Fin D.J)) (A mn:ℝ) where
  group : Groups a b A mn T
  num : group.J≤D.J
  source : Fin group.J → Fin D.J
  pick : ∀j : Fin group.J,group.sel j=true ↔ source j∈S
  unique : Function.Injective source
  onto : ∀j∈S,∃k,source k=j
  selectedMass : ∀j : Fin group.J,group.sel j=true → group.S j=D.F (source j)+D.main (source j)
  feeSource : ℝ
  feeEq : group.fee=feeSource

def grouped (S:Finset (Fin D.J)) (last:Fin D.J) (mem:last∈S)
    (bounded:∀j∈S,j≤last) (mn:ℝ) (cap:ℝ)
    (price:∀j∈S,past a (D.u j) (1/b)≤cap) (fine:∀j∈S,mn≤8*D.F j)
    (pos:∀i<T,0≤a i):{R : Layout D S A mn // R.group.fee=cap}:=by
  classical
  let pick:=wanted D S
  let C:=partition pick last ((wanted_eq D S last).mpr mem)
  let raw j:=D.u (C.t j)
  let k j:=raw (j+1)-raw j
  have mono:StrictMono raw:=D.mono.comp C.mono
  have kp i:0<k i:=Nat.sub_pos_of_lt (mono (Nat.lt_succ_self _))
  have same (i:ℕ):ends k i=raw i:=by
    induction i with
    | zero=>simp only [empty,raw,C.zero,D.begin_]
    | succ i ih=>rw [next,ih];dsimp only [k];exact Nat.add_sub_of_le (mono.monotone (Nat.le_succ i))
  have end_:ends k C.N≤T:=by rw [same];change D.u (C.t C.N)≤_;rw [C.end_];exact (D.mono.monotone last.isLt).trans D.stop_
  have idx j (hj:j<C.N):C.t j<D.J:=by have cmp:=C.mono hj;rw [C.end_] at cmp;omega
  let selected (j:ℕ):Bool:=decide (pick (C.t j))
  let df (j:ℕ) (hj:j<C.N):Fin D.J:=⟨C.t j,idx j hj⟩
  let donor j:=D.main (C.t j)
  have bounds j (hj:j<C.N):ends k j+k j≤T:=by rw [←next];exact ((increasing k kp).monotone hj).trans end_
  have slot j (hj:j<C.N):D.k (C.t j)<k j:=by
    have bound:=C.mono (Nat.lt_succ_self j)
    have le:=D.mono.monotone (show C.t j+1≤C.t (j+1) from bound)
    rw [D.next_] at le;change D.k (C.t j)<D.u (C.t (j+1))-D.u (C.t j);omega
  let G : Groups a b A mn T := by
    refine {oldK:=k,J:=C.N,sel:=selected,kp:=kp,stop:=end_,fee:=cap,cheap:=?_,next_sel:=?_,dona:=donor,donor:=?_,reserve:=?_}
    · intro j hj hit;have h:pick (C.t j):=of_decide_eq_true hit
      rw [same];exact price (df j hj) ((wanted_eq D S _).mp h)
    · intro j hj miss
      obtain ⟨valid,selnext⟩:=C.empty_ j hj (of_decide_eq_false miss)
      exact ⟨valid,decide_eq_true selnext⟩
    · intro j hj
      refine ⟨D.large _ (idx j hj),?_⟩
      unfold total;rw [same];change a (raw j+D.k (C.t j))≤_
      exact Finset.single_le_sum (fun i hi=>pos _ (by have p:=bounds j hj;rw [same] at p;have k1:=Finset.mem_range.mp hi;omega)) (Finset.mem_range.mpr (slot j hj))
    · intro j hj hit
      have h:pick (C.t j):=of_decide_eq_true hit
      have f:=fine (df j hj) ((wanted_eq D S _).mp h)
      have sz:k j=D.k (C.t j)+1:=by
        change D.u (C.t (j+1))-D.u (C.t j)=_;rw [C.keep j hj h,D.next_];omega
      rw [same,sz];change (∑i∈Finset.range (D.k (C.t j)+1),(a (raw j+i))^2)≤_ ∧ _
      have lastcell j' (hj':j'<D.k (C.t j)+1):a (raw j+j')≤donor j:=by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj') with eq|lt
        · rw [eq];rfl
        · exact (D.small _ (idx j hj) _ lt).le.trans (D.large _ (idx j hj))
      constructor
      · unfold total;rw [Finset.mul_sum];apply Finset.sum_le_sum;intro i ih
        have i0:0≤a (raw j+i):=pos _ (by have p:=bounds j hj;rw [same,sz] at p;have s:=Finset.mem_range.mp ih;omega)
        nlinarith only [mul_le_mul_of_nonneg_right (lastcell i (Finset.mem_range.mp ih)) i0]
      · unfold total;rw [Finset.sum_range_succ];change mn≤8*((∑i∈Finset.range (D.k (C.t j)),a (raw j+i))+donor j-donor j)
        rw [add_sub_cancel_right];exact f
  refine ⟨⟨G,?_,fun j=>df j j.isLt,?_,?_,?_,?_,cap,rfl⟩,rfl⟩
  · have e:=C.mono.id_le C.N;rw [C.end_] at e;exact e.trans last.isLt
  · intro j
    change decide (pick (C.t j))=true ↔ _
    rw [decide_eq_true_eq];exact wanted_eq D S (df j j.isLt)
  · intro i j eq;apply Fin.ext;exact C.mono.injective (congrArg Fin.val eq)
  · intro j hj
    obtain ⟨i,hi,eq⟩:=C.onto j (Nat.lt_succ_of_le (bounded j hj)) ((wanted_eq D S j).mpr hj)
    exact ⟨⟨i,hi⟩,Fin.ext eq⟩
  · intro j hit
    have sel:pick (C.t j):=of_decide_eq_true hit
    have sz:k j=D.k (C.t j)+1:=by
      change D.u (C.t (j+1))-D.u (C.t j)=_;rw [C.keep j j.isLt sel,D.next_];omega
    change total a (ends k j) (k j)=_
    rw [same,sz];exact Finset.sum_range_succ ..

end
end LogisticRenewal.Motif.Segments

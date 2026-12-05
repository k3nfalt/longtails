import LongTails.Proofs.SeparableLogisticIsotonic.WeightedSpliceNode

namespace LogisticRenewal.Weighted
open LogisticRenewal.Splice
noncomputable section
open scoped RealInnerProductSpace
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {I T I' T' : Type*}
namespace Trace
def edge (A : Trace E I T) (x : E) (a : ℝ×ℝ) (y : E) : Prop :=
  ∃ i, x=A.pos (A.pre i) ∧ a=(A.pulse i,A.radius i) ∧ y=A.pos (A.post i)

inductive Walk (A : Trace E I T) : E→List (ℝ×ℝ)→E→Prop where
  | nil (x : E) : Walk A x [] x
  | cons {x y z : E} {a : ℝ×ℝ} {s : List (ℝ×ℝ)} : A.edge x a y → Walk A y s z → Walk A x (a::s) z

def plays (A : Trace E I T) (s : List (ℝ×ℝ)) : Prop := A.Walk (A.pos A.first) s (A.pos A.last)

lemma Walk.append {A : Trace E I T} {x y z : E} {s t : List (ℝ×ℝ)} (hs : A.Walk x s y)
    (ht : A.Walk y t z) : A.Walk x (s++t) z := by
  induction hs with
  | nil=>exact ht
  | cons h _ ih=>exact .cons h (ih ht)

lemma Walk.map {A : Trace E I T} (Z : Trace K I' T') (f : E→K)
    (transport : ∀ i, Z.edge (f (A.pos (A.pre i))) (A.pulse i,A.radius i) (f (A.pos (A.post i))))
    {x y : E} {s : List (ℝ×ℝ)} (path : A.Walk x s y) : Z.Walk (f x) s (f y) := by
  induction path with
  | nil=>exact .nil _
  | cons h _ ih=>
    obtain ⟨i,rfl,rfl,rfl⟩:=h
    exact .cons (transport i) ih
end Trace

namespace JoinData
variable {A : Trace E I T} {Z : Trace K I' T'} (J : JoinData A Z)
lemma plays {s t : List (ℝ×ℝ)} (as : A.plays s) (zt : Z.plays t) : J.join.plays (s++t) := by
  have l:=as.map J.join left (fun i=>⟨Sum.inl i,rfl,rfl,rfl⟩)
  have r:=zt.map J.join (fun x=>left (A.pos A.last)+right J.U Z.u x J.k) (fun i=>⟨Sum.inr i,rfl,rfl,rfl⟩)
  rw [Z.origin,right_zero,add_zero] at r
  exact l.append r
end JoinData

namespace Marker
variable (A : Trace E I T) {a d : ℝ} (hp : 0<a) (hd : 0<d)
lemma plays {s : List (ℝ×ℝ)} (hs : A.plays s) : (extend A a d hp hd).plays (s++[(a,d)]) := by
  have l:=hs.map (extend A a d hp hd) left (fun i=>⟨some i,rfl,rfl,rfl⟩)
  apply l.append
  exact .cons ⟨none,rfl,rfl,rfl⟩ (.nil _)
end Marker
end
end LogisticRenewal.Weighted

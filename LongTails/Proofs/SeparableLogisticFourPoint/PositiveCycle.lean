import LongTails.Proofs.SeparableLogisticFourPoint.PositiveBlock

namespace LongTails.Proofs.SeparableLogisticBlockShooting

open Set

abbrev CycleIndex (E D : Type*) (N : ℕ) := Index E (Option (Fin 2)) D N
abbrev Cell (E D : Type*) (N : ℕ) := Box (CycleIndex E D N)

def slow {E D : Type*} {N : ℕ} (i : Fin N) : CycleIndex E D N := .inr (.inl (i,none))
def fast {E D : Type*} {N : ℕ} (i : Fin N) (p : Fin 2) : CycleIndex E D N := .inr (.inl (i,some p))
def forward {E D : Type*} {N : ℕ} (i : Fin N) (a : D) : CycleIndex E D N := .inr (.inr (i,a))

structure Cycle {E D S : Type*} {N : ℕ} (K : ℕ) where
  angle : Cell E D N→ℝ
  aux : Cell E D N→E→ℝ
  zEnd : Fin N→Cell E D N→ℝ
  zNext : Fin N→Cell E D N→ℝ
  pEnd : Fin N→Fin 2→Cell E D N→ℝ
  pNext : Fin N→Fin 2→Cell E D N→ℝ
  pRad : Fin N→Fin 2→Cell E D N→ℝ
  fEnd : Fin N→D→Cell E D N→ℝ
  fNext : Fin N→D→Cell E D N→ℝ
  fMin : Fin N→D→Cell E D N→ℝ
  fMax : Fin N→D→Cell E D N→ℝ
  step : Cell E D N→S→S
  node : Cell E D N→ℕ→S
  good : Cell E D N→S→Prop

noncomputable def Cycle.zStart {E D S : Type*} {N K : ℕ} (t : @Cycle E D S N K) (i : Fin N) (x : Cell E D N) :=
  rail (t.angle x) (slot K i) (x.val (slow i))

structure Admissible {E D S : Type*} {N K : ℕ} (t : @Cycle E D S N K) : Prop where
  init : ∀e,faces (.inl e) (fun x=>t.aux x e)
  angle : ∀x,0<t.angle x ∧ (K:ℝ)*t.angle x∈Icc (6/25:ℝ) (13/50)
  zCont : ∀i,Continuous (t.zEnd i) ∧ Continuous (t.zNext i)
  pCont : ∀i p,Continuous (t.pEnd i p) ∧ Continuous (t.pNext i p)
  fCont : ∀i a,Continuous (t.fEnd i a) ∧ Continuous (t.fNext i a)
  energy : ∀i x,t.zNext i x∈Icc (loRail (t.angle x) (slot K (i.val+1))) (hiRail (t.angle x) (slot K (i.val+1)))
  regular : ∀i : Fin N,slot K i<K → ∀x,
    (1+7*t.angle x/4)*t.zStart i x≤t.zEnd i x ∧ t.zEnd i x≤(1+9*t.angle x/4)*t.zStart i x
  burst : ∀i : Fin N,slot K i=K → ∀x,t.zStart i x-t.angle x/20≤t.zEnd i x ∧
    t.zEnd i x≤t.zStart i x-3*t.angle x/100
  pWidth : ∀i p x,|t.pNext i p x|≤t.pRad i p x
  pLeft : ∀i p x,x.val (fast i p)=0 → t.pRad i p x≤t.pEnd i p x
  pRight : ∀i p x,x.val (fast i p)=1 → t.pEnd i p x≤ -(t.pRad i p x)
  fRange : ∀i a x,t.fEnd i a x∈Icc (t.fMin i a x) (t.fMax i a x)
  fCell : ∀i a x,t.fNext i a x=mix (t.fMin i a x) (t.fMax i a x) (x.val (forward i a))
  physical : ∀x,(∀e,t.aux x e=0) → ∀i : Fin N,t.zEnd i x=t.zNext i x →
    (∀p,t.pEnd i p x=t.pNext i p x) → (∀a,t.fEnd i a x=t.fNext i a x) →
    (t.step x)^[length K i] (t.node x i)=t.node x (i.val+1) ∧ ∀j<length K i,t.good x ((t.step x)^[j] (t.node x i))

lemma sustain {E D S : Type*} [Fintype E] [Fintype D] {N K : ℕ}
    (t : @Cycle E D S N K) (g : Admissible t) :
    ∃x,(∀e,t.aux x e=0) ∧ (t.step x)^[elapsed (length K) N] (t.node x 0)=t.node x N ∧
    ∀j<elapsed (length K) N,t.good x ((t.step x)^[j] (t.node x 0)) := by
  let old (x : Cell E D N) (i : Fin N) : Option (Fin 2)→ℝ
    | none => t.zNext i x-t.zEnd i x
    | some p => t.pEnd i p x-t.pNext i p x
  let new' (x : Cell E D N) (i : Fin N) (a : D) := t.fEnd i a x-t.fNext i a x
  have o (i a) : faces (.inr (.inl (i,a))) (fun x=>old x i a) := by
    cases a with
    | none =>
      apply old_faces (slow i) t.angle (t.zStart i) (t.zEnd i) (t.zNext i) (slot K i) K
        (g.zCont i).2 (g.zCont i).1 (slot_bound K i) (fun x=>(g.angle x).1) (fun x=>(g.angle x).2)
        (fun _=>rfl) (g.regular i) (g.burst i)
      intro x;rw [←slot_succ];exact g.energy i x
    | some p =>
      exact margin_faces (fast i p) _ _ _ (g.pCont i p).1 (g.pCont i p).2
        (g.pWidth i p) (g.pLeft i p) (g.pRight i p)
  have n (i a) : faces (.inr (.inr (i,a))) (fun x=>new' x i a) :=
    forward_faces (forward i a) _ _ _ _ (g.fCont i a).2 (g.fCont i a).1 (g.fCell i a) (g.fRange i a)
  have phys (x : Cell E D N) (init : ∀e,t.aux x e=0) (i : Fin N)
      (oe : ∀a,old x i a=0) (ie : ∀a,new' x i a=0) :=
    g.physical x init i (sub_eq_zero.mp (oe none)).symm (fun p=>sub_eq_zero.mp (oe (some p))) (fun a=>sub_eq_zero.mp (ie a))
  obtain ⟨x,init,_,_,last,all⟩:=shoot t.aux old new' g.init o n (length K) t.step t.node t.good phys
  exact ⟨x,init,last,all⟩

end LongTails.Proofs.SeparableLogisticBlockShooting

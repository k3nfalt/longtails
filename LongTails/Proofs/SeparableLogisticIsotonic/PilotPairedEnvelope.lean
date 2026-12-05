import LongTails.Proofs.SeparableLogisticIsotonic.PilotPairedJoin

namespace LogisticRenewal.PilotFrontier.Frozen
noncomputable section

def capped : List Pair → ℝ → Prop
  | [],D => 0≤D
  | A::L,D => capped L D ∧ drift (A::L)≤D

lemma capDrift (L : List Pair) {D : ℝ} (ok : capped L D) : drift L≤D := by
  cases L with
  | nil => simpa [drift,actuals,originals,rent] using (show 0≤D from ok)
  | cons A L => exact ok.2

lemma capSuffix (head rest : List Pair) {D : ℝ} (ok : capped (head++rest) D) : capped rest D := by
  induction head with
  | nil => exact ok
  | cons A L ih => exact ih ok.1

lemma driftCons (A : Pair) (L : List Pair) :
    drift (A::L)=drift L+A.delta/A.original.tree.height := by
  rw [driftEq,driftEq,List.map_cons,List.sum_cons,add_comm]

def nestedSum (L : List Pair) (w : Pair→ℝ) (base : ℝ) :=
  (L.map (fun x=>(w x-base)*(x.delta/x.original.tree.height))).sum

lemma envelope (L : List Pair) (w : Pair→ℝ) {base D : ℝ}
    (old : capped L D) (bn : 0≤base) (bu : base≤1)
    (floor : ∀A∈L,base≤w A) (unit : ∀A∈L,w A≤1) (ord : L.Pairwise (fun x y=>w x≤w y)) :
    nestedSum L w base≤(1-base)*D := by
  induction L generalizing base with
  | nil => simpa [nestedSum] using mul_nonneg (sub_nonneg.mpr bu) (show 0≤D from old)
  | cons A L ih =>
    have h : A∈A::L := List.mem_cons_self ..
    have ge := floor _ h
    have hi := unit _ h
    have chain := List.pairwise_cons.mp ord
    have suffix := ih old.1 (bn.trans ge) hi chain.1 (fun X hx=>unit _ (List.mem_cons_of_mem _ hx)) chain.2
    have affine : nestedSum L w base=nestedSum L w (w A)+(w A-base)*drift L := by
      rw [driftEq]
      unfold nestedSum
      have eq (l : List Pair) : (l.map (fun x=>(w x-base)*(x.delta/x.original.tree.height))).sum=
          (l.map (fun x=>(w x-w A)*(x.delta/x.original.tree.height))).sum+
          (w A-base)*(l.map (fun x=>x.delta/x.original.tree.height)).sum := by
        induction l with
        | nil => simp
        | cons C l go => simp only [List.map_cons,List.sum_cons];rw [go];ring
      exact eq L
    have bound := old.2
    rw [driftCons] at bound
    change (w A-base)*(A.delta/A.original.tree.height)+nestedSum L w base≤_
    rw [affine]
    nlinarith only [suffix,mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr ge)]

lemma capAngles (L : List Pair) {D H : ℝ} (hp : 0<H) (cap : capped L D)
    (order : ordered (originals L)) : angle L H≤D := by
  let w (A : Pair) := min 1 (A.original.tree.height/H)
  have u (A : Pair) : w A≤1 := min_le_left ..
  have lo (A : Pair) : 0≤w A := le_min zero_le_one (div_nonneg A.original.height_pos.le hp.le)
  have id (A : Pair) : w A*(A.delta/A.original.tree.height)=A.delta/max A.original.tree.height H := by
    by_cases near : A.original.tree.height≤H
    · simp only [w,min_eq_right ((div_le_one hp).mpr near),max_eq_right near]
      field_simp [A.original.height_pos.ne']
    · have ge := le_of_not_ge near
      simp [w,min_eq_left ((one_le_div hp).mpr ge),max_eq_left ge]
  have sorted (l : List Pair) (s : ordered (originals l)) : l.Pairwise (fun x y=>w x≤w y) := by
    induction l with
    | nil => exact .nil
    | cons A l ih =>
      apply List.pairwise_cons.mpr
      exact ⟨fun X hx=>min_le_min_left _ (div_le_div_of_nonneg_right
        (s.2 X.original (List.mem_map.mpr ⟨X,hx,rfl⟩)) hp.le),ih s.1⟩
  have z := envelope L w (base:=0) cap le_rfl zero_le_one (fun A _=>lo A) (fun A _=>u A) (sorted L order)
  simpa only [angle,nestedSum,sub_zero,id,one_mul] using z

end
end LogisticRenewal.PilotFrontier.Frozen

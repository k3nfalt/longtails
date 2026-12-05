import LongTails.Proofs.SeparableLogisticIsotonic.PeriodSelectedSource
namespace LogisticRenewal.Motif.Segments
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal
namespace Groups
variable {a:ℕ→ℝ} {b A M:ℝ} {T:ℕ} (G:Groups a b A M T)
def r (i:Fin G.N):ℝ:=G.p i-if G.outerPick i then M else 0
lemma pulseBounds {U:ℝ} (bp:0<b) (ba:b≤A) (mn:0≤M) (bd:∀i<T,0≤a i ∧ a i≤A)
    (bound:(∑i∈Finset.range T,a i)≤U) (i:Fin G.N):
    64*b≤G.p i ∧ G.p i≤64*U ∧ 32*b≤G.r i ∧ G.r i≤G.p i ∧
      (G.p i*G.d i)^2+(if G.outerPick i then M^2 else 0)≤(G.r i)^2 ∧
      (G.outerPick i=true→7*M≤G.r i):=by
  let j:=G.ownerG i
  have valid:j<G.J:=G.inside i.isLt
  have h:=G.cell bp ba mn bd j valid
  have cap:=G.virtualMass (fun k hk=>(bd k hk).1) bound
  have pp:0<G.p i:=(G.pulses bp ba mn bd i).1
  have nn (k:ℕ) (_hi:k∈Finset.range G.N):0≤G.p k:=(G.pulses bp ba mn bd k).1.le
  have hi: G.p i≤64*U:=(Finset.single_le_sum (a:=i.val) nn (Finset.mem_range.mpr i.isLt)).trans cap
  have E:(G.p i*G.d i)^2=G.en j:=G.costs bp ba mn bd _ i.isLt
  have eq:G.p i=G.lin j:=G.progress i
  have lo:64*b≤G.p i:=by
    have z1:=(le_div_iff₀ (show 0<64*b by positivity)).mp h.2.2.1
    have z2:=h.2.2.2.2.2.2.1
    nlinarith only [z1,z2,eq,h.1]
  cases hit:G.outerPick i with
  | false=>
    have rr:G.r i=G.p i:=by simp [r,hit]
    simp only [rr,Bool.false_eq_true,↓reduceIte,add_zero,IsEmpty.forall_iff,and_true]
    exact ⟨lo,hi,by linarith only [lo,bp],le_rfl,E.le.trans ((h.2.2.2.2.2.2.1).trans_eq (congrArg (fun x:ℝ=>x^2) eq.symm))⟩
  | true=>
    have g:=h.2.2.2.2.2.2.2 (show G.sel j=true from hit)
    have rr:G.r i=G.p i-M:=by simp [r,hit]
    simp only [rr,↓reduceIte,forall_const]
    rw [←eq] at g
    exact ⟨lo,hi,by linarith only [g.2,lo,bp],sub_le_self _ mn,by rw [E];exact g.1,g.2⟩
end Groups
end
end LogisticRenewal.Motif.Segments

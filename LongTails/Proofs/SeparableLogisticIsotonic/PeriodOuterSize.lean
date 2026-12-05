import LongTails.Proofs.SeparableLogisticIsotonic.PeriodGrouping
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodOuterLedger
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodMass
namespace LogisticRenewal.Motif.Segments
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal LogisticRenewal.Period.Clock
variable {a:ℕ→ℝ} {b A M:ℝ} {T:ℕ} {D:Division a b T} {S:Finset (Fin D.J)}
namespace Groups
variable (G:Groups a b A M T)
def outerPick (i:Fin G.N):Bool:=G.sel (G.ownerG i)
def decodeGroup (j:Active G.outerPick):Fin G.J:=⟨G.ownerG j.val,G.inside j.val.isLt⟩
def first (j:Fin G.J):Fin G.N:=⟨Thermal.ends G.copies j,(increasing _ G.copies_pos) j.isLt⟩
lemma inverseFirst (j:Fin G.J):G.ownerG (G.first j)=j.val:=owner_at _ (empty _) (increasing _ G.copies_pos) le_rfl ((increasing _ G.copies_pos) (Nat.lt_succ_self _))
lemma uniqueSite (j:Active G.outerPick):G.first (G.decodeGroup j)=j.val:=by
  let k:=G.ownerG j.val
  have pick:G.sel k=true:=j.property
  have one:G.copies k=1:=by simp [copies,pick]
  have l:=owner_slot (Thermal.ends G.copies) (empty _) (increasing _ G.copies_pos) j.val.val
  change Thermal.ends G.copies k≤j.val.val ∧ j.val.val<Thermal.ends G.copies (k+1) at l
  rw [next,one] at l;apply Fin.ext;change Thermal.ends G.copies k=j.val.val;omega

lemma progress (i:Fin G.N):G.p i=G.lin (G.ownerG i):=by simp [p,i.isLt]

end Groups
namespace Layout
variable (R:Layout D S A M)
def sourceAt (j:Active R.group.outerPick):S:=⟨R.source (R.group.decodeGroup j),(R.pick _).mp j.property⟩
lemma cardinal : Fintype.card (Active R.group.outerPick)=S.card:=by
  let G:=R.group
  have inj:Function.Injective R.sourceAt:=by
    intro i j e;have z:=R.unique (congrArg Subtype.val e);apply Subtype.ext
    exact (G.uniqueSite i).symm.trans ((congrArg G.first z).trans (G.uniqueSite j))
  have surj:Function.Surjective R.sourceAt:=by
    intro p;obtain ⟨j,eq⟩:=R.onto p.val p.property
    have ok:G.sel j=true:=(R.pick j).mpr (eq ▸ p.property)
    have valid:G.outerPick (G.first j)=true:=by unfold Groups.outerPick;rw [G.inverseFirst];exact ok
    let k:Active G.outerPick:=⟨G.first j,valid⟩
    have id:G.decodeGroup k=j:=Fin.ext (G.inverseFirst j)
    exact ⟨k,Subtype.ext ((congrArg R.source id).trans eq)⟩
  simpa using Fintype.card_congr (Equiv.ofBijective R.sourceAt ⟨inj,surj⟩)

lemma size {U:ℝ} (bp:0<b) (ba:b≤A) (an:∀i<T,0≤a i) (mass:(∑i∈Finset.range T,a i)≤U):
    (R.group.N:ℝ)≤U/b+U/A:=by
  have cmp: (R.group.J:ℝ)≤D.J:=by exact_mod_cast R.num
  have raw: (D.J:ℝ)≤ U/b:=(le_div_iff₀ bp).mpr (D.totals U an mass).2
  exact (R.group.distinct bp ba an mass).trans (add_le_add (cmp.trans raw) le_rfl)

lemma sharp {ref:Fin D.J} (bounded:∀j∈S,D.F j≤2*D.F ref ∧ D.main j≤2*D.main ref)
    (reserve:D.main ref≤(D.F ref)^2) (fp:1≤D.F ref) (j:Fin R.group.N) (sel:R.group.outerPick j=true):
    R.group.p j≤256*(D.F ref)^2:=by
  let G:=R.group
  let k:Fin G.J:=⟨G.ownerG j,G.inside j.isLt⟩
  have pick:G.sel k=true:=sel
  obtain ⟨f,m⟩:=bounded (R.source k) ((R.pick k).mp pick)
  have one:G.copies k=1:=by simp [Groups.copies,pick]
  rw [G.progress];change 64*G.S k/G.copies k≤_
  rw [one,Nat.cast_one,div_one,R.selectedMass k pick]
  nlinarith only [f,m,reserve,mul_nonneg (show 0≤D.F ref by linarith) (sub_nonneg.mpr fp)]
end Layout
end
end LogisticRenewal.Motif.Segments

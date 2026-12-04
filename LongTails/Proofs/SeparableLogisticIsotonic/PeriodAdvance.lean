import LongTails.Proofs.SeparableLogisticIsotonic.PeriodTable
namespace LogisticRenewal.Period.Table
noncomputable section
open LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m:ℕ}
variable (A:Table E F n m)
lemma depth_next (j:Fin m) (sel:A.select j=true) (i:Fin n):A.depth j (next i)=i.val+1:=by
  unfold depth next;split <;> simp_all;omega
lemma kick {G:Type*} [AddCommGroup G] [Module ℝ G] (p:ℝ) (hp:p≠0) (v w:G):
    v+p • (p⁻¹ • (w-v))=w:=by rw [smul_smul,mul_inv_cancel₀ hp,one_smul];abel
lemma fine_advance (j:Fin m) (sel:A.select j=true) (i:Fin n) (fp:0<A.f i)
    (evo:A.innerPos (i.val+1)=A.innerPos i+A.f i • A.ins i):
    A.site j (next i)=A.site j (some i)+A.f i • A.finVec i:=by
  unfold site finVec
  apply ext_embed
  · simp
  · rw [A.depth_next _ sel];exact evo
  · rw [A.depth_next _ sel];exact private_next ..
  · simp
  · exact (kick _ fp.ne' ..).symm
  · simp
  · cases eq:next i <;> simp [heater,sel,finHeat,eq];field_simp [(fp.ne')];ring
def entrance (j:ℕ) (nextMacro:Option (Fin m)):Spatial E F n m:=
  embed (A.outerPos j) 0 0 (full A.a A.δ j) (flag A.f A.κ (A.start nextMacro)) (flag A.a A.κ nextMacro) A.U
lemma site_entrance (j:Fin m) (zero:A.innerPos 0=0) (idx:A.first.val=0):
    A.site j (A.start (some j))=A.entrance j (some j):=by
  cases sel:A.select j <;> simp [site,entrance,start,sel,heater,depth,zero,idx,private_zero]
lemma outer_advance (j:Fin m) (ap:0<A.a j) (zero:A.innerPos 0=0)
    (evo:A.outerPos (j.val+1)=A.outerPos j+A.out j):
    A.entrance (j.val+1) (next j)=A.site j none+A.a j • A.outVec j:=by
  unfold entrance site outVec
  apply ext_embed
  · rwa [smul_smul,mul_inv_cancel₀ ap.ne',one_smul]
  · rw [smul_smul,mul_inv_cancel₀ ap.ne',one_smul];cases sel:A.select j <;> simp [depth,wipe,sel,zero]
  · rw [smul_smul,mul_inv_cancel₀ ap.ne',one_smul];cases sel:A.select j <;> simp [depth,wipeP,sel,private_zero]
  · exact private_next ..
  · simp [smul_smul,mul_inv_cancel₀ ap.ne',flag]
  · exact (kick _ ap.ne' ..).symm
  · cases sel:A.select j <;> simp [hot,heater,sel];field_simp [ap.ne']
end
end LogisticRenewal.Period.Table

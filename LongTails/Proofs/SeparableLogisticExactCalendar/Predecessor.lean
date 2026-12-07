import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ScoreSchedule
open LongTails.Proofs.SeparableLogisticObtuse
namespace LongTails.Proofs.SeparableLogisticExactCalendar
variable {I:Type*} [Fintype I] [DecidableEq I]
noncomputable def mild (ζ:ℝ)(G:I→I→ℝ)(i j:I):ℝ:=if i=j then 1 else (1-ζ)*G i j
def amount (G:I→I→ℝ)(s:ℝ)(a v e:I→ℝ)(i:I)(z ξ:ℝ)(j:I):ℝ:=
  if j=i then v i-z-∑k∈Finset.univ.erase i,e k*G k i+(s-2*a i)*ξ else e j
def previous (G:I→I→ℝ)(s:ℝ)(a v e:I→ℝ)(i:I)(z ξ:ℝ)(j:I):ℝ:=
  v j-(∑k,amount G s a v e i z ξ k*G k j)+(s-2*a j)*ξ

lemma controlled {G:I→I→ℝ}{f s δ M E ζ:ℝ}(lp:0≤ζ)(lu:ζ≤1)(net:Network G f s)
    (a v V e:I→ℝ)(i:I)(z ξ:ℝ)
    (valid:∀j,0≤a j ∧ 2*a j≤s)(vn:∀j,0≤V j)(old:∀j,V j≤v j)
    (mass:(∑j,v j)≤M)(pivot:δ≤V i)(dp:0<δ)(tiny:E≤ζ*f*δ/2)
    (z0:0≤z)(zh:z≤ζ*δ/2)(gn:0≤ξ)(dust:∀j,0≤e j ∧ e j≤E):
    let q:=amount G s a v e i z ξ
    let u:=previous G s a v e i z ξ
    (∀j,0≤q j) ∧ v i/2≤q i ∧ q i≤M+Fintype.card I*E+s*ξ ∧ u i=z ∧
      (∀j,drop (mild ζ G) i (V i) V j≤u j) ∧
      (∑j,u j)+s*(∑k,q k)≤(∑j,v j)+Fintype.card I*s*ξ:=by
  intro q u
  have v0 j:0≤v j:=(vn j).trans (old j)
  have F0:=net.angle
  have p1:=pivot.trans (old i)
  have e0:0≤E:=(dust i).1.trans (dust i).2
  have neg(j k:I)(ne:k≠j):G j k≤0:=(net.floor j k ne).trans (neg_nonpos.mpr F0)
  have only(k)(ne:k≠i):q k=e k:=by simp only [q,amount,ite_eq_right ne]
  have expr:q i=v i-z-(∑k∈Finset.univ.erase i,e k*G k i)+(s-2*a i)*ξ:=by simp [q,amount]
  have lo:(∑k∈Finset.univ.erase i,e k*G k i) ≤ 0:=Finset.sum_nonpos fun k hk=>mul_nonpos_of_nonneg_of_nonpos (dust k).1 (neg k i (Finset.ne_of_mem_erase hk).symm)
  have hi (k): -E ≤ e k*G k i:=by
    have entry:-(1:ℝ)≤G k i:=(abs_le.mp (net.bounded k i)).1
    nlinarith only [mul_le_mul_of_nonneg_left entry (dust k).1,(dust k).2]
  have fee:=Finset.sum_le_sum (s:=Finset.univ.erase i) (fun k _=>hi k)
  simp only [Finset.sum_const,nsmul_eq_mul] at fee
  have slots:((Finset.univ.erase i).card:ℝ)≤Fintype.card I:=by exact_mod_cast Finset.card_le_univ _
  have bill:-(Fintype.card I:ℝ)*E≤∑k∈Finset.univ.erase i,e k*G k i:=by nlinarith only [fee,mul_le_mul_of_nonneg_right slots e0]
  have gap:v i-ζ*δ/2≤q i:=by nlinarith only [expr,lo,zh,mul_nonneg (sub_nonneg.mpr (valid i).2) gn]
  have qi:v i/2≤q i:=by nlinarith only [gap,p1,mul_le_mul_of_nonneg_right lu dp.le]
  have qn(j):0≤q j:=by by_cases ne:j=i;subst j;linarith only [qi,v0 i];rw [only _ ne];exact (dust j).1
  have qu:q i≤M+Fintype.card I*E+s*ξ:=by
    have vm: v i≤M:=(Finset.single_le_sum (s:=Finset.univ) (fun j _=>v0 j) (Finset.mem_univ i)).trans mass
    nlinarith only [expr,bill,vm,z0,mul_nonneg (valid i).1 gn]
  have erase:(∑k∈Finset.univ.erase i,q k*G k i)=∑k∈Finset.univ.erase i,e k*G k i:=by
    apply Finset.sum_congr rfl;intro k hk;rw [only k (Finset.ne_of_mem_erase hk)]
  have hit:u i=z:=by
    change v i-(∑k,q k*G k i)+(s-2*a i)*ξ=z
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),erase,net.unit];linarith only [expr]
  refine ⟨qn,qi,qu,hit,?_,?_⟩
  · intro j;by_cases eq:j=i
    · subst j;simp [drop,mild,hit,z0]
    · have score:(∑k,q k*G k j)≤q i*G i j+e j:=by
        rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        have lim(k:I)(hk:k∈Finset.univ.erase i):q k*G k j ≤ if j=k then e j else 0:=by
          by_cases eq':j=k
          · subst k;rw [ite_eq_left rfl,net.unit,only j eq,mul_one]
          · rw [ite_eq_right eq'];exact mul_nonpos_of_nonneg_of_nonpos (qn k) (neg k j eq')
        have h:=Finset.sum_le_sum (s:=Finset.univ.erase i) (fun k hk=>lim k hk)
        simp only [Finset.sum_ite_eq,Finset.mem_erase,Finset.mem_univ,ite_eq_left (show j≠i ∧ True from ⟨eq,trivial⟩)] at h;linarith only [h]
      change V j-V i*mild ζ G i j ≤ v j-(∑k,q k*G k j)+(s-2*a j)*ξ
      rw [mild,ite_eq_right (Ne.symm eq)]
      have off:=net.floor i j eq
      have gap':V i-ζ*V i/2≤q i:=by nlinarith only [gap,old i,mul_le_mul_of_nonneg_left pivot lp]
      have acc:ζ*f*δ≤ζ*f*V i:=mul_le_mul_of_nonneg_left pivot (mul_nonneg lp F0)
      have neg' := mul_le_mul_of_nonneg_right off (mul_nonneg lp (vn i))
      nlinarith only [score,mul_le_mul_of_nonpos_right gap' (neg i j eq),neg',acc,tiny,(dust j).2,old j,mul_nonneg (sub_nonneg.mpr (valid j).2) gn]
  · change (∑j,(v j-(∑k,q k*G k j)+(s-2*a j)*ξ))+s*(∑k,q k)≤_
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_comm (f:=fun j k=>q k*G k j)]
    simp_rw [←Finset.mul_sum,net.row]
    rw [←Finset.sum_mul]
    have h:=Finset.sum_le_sum (s:=Finset.univ) (g:=fun _=>s*ξ) (fun j _=>mul_le_mul_of_nonneg_right (show s-2*a j≤s by linarith only [(valid j).1]) gn)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    linarith only [h]
end LongTails.Proofs.SeparableLogisticExactCalendar

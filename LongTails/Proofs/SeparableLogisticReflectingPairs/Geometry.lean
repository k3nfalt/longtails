import LongTails.Proofs.SeparableLogisticReflectingPairs.Stencil
import LongTails.Proofs.SeparableLogisticExactCalendar.Budget

open LongTails.Proofs.SeparableLogisticObtuse LongTails.Proofs.SeparableLogisticExactCalendar
namespace LongTails.Proofs.SeparableLogisticReflectingPairs
noncomputable section

def lossRate (r:ℕ)(c:ℝ):ℝ:=1-(1-1/c)*(1-(3*(r:ℝ)-1)/c)
lemma lossRate_formula (r:ℕ)(c:ℝ):lossRate r c=(3*r*(c-1)+1)/c^2:=by
  by_cases zero:c=0
  · subst c;simp [lossRate]
  · unfold lossRate;field_simp;ring
def matrix {r:ℕ}(A:Fin r→Fin r→ℝ)(c:ℝ):Matrix (Fin r) (Fin r) ℝ:=fun i j=>
  (if j=i then 1+1/c else 0)-1/c-A i j/(1-1/c)

lemma lossBounds {r:ℕ}{c:ℝ}(rr:1≤r)(room:16*(r:ℝ)≤c):
    0≤lossRate r c ∧ lossRate r c≤3*(r:ℝ)/c ∧ lossRate r c≤1/4:=by
  have one:1≤(r:ℝ):=by exact_mod_cast rr
  have cp:0<c:=by linarith only [one,room]
  have eta:1/c≤1:=(div_le_one cp).mpr (by linarith only [one,room])
  have small:0≤(3*(r:ℝ)-1)/c:=div_nonneg (by linarith only [one]) cp.le
  have one':(3*(r:ℝ)-1)/c≤1:=(div_le_one cp).mpr (by linarith only [one,room])
  have net:0≤1-(1-1/c)*(1-(3*(r:ℝ)-1)/c):=by
    have k:=mul_le_mul (sub_le_self (1:ℝ) (by positivity:0≤1/c)) (sub_le_self 1 small) (sub_nonneg.mpr one') zero_le_one
    linarith only [k]
  have h:lossRate r c=1/c+(3*(r:ℝ)-1)/c-(1/c)*((3*(r:ℝ)-1)/c):=by unfold lossRate;ring
  have upper:lossRate r c≤3*(r:ℝ)/c:=by
    rw [h,←add_div,show 1+(3*(r:ℝ)-1)=3*(r:ℝ) by ring]
    exact sub_le_self _ (mul_nonneg (by positivity) small)
  refine ⟨net,upper,upper.trans ((div_le_iff₀ cp).mpr ?_)⟩
  linarith only [one,room]
lemma realize {r d:ℕ} (tag:Label d ≃ Fin r) {u c:ℝ}(rr:1≤r)(room:16*(r:ℝ)≤c)
    (up:0≤u)(uq:u≤1/4):
    let A:=flux tag (lossRate r c) u
    let G:=matrix A c
    Network G (1/c) (2*(r:ℝ)/c) ∧ ∀i j,j≠i→A i j≤ -mild (1/c) G i j:=by
  intro A G
  obtain ⟨sn,_,su⟩:=lossBounds rr room
  have one:1≤(r:ℝ):=by exact_mod_cast rr
  have cp:0<c:=by linarith only [one,room]
  have ep:0<1/c:=by positivity
  have c1:1/c<1:=(div_lt_one cp).mpr (by linarith only [one,room])
  have x:0<1-1/c:=sub_pos.mpr c1
  have nn(i j):0≤A i j:=nonneg tag (by linarith only [su,uq]) up i j
  have sym(i j):A i j=A j i:=symm tag _ _ i j
  have z(i):A i i=0:=same tag _ _ i
  have rowA(i):∑j,A i j=1-lossRate r c:=row tag _ _ i
  have val:(1-lossRate r c)/(1-1/c)=1-(3*(r:ℝ)-1)/c:=by rw [lossRate,sub_sub_cancel,mul_div_cancel_left₀ _ x.ne']
  have gs(i j)(ne:j≠i):G i j= -(1/c)-A i j/(1-1/c):=by simp [G,matrix,ne]
  refine ⟨⟨fun i j=>by simp only [G,matrix,sym i j,eq_comm (a:=j) (b:=i)],
    fun i=>by simp [G,matrix,z i],?_,?_,?_,by positivity,ep.le⟩,?_⟩
  · intro i
    change (∑j,((if j=i then 1+1/c else 0)-1/c-A i j/(1-1/c)))=_
    simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.sum_div,rowA,val]
    ring
  · intro i j ne;rw [gs i j ne];linarith only [div_nonneg (nn i j) x.le]
  · intro i j;by_cases ji:j=i
    · subst j;simp [G,matrix,z i]
    · have aj: A i j ≤1-lossRate r c:=(Finset.single_le_sum (s:=Finset.univ) (fun k _=>nn i k) (Finset.mem_univ j)).trans_eq (rowA i)
      have fee: A i j/(1-1/c)≤1-(3*(r:ℝ)-1)/c:=(div_le_div_of_nonneg_right aj x.le).trans_eq val
      have er:1/c≤(3*(r:ℝ)-1)/c:=div_le_div_of_nonneg_right (by linarith only [one]) cp.le
      rw [gs i j ji];apply abs_le.mpr
      constructor <;> linarith only [fee,er,ep,div_nonneg (nn i j) x.le]
  · intro i j ne;unfold mild;rw [ite_eq_right (Ne.symm ne),gs i j ne]
    have h: (1-1/c)*(A i j/(1-1/c))=A i j:=by rw [mul_comm,div_mul_cancel₀ _ x.ne']
    rw [mul_sub,mul_neg,h,neg_sub,sub_neg_eq_add];linarith only [mul_nonneg x.le ep.le]
end
end LongTails.Proofs.SeparableLogisticReflectingPairs

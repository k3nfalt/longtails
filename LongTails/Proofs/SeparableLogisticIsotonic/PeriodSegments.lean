import LongTails.Proofs.SeparableLogisticIsotonic.PeriodFine
import LongTails.Proofs.SeparableLogisticIsotonic.CoarseSelection
namespace LogisticRenewal.Motif.Segments
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal
def extend (a:ℕ→ℝ) (T:ℕ) (b:ℝ) (i:ℕ):ℝ:=if i<T then a i else b
lemma exists_marker (a:ℕ→ℝ) (T:ℕ) (b:ℝ) (s:ℕ): ∃i:ℕ,b≤extend a T b (s+i):=
  ⟨T,by simp [extend,show ¬s+T<T by omega]⟩
def waitFor (a:ℕ→ℝ) (T:ℕ) (b:ℝ) (s:ℕ):ℕ:=Nat.find (exists_marker a T b s)
def stops (a:ℕ→ℝ) (T:ℕ) (b:ℝ):ℕ→ℕ
  | 0=>0
  | j+1=>stops a T b j+waitFor a T b (stops a T b j)+1
structure Division (a:ℕ→ℝ) (b:ℝ) (T:ℕ) where
  u:ℕ→ℕ
  k:ℕ→ℕ
  J:ℕ
  begin_:u 0=0
  next_:∀j,u (j+1)=u j+k j+1
  stop_:u J≤T
  small:∀j<J,∀i<k j,a (u j+i)<b
  large:∀j<J,b≤a (u j+k j)
  remaining:∀i<T-u J,a (u J+i)<b

def divide (a:ℕ→ℝ) (b:ℝ) (T:ℕ):Division a b T:=by
  let u:=stops a T b
  let k j:=waitFor a T b (u j)
  let J:=owner u T
  have uf:u 0=0:=rfl
  have un j:u (j+1)=u j+k j+1:=rfl
  have mono:StrictMono u:=strictMono_nat_of_lt_succ (fun j=>by rw [un];omega)
  obtain ⟨lo,hi⟩:=owner_slot u uf mono T
  have earlier j i (h:i<k j):extend a T b (u j+i)<b:=lt_of_not_ge (Nat.find_min (exists_marker a T b (u j)) h)
  refine ⟨u,k,J,uf,un,lo,?_,?_,?_⟩
  · intro j jJ i ik;have finish: u (j+1)≤u J:=mono.monotone jJ
    rw [un] at finish;have det:u j+i<T:=by change u J≤T at lo;omega
    simpa only [extend,ite_eq_left det] using earlier j i ik
  · intro j jJ;have finish:u (j+1)≤u J:=mono.monotone jJ
    rw [un] at finish;have det:u j+k j<T:=by change u J≤T at lo;omega
    have hit:b≤extend a T b (u j+k j):=Nat.find_spec (exists_marker a T b (u j))
    simpa only [extend,ite_eq_left det] using hit
  · intro i il;change T<u (J+1) at hi;rw [un] at hi;change u J≤T at lo
    have det:u J+i<T:=by omega
    simpa only [extend,ite_eq_left det] using earlier J i (by omega)

namespace Division
variable {a:ℕ→ℝ} {b:ℝ} {T:ℕ} (D:Division a b T)
def F (j:ℕ):ℝ:=total a (D.u j) (D.k j)
def main (j:ℕ):ℝ:=a (D.u j+D.k j)
lemma mono:StrictMono D.u:=strictMono_nat_of_lt_succ (fun j=>by rw [D.next_];omega)
lemma index {j:ℕ} (hlt:j<D.J):D.u j+D.k j<T:=by
  have mx:=(mono D).monotone (show j+1≤D.J from hlt);rw [D.next_] at mx;have z:=D.stop_;omega
lemma word_sum (x:ℕ→ℝ) (j:ℕ):
    (∑i∈Finset.range (D.u j),x i)=(∑t∈Finset.range j,((∑i∈Finset.range (D.k t),x (D.u t+i))+x (D.u t+D.k t))):=by
  induction j with
  | zero=>simp [D.begin_]
  | succ j ih=>rw [D.next_,Finset.sum_range_succ,Finset.sum_range_add,ih,Finset.sum_range_succ];ring
lemma global (c A:ℝ) (ap:0<A) (size:∀i<T,0≤a i ∧ a i≤A)
    (price:∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→∑i∈Finset.range T,contact (a i*v i)≤c):
    ∑i∈Finset.range T,a i≤c*A:=by
  have pp:=price (fun _=>1/A) (fun _=>one_div_pos.mpr ap) monotone_const
  have bound (i:ℕ) (h:i∈Finset.range T):a i/A≤contact (a i*(1/A)):=by
    obtain ⟨an,hi⟩:=size i (Finset.mem_range.mp h)
    have bnd:0≤a i/A:=div_nonneg an ap.le
    have up:a i/A≤1:=(div_le_one ap).mpr hi
    unfold contact;rw [mul_one_div];nlinarith only [mul_nonneg bnd (sub_nonneg.mpr up)]
  have sum:=(Finset.sum_le_sum bound).trans pp;rw [←Finset.sum_div] at sum;exact (div_le_iff₀ ap).mp sum
lemma totals (U:ℝ) (an:∀i<T,0≤a i) (limit:(∑i∈Finset.range T,a i)≤U):
    (∑j:Fin D.J,D.F j)+(∑j:Fin D.J,D.main j)≤U ∧ D.J*b≤U:=by
  have z:= Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono D.stop_) (fun i hi _=>an i (Finset.mem_range.mp hi))
  rw [D.word_sum a D.J,Finset.sum_add_distrib] at z
  have b1 : (∑j:Fin D.J,D.F j)+(∑j:Fin D.J,D.main j)≤U:=by

    rw [Fin.sum_univ_eq_sum_range D.F,Fin.sum_univ_eq_sum_range D.main];exact z.trans limit
  have nonneg:0≤∑j:Fin D.J,D.F j:=by
    apply Finset.sum_nonneg;intro j _;unfold F total;apply Finset.sum_nonneg;intro i hi
    apply an;have s:=D.index j.isLt;have k:=Finset.mem_range.mp hi;omega
  have many:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>D.large (j:Fin D.J) j.isLt)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at many;exact ⟨b1,by change _≤∑j:Fin D.J,D.main j at many;linarith only [b1,nonneg,many]⟩
end Division
end
end LogisticRenewal.Motif.Segments

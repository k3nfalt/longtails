import LongTails.Proofs.SeparableLogisticIsotonic.PeriodSegments
namespace LogisticRenewal.Motif.Segments.Division
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal
variable {a:ℕ→ℝ} {b:ℝ} {T:ℕ} (D:Division a b T)
lemma local_sum {A c:ℝ} (bp:0<b) (ba:b≤A) (cn:0≤c) (size:∀i<T,0≤a i ∧ a i≤A)
    (cert:∀j≤T,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→∑i∈Finset.range j,contact (a i*v i)≤c)
    {s n:ℕ} (within:s+n≤T) (small:∀i<n,a (s+i)≤b):
    total a s n≤c*b:=by
  have hs:s≤T:=by omega
  have old:∀i<s,0≤a i ∧ a i≤A:=fun i hi=>size _ (by omega)
  have here:∀i<n,0≤a (s+i) ∧ a (s+i)≤b:=fun i hi=>⟨(size _ (by omega)).1,small i hi⟩
  have pay:=past_fine s n (fun _=>1/b) bp ba old here monotone_const (cert _ within)
  have pos:0≤past a s (1/b):=(past_cap cn (cert _ hs)).1
  apply global c b bp here (fun v vp vm => ?_)
  have next:=past_fine s n v bp ba old here vm (cert _ within)
  linarith only [next,pos]
lemma chop {u c A W:ℝ} (bp:0<b) (ba:b≤A) (wp:0≤W) (cn:0≤c) (size:∀i<T,1≤a i ∧ a i≤A)
    (cert:∀j≤T,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→∑i∈Finset.range j,contact (a i*v i)≤c)
    (U:c*A≤u):
    let keep (j:Fin D.J):=if W*D.main j≤(D.F j)^2 then D.k j else 0
    (T:ℝ)≤(∑j:Fin D.J,(keep j:ℝ))+u/b+c*b+Real.sqrt ((u/b)*W*u):=by
  classical
  let good (j:Fin D.J):Prop:= W*D.main j≤(D.F j)^2
  let dropped (j:Fin D.J):ℝ:=if good j then 0 else D.F j
  let kept (j:Fin D.J):ℝ:=if good j then (D.k j:ℝ) else 0
  have nn:∀i<T,0≤a i ∧ a i≤A:=fun i h=>⟨zero_le_one.trans (size i h).1,(size i h).2⟩
  have totalU:=(global c A (bp.trans_le ba) nn (cert T le_rfl)).trans U
  obtain ⟨sum,jbill⟩:=D.totals u (fun _ h=>(nn _ h).1) totalU
  have jp:(D.J:ℝ)≤u/b:=(le_div_iff₀ bp).mpr jbill
  have below (j:Fin D.J):(D.k j:ℝ)≤D.F j:=by
    have cmp:=Finset.sum_le_sum (s:=Finset.range (D.k j)) (fun i hi=> (size (D.u j+i) (by have e:=D.index j.isLt;have w:=Finset.mem_range.mp hi;omega)).1)
    simpa only [F,total,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using cmp
  have base:0≤∑j:Fin D.J,D.F j:=Finset.sum_nonneg fun j _=>(Nat.cast_nonneg _).trans (below j)
  have donor j:(dropped j)^2≤W*D.main j:=by
    dsimp only [dropped];split
    · have z:0≤D.main (j:Fin D.J):=(nn _ (D.index j.isLt)).1;simpa using mul_nonneg wp z
    · rename_i h;exact (lt_of_not_ge h).le
  have limit:∑j:Fin D.J,D.main j≤u:=by linarith only [base,sum]
  have bound:=(few_short (fun j:Fin D.J=>D.main j) dropped donor wp limit)
  have un:0≤u:= (Finset.sum_nonneg fun i hi=>(nn _ (Finset.mem_range.mp hi)).1).trans totalU
  have upper:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right jp wp) un)
  simp only [Fintype.card_fin] at bound
  have droppedSum:∑j,dropped j≤Real.sqrt ((u/b)*W*u):=by
    have sq:=bound.trans upper
    have rt:=Real.sq_sqrt (show 0≤(u/b)*W*u by positivity)
    nlinarith only [rt,sq,Real.sqrt_nonneg ((u/b)*W*u)]
  have tail:(T-D.u D.J:ℕ)≤c*b:=by
    have left:=local_sum bp ba cn nn cert (s:=D.u D.J) (n:=T-D.u D.J) (by have w:=D.stop_;omega) (fun _ h=>(D.remaining _ h).le)
    apply le_trans _ left
    have cmp:=Finset.sum_le_sum (s:=Finset.range (T-D.u D.J)) (fun i hi=>(size (D.u D.J+i) (by have e:=D.stop_;have w:=Finset.mem_range.mp hi;omega)).1)
    simpa only [total,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using cmp
  have recover:(D.u D.J:ℝ)≤(∑j,kept j)+(∑j,dropped j)+D.J:=by
    have z:=D.word_sum (fun _=>1) D.J
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Finset.sum_add_distrib] at z
    have eq:(∑j:Fin D.J,(D.k j:ℝ))=∑i∈Finset.range D.J,(D.k i:ℝ):=Fin.sum_univ_eq_sum_range (fun t=>(D.k t:ℝ)) _
    have cmp (j:Fin D.J):(D.k j:ℝ)≤kept j+dropped j:=by
      by_cases gd:good j <;> simp [kept,dropped,gd,below j]
    have c1:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>cmp j)
    rw [Finset.sum_add_distrib] at c1;linarith only [eq,z,c1]
  have bal:(T:ℝ)=D.u D.J+(T-D.u D.J:ℕ):=by exact_mod_cast (show T=D.u D.J+(T-D.u D.J) by have w:=D.stop_;omega)
  dsimp only;have final:(∑j:Fin D.J,((if W*D.main j≤(D.F j)^2 then D.k j else 0:ℕ):ℝ))=∑j,kept j:=by
    apply Finset.sum_congr rfl;intro j _;unfold kept good;split <;> simp
  rw [final];linarith only [recover,bal,jp,tail,droppedSum]
end
end LogisticRenewal.Motif.Segments.Division

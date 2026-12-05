import LongTails.Proofs.SeparableLogisticIsotonic.CalendarLeaf
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodLadderSource
import LongTails.Proofs.SeparableLogisticIsotonic.Balance

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource
noncomputable section
open LogisticRenewal.Motif LogisticRenewal.Motif.Ladder LogisticRenewal.Thermal LogisticRenewal.Isotonic
open SeparableLogisticScalarReserve CalendarLeaf
open scoped RealInnerProductSpace
variable {A C Q:ℝ} {J:ℕ}

structure Source (A C Q : ℝ) (J:ℕ) (P:ℝ := C+1) where
  F : ℝ
  lower : A≤F
  upper : F≤(C+1)*A
  core : Core (envelope A C+1) J F Q (3*F) P

lemma sourceLimit {P:ℝ} (a1:1≤A) (c0:0≤C) (q:16≤Q) (limit:(C+2)/(cut Q)^2≤P+4)
    (cap:3*((C+1)*A)<Q^(J+1)) : Nonempty (Source A C Q J P):=by
  let m:=envelope A C
  have ap:0<A:=zero_lt_one.trans_le a1
  obtain ⟨a,bd,tests0⟩:=Balance.extremum (A:=A) c0
  have mass':∑i∈Finset.range m,a i≤C*A:=by
    have test:=tests0 m le_rfl (fun _=>1/A) (fun _=>one_div_pos.mpr ap) monotone_const
    have per (i:ℕ) (hi:i<m): a i/A ≤ contact (a i*(1/A)):=by
      have l:0≤a i/A:=div_nonneg (zero_le_one.trans (bd _ hi).1) ap.le
      have u:a i/A≤1:=(div_le_one ap).mpr (bd _ hi).2
      rw [←div_eq_mul_one_div,contact];nlinarith only [mul_nonneg l (sub_nonneg.mpr u)]
    have b: (∑i∈Finset.range m,a i)/A ≤ C:=by
      rw [Finset.sum_div];exact (Finset.sum_le_sum (fun i hi=>per i (Finset.mem_range.mp hi))).trans test
    exact (div_le_iff₀ ap).mp b
  let F:= (∑i∈Finset.range m,a i)+A
  have low:A≤F:=by
    have b:=Finset.sum_nonneg (s:=Finset.range m) (fun i hi=>zero_le_one.trans (bd i (Finset.mem_range.mp hi)).1)
    dsimp only [F];linarith
  have top:F≤(C+1)*A:=by dsimp only [F];linarith
  let s i:=if i<m then a i else if i=m then A else 3*F
  have head i (hi:i<m):s i=a i:=ite_eq_left hi
  have pilot:s m=A:=by simp [s]
  have last:s (m+1)=3*F:=by simp [s]
  have first (l:ℕ) (hl:l≤m): ∀f:ℝ→ℕ→ℝ,
      (∑i∈Finset.range l,f (s i) i)=∑i∈Finset.range l,f (a i) i:=by
    intro f;apply Finset.sum_congr rfl;intro i hi;rw [head _ ((Finset.mem_range.mp hi).trans_le hl)]
  have mass:(∑i∈Finset.range (m+1),s i)=F:=by rw [Finset.sum_range_succ,first m le_rfl (fun x _=>x),pilot]
  have step (l:ℕ) (v:ℕ→ℝ): (∑i∈Finset.range l,value (s i) ((s i)^2) (v i))=
      ∑i∈Finset.range l,contact (s i*v i):=by
    apply Finset.sum_congr rfl;intro i _;unfold value contact;ring
  have cert:tests s (fun i=>(s i)^2) 0 ((m+1)+1) (C+1):=by
    intro l hl v vp vm
    simp only [Nat.zero_add,step]
    by_cases small:l≤m
    · rw [first l small (fun x i=>contact (x*v i))]
      linarith only [tests0 l small v vp vm]
    · obtain rfl:l=m+1:=by omega
      rw [Finset.sum_range_succ,first m le_rfl (fun x i=>contact (x*v i))]
      have one:contact (s m*v m)≤1:=sub_le_self _ (sq_nonneg _)
      linarith only [one,tests0 m le_rfl v vp vm]
  obtain ⟨D⟩:=liftLimit (U:=3*F) (n:=m+1) (F:=F) (C:=C+1) (J:=J) s (fun i=>by
    dsimp only [s];split_ifs with h e
    · exact ⟨(bd i h).1,(bd i h).2.trans (by linarith only [low,ap.le])⟩
    · exact ⟨a1,by linarith only [low,ap.le]⟩
    · exact ⟨by linarith only [low,a1],le_rfl⟩) q (lt_of_le_of_lt (by linarith only [top]) cap)
    (by convert limit using 2; ring) (ap.trans_le low) mass last cert
  exact ⟨⟨F,low,top,D⟩⟩

lemma source (a1:1≤A) (c0:0≤C) (q:16≤Q) (cq:C+1≤Q)
    (cap:3*((C+1)*A)<Q^(J+1)) : Nonempty (Source A C Q J):=by
  apply sourceLimit a1 c0 q _ cap
  convert axis_price q (by linarith only [c0]:0≤C+1) cq using 2; ring

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource

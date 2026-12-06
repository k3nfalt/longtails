import LongTails.Proofs.SeparableLogisticVirtualFace.Clock
import LongTails.Algorithms.SeparableLogisticVirtualFace

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiniteFace LongTails.Proofs.SeparableLogisticTrajectory
open scoped Classical
open LongTails.Proofs.SeparableLogisticIntervals
open LongTails.Algorithms.SeparableLogisticVirtualFace

namespace LongTails.Proofs.SeparableLogisticVirtualFace
noncomputable section
variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

lemma tooDeep {n c d:ℝ} (np:4<n) (ds:root n c<d) (sp:0≤c-d+1):
    (c-d+1)*(3*(n-d+17*(c-d)+19)+2)<n/2-2:=by
  let b:=3*(n-c)+5
  let s:=c-d+1
  let h:=Real.sqrt (b^2+108*(n-4))
  have hp:0<h:=Real.sqrt_pos.mpr (by nlinarith only [sq_nonneg b,np])
  have hs:h^2=b^2+108*(n-4):=Real.sq_sqrt (by nlinarith only [sq_nonneg b,np])
  change c+1+(b-h)/108<d at ds
  have lt:108*s+b<h := by dsimp only [s];linarith only [ds]
  by_cases hn:0≤108*s+b
  · have sq:= (sq_lt_sq₀ hn hp.le).mpr lt
    dsimp only [s,b] at sq hs; nlinarith only [sq,hs]
  · have prod:=mul_nonpos_of_nonneg_of_nonpos sp (not_le.mp hn).le
    dsimp only [s,b] at prod; nlinarith only [prod,sq_nonneg (c-d+1),np]

lemma counted (R:Run E I) (F:ℝ) (fp:1≤F) (b d:ℕ) (slot:64*feeOf F≤b)
    (done:∀t∈R.dates,atDate R F t d=t):
    R.dates.card ≤ (1+(R.K+1)*b)^d := by
  let lab:=fun(t:R.dates)(i:Fin d)=>record (tag R F) R.dates t.val i.val
  have good(t:R.dates)(i:Fin d)(l:Label)(h:lab t i=some l):
      l.level≤R.K ∧ l.slot<b ∧ l.fee=feeOf F := by
    let s:=atDate R F t.val i.val
    have st:s<t.val:=by
      apply lt_of_le_of_ne (starts_le _ t.property _)
      intro eq
      change s=t.val at eq
      change (if t.val=s then none else some _) = _ at h
      rw [ite_eq_left eq.symm] at h;contradiction
    change (if t.val=s then none else some _) = some l at h
    rw [ite_eq_right st.ne'] at h
    obtain rfl:=Option.some.inj h
    refine ⟨?_,(slot_band R.mp (R.dose_min st (R.member t.property).1.le) fp).2.trans_le slot,rfl⟩
    apply level_mono R.mp
    have o:=total_mono R.x R.B (R.member t.property).1.le
    have nn:0≤total R.x R.B s:=Finset.sum_nonneg fun _ _=>coeff_nonneg ..
    change total R.x R.B t.val-total R.x R.B s ≤ total R.x R.B R.T;linarith only [o,nn]
  let enc:=fun(t:R.dates)(i:Fin d)=> match h:lab t i with
    | none=> (none:Option (Fin (R.K+1) × Fin b))
    | some l=>some (⟨l.level,Nat.lt_succ_of_le (good t i l h).1⟩,⟨l.slot,(good t i l h).2.1⟩)
  have read(t:R.dates)(i:Fin d): (enc t i).map
      (fun p:Fin (R.K+1)×Fin b=>(⟨p.1.val,feeOf F,p.2.val⟩:Label))=lab t i := by
    dsimp only [enc]
    split
    next h=>simp [h]
    next l h=>
      apply Eq.trans _ h.symm; simp only [Option.map_some,Option.some.injEq]
      have v:= (good t i l h).2.2;cases l;simp_all
  have inj:Function.Injective enc:=by
    intro t v same
    apply Subtype.ext
    apply same_date (tag R F) (done _ t.property) (done _ v.property)
    intro j jd
    let i:Fin d:=⟨j,jd⟩
    change lab t i=lab v i
    rw [←read t i,←read v i,congrFun same i]
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Nat.add_comm 1] using Fintype.card_le_of_injective enc inj

lemma ledger (R:Run E I) (u:E) {c:ℝ} (cp:1≤c) (un:‖u‖^2≤c) (sep:∀i,1≤⟪u,R.x i⟫)
    (w:∀s<R.T,(Fintype.card I:ℝ)/R.B≤∑i,weight R.x R.B s i)
    (base:5≤(Fintype.card I:ℝ)) (U:total R.x R.B R.T≤8*Fintype.card I*c)
    {J:ℕ} (bins:R.K≤J) : R.T<bound (Fintype.card I) c J := by
  let n:ℝ:=Fintype.card I
  let d:=rank n c
  let F:=8*n*c^2
  have c0:0≤c:=zero_le_one.trans cp
  have n0:0≤n:=Nat.cast_nonneg _
  have n5:5≤n:=base
  have sqc:1≤c^2:=one_le_pow₀ cp
  have fp:4≤F:=by dsimp only [F];nlinarith only [n5,mul_le_mul_of_nonneg_left sqc n0]
  have rmax:root n c≤c+1:=by
    let b:=3*(n-c)+5
    have z:b≤Real.sqrt (b^2+108*(n-4)):=by
      apply le_trans (le_abs_self _)
      rw [←Real.sqrt_sq_eq_abs];apply Real.sqrt_le_sqrt;linarith only [n5]
    change c+1+(b-Real.sqrt (b^2+108*(n-4)))/108≤c+1
    linarith only [z]
  have du:(d:ℝ)≤c+2:=by
    by_cases h:0≤root n c
    · have z:=(Nat.floor_le h).trans rmax
      dsimp only [d,rank];push_cast;linarith only [z]
    · have z:⌊root n c⌋₊=0:=Nat.floor_eq_zero.mpr (by linarith only [lt_of_not_ge h])
      dsimp only [d,rank];rw [z];simp;linarith only [cp]
  have dF:(d:ℝ)^2≤F:=by
    have z:=pow_le_pow_left₀ (Nat.cast_nonneg d) du 2
    have q:0≤(c-1)*(c+1):=mul_nonneg (sub_nonneg.mpr cp) (by linarith only [cp])
    dsimp only [F]
    nlinarith only [z,q,cp,mul_le_mul_of_nonneg_right n5 (sq_nonneg c),sq_nonneg (c-1)]
  have cap:c*total R.x R.B R.T≤F:=by
    dsimp only [F,n];nlinarith only [mul_le_mul_of_nonneg_left U c0]
  have done(t:ℕ)(ht:t∈R.dates):atDate R F t d=t:=by
    apply depth R F u (zero_lt_one.trans_le cp) un sep (Nat.zero_lt_succ _) dF (by linarith only [fp])
      fp (by linarith only [base]) cap w _ ht
    intro sp
    apply tooDeep (by linarith only [base])
    · dsimp only [d,rank,n];push_cast;exact Nat.lt_floor_add_one _
    · exact sp
  have f1:1≤F:=by linarith only [fp]
  have m:= (roundFee f1).2
  have b:64*feeOf F≤⌈1024*n*c^2⌉₊:=by
    have h : 64*(feeOf F:ℝ) ≤ 1024*n*c^2 := by dsimp only [F] at m;linarith only [m]
    exact_mod_cast h.trans (Nat.le_ceil _)
  have dates := counted R F f1 _ d b done
  have days:=physical R
  have z:=Nat.ceil_mono (mul_le_mul_of_nonneg_left U (show 0≤(2:ℝ) by norm_num))
  rw [show 2*(8*Fintype.card I*c)=16*Fintype.card I*c by ring] at z
  apply Nat.lt_succ_of_le (days.trans (Nat.add_le_add z (dates.trans _)))
  exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right bins 1)) 1) d

end

end LongTails.Proofs.SeparableLogisticVirtualFace

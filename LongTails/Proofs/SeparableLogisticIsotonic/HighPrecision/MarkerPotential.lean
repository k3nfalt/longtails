import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.WordLength

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.MarkerPrice
open PrefixPrice

lemma crossing {a:ℕ→ℝ} {n:ℕ} (mp:0<mass a n) :
    ∃k<n,mass a k<2*mass a n/3 ∧ 2*mass a n/3≤mass a (k+1) := by
  classical
  let p:=fun j:ℕ=>2*mass a n/3≤mass a j
  have yes:p n:=by dsimp [p];linarith
  let i:=Nat.find (show ∃j,p j from ⟨n,yes⟩)
  have hi:p i:=Nat.find_spec _
  have cap:i≤n:=Nat.find_min' _ yes
  have nz:i≠0:=by
    intro bad
    change 2*mass a n/3≤mass a i at hi
    rw [bad,show mass a 0=0 by simp [mass]] at hi
    linarith
  obtain ⟨k,ek⟩:=Nat.exists_eq_succ_of_ne_zero nz
  change 2*mass a n/3≤mass a i at hi
  rw [ek] at hi
  refine ⟨k,by omega,?_,hi⟩
  exact lt_of_not_ge (Nat.find_min (show ∃j,p j from ⟨n,yes⟩) (show k < i by omega))

lemma marker {a:ℕ→ℝ} {i n:ℕ} (unit:∀j<n,1≤a j) (inside:i<n)
    {U M:ℝ} (ue:U=mass a (i+1)) (me:M=mass a n) (heavy:3*U/4≤a i) :
    let x:=mass a i/M
    0≤x ∧ x≤1/4 ∧ 1+2*x*(1-x)≤test a (fun _=>1/U) (i+1) := by
  let B:=mass a i
  let w:=a i
  have wp:1≤w:=unit i inside
  have b0:0≤B:=(Nat.cast_nonneg i).trans (len (fun j hj=>unit j (hj.trans inside)))
  have e:U=B+w:=by simp [ue,B,w,mass,Finset.sum_range_succ]
  have up:0<U:=by linarith only [e,wp,b0]
  have um:U≤M:=ue ▸ me ▸ mn unit (by omega) le_rfl
  have mp:=up.trans_le um
  have e0:area a i≤B^2:=by
    unfold area B mass
    apply Finset.sum_sq_le_sq_sum_of_nonneg;intro j h
    exact zero_le_one.trans (unit j ((Finset.mem_range.mp h).trans inside))
  have e1:area a (i+1)≤B^2+w^2:=by simp only [area,Finset.sum_range_succ] at *;linarith only [e0]
  have p:=constant a (i+1) up
  rw [←ue] at p
  let y:=B/U
  let x:=B/M
  have y0:0≤y:=div_nonneg b0 up.le
  have y4:y≤1/4:=by apply (div_le_iff₀ up).mpr;linarith only [e,heavy]
  have x0:0≤x:=div_nonneg b0 mp.le
  have xy:x≤y:=div_le_div_of_nonneg_left b0 up um
  have yy:y*U=B:=div_mul_cancel₀ _ up.ne'
  have rise:2*x*(1-x)≤2*y*(1-y):=by nlinarith only [mul_nonneg (sub_nonneg.mpr xy) (show 0≤1-x-y by linarith),xy,y4]
  refine ⟨x0,xy.trans y4,(add_le_add_right rise 1).trans ?_⟩
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos up)).mp
  have w2:w^2=(U-B)^2:=by rw [e];ring
  nlinarith only [p,e1,w2,congrArg (fun z:ℝ=>z^2) yy,congrArg (fun z:ℝ=>U*z) yy]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.MarkerPrice

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.MarkerPrice
open PrefixPrice

lemma zeroMarker {M V R u C D:ℝ} (v:V≤M) (r:2≤R) (u0:0≤u) (c0:0≤C) (fee:1≤D) :
    1+5*weight R u V (C-D)≤5*weight R u M C := by
  have rp:0<R:=by linarith
  have r1:1≤R:=by linarith
  have wf:1≤weight R u M C:=one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (le_max_left ..) u0) (Real.one_le_rpow r1 c0)
  have l:2*weight R u V (C-D)≤weight R u M C:=by
    have vv:=Real.rpow_le_rpow (zero_le_one.trans (le_max_left 1 V)) (max_le_max_left (1:ℝ) v) u0
    have rc:=Real.rpow_le_rpow_of_exponent_le r1 (show 1+(C-D)≤C by linarith)
    rw [Real.rpow_add rp,Real.rpow_one] at rc
    unfold weight
    have d:=mul_le_mul_of_nonneg_right r (Real.rpow_nonneg rp.le (C-D))
    nlinarith only [mul_le_mul_of_nonneg_left (d.trans rc) (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 V)) u),mul_le_mul_of_nonneg_right vv (Real.rpow_nonneg rp.le C)]
  linarith only [wf,l]

lemma refined {R u:ℝ} (rp:2≤R) (up:0≤u)
    (flat:(2/3:ℝ)^u+(1/3:ℝ)^u*R^(-(5/4:ℝ))≤1)
    (markerCost:∀x:ℝ,0<x→x≤1/4→x^u+R^(-(1+2*x*(1-x)))≤1)
    (n:ℕ) (a:ℕ→ℝ) (H C:ℝ) (unit:∀i<n,1≤a i) (hp:0<H) (cap:mass a n≤H)
    (all:booked a n H C) :
    (n:ℝ)+1 ≤ 5*weight R u (mass a n) C := by
  have r1:1≤R:=by linarith
  induction n using Nat.strong_induction_on generalizing a H C with
  | h n ih =>
    let M:=mass a n
    have c0:0≤C:=by simpa [test] using all 0 (Nat.zero_le _) (fun _=>1/H) monotone_const (fun _=>le_rfl)
    have L:=len unit
    by_cases little:M≤4
    · have one:1≤weight R u M C:=one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (le_max_left ..) up) (Real.one_le_rpow r1 c0)
      change (n:ℝ)≤M at L
      linarith only [little,one,L]
    have big:4<M:=lt_of_not_ge little
    obtain ⟨k,kn,lo,hi⟩:=crossing (a:=a) (n:=n) (show 0<mass a n by change 0<M;linarith)
    let P:=mass a (k+1)
    change mass a k<2*M/3 at lo
    change 2*M/3≤P at hi
    have Pp:0<P:=by linarith
    have PM:P≤M:=mn unit (by omega) (le_refl n)
    have left (i:ℕ) (il:i<n) :
        (i:ℝ)+1≤5*weight R u (mass a i) C :=
      ih i il a H C (fun t ht=>unit t (ht.trans il)) hp ((mn unit il.le (le_refl n)).trans cap)
        (fun m hm=>all m (hm.trans il.le))
    have split (i:ℕ) (il:i<n) {Q:ℝ} (qp:0<Q) (qc:Q≤H) (vc:M-mass a (i+1)≤Q) :
        (n:ℝ)+1≤((i:ℝ)+1)+5*weight R u (M-mass a (i+1)) (C-test a (fun _=>1/Q) (i+1)) := by
      let t:=n-(i+1)
      have e:i+1+t=n:=by dsimp only [t];omega
      have te:mass (fun b=>a (i+1+b)) t=M-mass a (i+1):=by rw [tailMass,e]
      have tail:=ih t (show t<n by dsimp only [t];omega) (fun b=>a (i+1+b)) Q _
        (fun b hb=>unit _ (by omega)) qp (te ▸ vc) (raise all (by omega : i+1≤n) qp qc)
      rw [te] at tail
      have index:(n:ℝ)=(i:ℝ)+1+(t:ℝ):=by exact_mod_cast e.symm
      linarith only [tail,index]
    have cut (i:ℕ) (il:i<n) {Q:ℝ} (qp:0<Q) (qc:Q≤H) (vc:M-mass a (i+1)≤Q) :
        (n:ℝ)+1≤5*(weight R u (mass a i) C+weight R u (M-mass a (i+1)) (C-test a (fun _=>1/Q) (i+1))) := by
      rw [mul_add];exact (split i il qp qc vc).trans (add_le_add (left i il) le_rfl)
    by_cases normal:∀i<k+1,a i≤(1-(1/4:ℝ))*P
    · have fee:=flatFee (eq:=rfl) Pp (fun i hi=>unit i (by omega)) normal
      have V:M-P≤P:=by linarith
      apply (cut k kn Pp (PM.trans cap) V).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine pack (M:=M) r1 up (by linarith only [big]) (by norm_num : 0≤(2/3:ℝ)) (by norm_num : 0≤(1/3:ℝ)) ?_ ?_ fee ?_
      · exact max_le (by linarith only [big]) (by linarith only [lo])
      · exact max_le (by linarith only [big]) (by change M-P≤_;linarith only [hi])
      · convert flat using 2; norm_num
    · push Not at normal
      obtain ⟨w,wk,heavy⟩:=normal
      have wn:w<n:=by omega
      let U:=mass a (w+1)
      let x:=mass a w/M
      have uP:U≤P:=mn unit (by omega) (by omega)
      have uM:=uP.trans PM
      have b0:0≤mass a w:=(Nat.cast_nonneg w).trans (len (fun i hi=>unit i (hi.trans wn)))
      have ue:U=mass a w+a w:=by simp [U,mass,Finset.sum_range_succ]
      have half:M/2≤U:=by linarith only [hi,heavy,ue,b0]
      have pu:0<U:=by linarith
      have reserve:=marker unit wn (U:=U) (M:=M) rfl rfl (by linarith only [uP,heavy])
      obtain ⟨x0,x4,fee⟩:=reserve
      change 0≤x at x0
      change x≤1/4 at x4
      change 1+2*x*(1-x)≤_ at fee
      have vd:M-U≤U:=by linarith only [half]
      by_cases wz:w=0
      · have xz:x=0:=by simp [x,mass,wz]
        rw [xz] at fee;norm_num at fee
        have cut0:=split w wn pu (uM.trans cap) vd
        have zw:(w:ℝ)=0:=by exact_mod_cast wz
        rw [zw,zero_add] at cut0
        apply cut0.trans
        exact zeroMarker (by change M-U≤M;linarith only [pu]) rp up c0 (by simpa only [one_div] using fee)
      · have one:(1:ℝ)≤w:=by exact_mod_cast (show 1≤w by omega)
        have wb:1≤mass a w:=one.trans (len (fun i hi=>unit i (hi.trans wn)))
        have mp:0<M:=by linarith
        have xp:0<x:=div_pos (zero_lt_one.trans_le wb) mp
        have xe:x*M=mass a w:=div_mul_cancel₀ _ mp.ne'
        apply (cut w wn pu (uM.trans cap) vd).trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine pack (M:=M) r1 up mp.le x0 zero_le_one ?_ ?_ fee ?_
        · rw [xe,max_eq_right wb]
        · rw [one_mul];exact max_le (by linarith only [big]) (by change M-U≤_;linarith only [pu])
        · simpa only [Real.one_rpow,one_mul] using markerCost x xp x4
end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.MarkerPrice

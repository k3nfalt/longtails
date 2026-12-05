import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PrefixTests

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PrefixPrice

noncomputable def weight (R u M C : ℝ) := (max 1 M)^u * R^C

lemma pack {R u M C D f g e U V : ℝ} (rp:1≤R) (up:0≤u) (mp:0≤M)
    (fp:0≤f) (gp:0≤g) (left:max 1 U≤f*M) (right:max 1 V≤g*M)
    (charge:e≤D) (sum:f^u+g^u*R^(-e)≤1) :
    weight R u U C+weight R u V (C-D)≤weight R u M C := by
  have pos:0<R:=lt_of_lt_of_le zero_lt_one rp
  have l:=Real.rpow_le_rpow (le_max_left 1 U |>.trans' zero_le_one) left up
  have r:=Real.rpow_le_rpow (le_max_left 1 V |>.trans' zero_le_one) right up
  rw [Real.mul_rpow fp mp] at l
  rw [Real.mul_rpow gp mp] at r
  have h:=Real.rpow_le_rpow_of_exponent_le rp (show C-D≤C+(-e) by linarith)
  rw [Real.rpow_add pos] at h
  unfold weight
  calc
    _ ≤ (f^u*M^u)*R^C+(g^u*M^u)*(R^C*R^(-e)) :=
      add_le_add (mul_le_mul_of_nonneg_right l (Real.rpow_nonneg pos.le _))
        (mul_le_mul r h (Real.rpow_nonneg pos.le _) (mul_nonneg (Real.rpow_nonneg gp _) (Real.rpow_nonneg mp _)))
    _ = (f^u+g^u*R^(-e))*(M^u*R^C) := by ring
    _ ≤ 1*(M^u*R^C) := mul_le_mul_of_nonneg_right sum (by positivity)
    _ ≤ _ := by rw [one_mul];exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow mp (le_max_right ..) up) (by positivity)

lemma potential {δ R u : ℝ} (dp:0<δ) (ds:δ≤1/4) (rp:1≤R) (up:0≤u)
    (flat:(1/2:ℝ)^u*(1+R^(-(1+δ)))≤1) (pivot:δ^u+R^(-(1-4*δ^2))≤1)
    (n:ℕ) (a:ℕ→ℝ) (H C:ℝ) (unit:∀i<n,1≤a i) (hp:0<H) (cap:mass a n≤H)
    (all:booked a n H C) :
    (n:ℝ)+1 ≤ (2/δ+1)*weight R u (mass a n) C := by
  induction n using Nat.strong_induction_on generalizing a H C with
  | h n ih =>
    let M:=mass a n
    have c0:0≤C:=by simpa [test] using all 0 (Nat.zero_le _) (fun _=>1/H) monotone_const (fun _=>le_rfl)
    have mult:0≤2/δ+1:=by positivity
    have L:=len unit
    by_cases little:M≤2/δ
    · have one:1≤weight R u M C:=by
        unfold weight
        exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (le_max_left ..) up) (Real.one_le_rpow rp c0)
      have b: (n:ℝ)+1≤2/δ+1:=by dsimp only [M] at little;linarith only [L,little]
      exact b.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left one mult)
    have large:2/δ<M:=lt_of_not_ge little
    have deltaM:2<δ*M:=by have z:=(div_lt_iff₀ dp).mp large;linarith only [z,mul_comm M δ]
    have two:2<M:=by
      have h : 2≤2/δ := (le_div_iff₀ dp).mpr (by linarith)
      exact h.trans_lt large
    obtain ⟨k,kn,lo,hi⟩:=median (a:=a) (n:=n) (show 0<mass a n by change 0<M;linarith)
    let P:=mass a (k+1)
    change mass a k<M/2 at lo
    change M/2≤P at hi
    have Pp:0<P:=by linarith
    have PM:P≤M:=mn unit (by omega) (le_refl n)
    have left (i:ℕ) (il:i<n) :
        (i:ℝ)+1≤(2/δ+1)*weight R u (mass a i) C :=
      ih i il a H C (fun t ht=>unit t (ht.trans il)) hp ((mn unit il.le (le_refl n)).trans cap)
        (fun m hm=>all m (hm.trans il.le))
    have cut (i:ℕ) (il:i<n) {Q:ℝ} (qp:0<Q) (qc:Q≤H) (vc:M-mass a (i+1)≤Q) :
        (n:ℝ)+1≤(2/δ+1)*(weight R u (mass a i) C+
          weight R u (M-mass a (i+1)) (C-test a (fun _=>1/Q) (i+1))) := by
      let t:=n-(i+1)
      have e:i+1+t=n:=by dsimp only [t];omega
      have te:mass (fun b=>a (i+1+b)) t=M-mass a (i+1):=by rw [tailMass,e]
      have tail:=ih t (show t<n by dsimp only [t];omega) (fun b=>a (i+1+b)) Q _
        (fun b hb=>unit _ (by omega)) qp (te ▸ vc) (raise all (by omega : i+1≤n) qp qc)
      rw [te] at tail
      have index:(n:ℝ)=(i:ℝ)+1+(t:ℝ):=by exact_mod_cast e.symm
      rw [mul_add];linarith only [tail,left i il,index]
    by_cases normal:∀i<k+1,a i≤(1-δ)*P
    · have fee:=flatFee (eq:=rfl) Pp (fun i hi=>unit i (by omega)) normal
      have V:M-P≤P:=by linarith
      apply (cut k kn Pp (PM.trans cap) V).trans
      apply mul_le_mul_of_nonneg_left _ mult
      refine pack (M:=M) rp up (by linarith only [two]) (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ)) ?_ ?_ fee ?_
      · exact max_le (by linarith only [two]) (by linarith only [lo])
      · exact max_le (by linarith only [two]) (by change M-P≤_;linarith only [hi])
      · linarith only [flat, mul_add ((1/2:ℝ)^u) 1 (R^(-(1+δ))),mul_one ((1/2:ℝ)^u)]
    · push Not at normal
      obtain ⟨w,wk,big⟩:=normal
      have wn:w<n:=by omega
      let U:=mass a (w+1)
      let V:=M-U
      let Q:=max U V
      have w0:0≤mass a w:=(Nat.cast_nonneg w).trans (len (fun i hi=>unit i (hi.trans wn)))
      have Ueq:U=mass a w+a w:=by simp [U,mass,Finset.sum_range_succ]
      have uP:U≤P:=mn unit (by omega) (by omega)
      have uM:=uP.trans PM
      have pre:mass a w≤δ*M:=by nlinarith only [Ueq,big,uP,mul_le_mul_of_nonneg_left PM dp.le]
      have half:(1-δ)*(M/2)≤U:=by nlinarith only [big,Ueq,w0,mul_le_mul_of_nonneg_left hi (show 0≤1-δ by linarith)]
      have qp:0<Q:=by dsimp only [Q];exact lt_of_lt_of_le (show 0<U by nlinarith only [half,two,mul_le_mul_of_nonneg_right ds (show 0≤M/2 by linarith)]) (le_max_left ..)
      have qc:Q≤M:=max_le uM (by dsimp only [V];linarith only [w0,Ueq,unit w wn])
      have fee := pivotFee (eq:=rfl) qp (fun i (hi:i<w+1)=>unit i (by omega)) (le_max_left U V) (by
        change Q-U≤2*δ*Q
        rcases le_total V U with vu|uv
        · rw [show Q=U from max_eq_left vu];linarith only [mul_nonneg dp.le (show 0≤U from (w0.trans (by linarith only [Ueq,unit w wn])))]
        · rw [show Q=V from max_eq_right uv]
          change U≤M-U at uv
          dsimp only [V];nlinarith only [half,mul_le_mul_of_nonneg_left uv dp.le])
      apply (cut w wn qp (qc.trans cap) (le_max_right U V)).trans
      apply mul_le_mul_of_nonneg_left _ mult
      refine pack (M:=M) rp up (by linarith only [two]) dp.le zero_le_one ?_ ?_ fee ?_
      · exact max_le (by linarith only [deltaM]) pre
      · rw [one_mul];exact max_le (by linarith only [two]) (by change M-U≤M;linarith only [Ueq,w0,unit w wn])
      · simpa only [Real.one_rpow,one_mul] using pivot

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PrefixPrice

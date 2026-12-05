import LongTails.Proofs.SeparableLogisticIsotonic.CutTariffCells

namespace LogisticRenewal.MassCells
open LogisticRenewal.Motif LogisticRenewal.Thermal LogisticRenewal.Isotonic
open LongTails.Proofs.SeparableLogisticIsotonic CutTree
noncomputable section
lemma single_grid {M:ℕ} {A C D x L:ℝ} (A1:1≤A) (C1:1≤C) (x1:1≤x) (D1:1≤D)
    (top:x^M=C*A) (mp:0<M) (room:(M:ℝ)*(4*D+16)+2≤C-D)
    (lp:1≤L) (liquid:x≤L*W x D):
    W A C≤((M+1:ℕ):ℝ)*(⌈C⌉₊+2:ℕ)*16*L*W (2*(C+4)^4*C*A) (C-D):=by
  classical
  let N:=envelope A C
  have cn:=zero_le_one.trans C1
  obtain ⟨b,bounds,all⟩:=Balance.extremum (A:=A) cn
  let a i:=if i<N then b i else 1
  have same i (hi:i<N):a i=b i:=ite_eq_left hi
  have one i:1≤a i:=by
    by_cases h:i<N
    · exact (same i h).symm ▸ (bounds i h).1
    · simp only [a,ite_eq_right h,le_refl]
  have size i (hi:i<N):a i≤A:=(same i hi).symm ▸ (bounds i hi).2
  have cert j (hj:j≤N) (v:ℕ→ℝ) (vp:∀i,0<v i) (vm:Monotone v):
      ∑i∈Finset.range j,contact (a i*v i)≤C:=by
    convert all j hj v vp vm using 1
    exact Finset.sum_congr rfl (fun i hi=>by rw [same i ((Finset.mem_range.mp hi).trans_le hj)])
  have nn i:=zero_le_one.trans (one i)
  have ap:=zero_lt_one.trans_le A1
  have pay:=cert N le_rfl (fun _=>1/A) (fun _=>one_div_pos.mpr ap) monotone_const
  have total:totalMass a N≤C*A:=by
    have each i (hi:i∈Finset.range N):a i/A≤contact (a i*(1/A)):=by
      have u:0≤a i/A:=div_nonneg (nn i) ap.le
      have v:a i/A≤1:=(div_le_one ap).mpr (size _ (Finset.mem_range.mp hi))
      unfold contact;rw [←div_eq_mul_one_div];nlinarith only [mul_nonneg u (sub_nonneg.mpr v)]
    have h:=(Finset.sum_le_sum each).trans pay
    rw [←Finset.sum_div] at h;exact (div_le_iff₀ ap).mp h
  let I:=Finset.range (M+1)×ˢFinset.range (⌈C⌉₊+2)
  have lab i (hi:i∈Finset.range N):∃k∈I,serves a i M x C D k:=by
    have le: i≤N:=(Finset.mem_range.mp hi).le
    exact label nn A1 C1 D1 top mp room (cert _ le) ((total_mono nn le).trans total)
  let f i:=if hi:i∈Finset.range N then (lab i hi).choose else (0,0)
  have good i (hi:i∈Finset.range N): f i∈I ∧ serves a i M x C D (f i):=by
    dsimp only [f];rw [dite_eq_left hi];exact (lab i hi).choose_spec
  have cd:1≤C-D:=by
    have nz:0≤(M:ℝ)*(4*D+16):=by positivity
    linarith only [nz,room]
  have count (k:ℕ×ℕ) (_:k∈I):
      (((Finset.range N).filter (fun i=>f i=k)).card:ℝ)≤16*L*W (2*(C+4)^4*C*A) (C-D):=by
    apply fiber_bound one A1 C1 x1 D1 cd top lp liquid total size cert k
    · exact fun i hi=>(Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
    · intro i hi;obtain ⟨mem,eq⟩:=Finset.mem_filter.mp hi;simpa only [←eq] using (good i mem).2
  have eq:=Finset.card_eq_sum_card_fiberwise (fun i hi=>(good i hi).1)
  have bound:=Finset.sum_le_sum count
  rw [←Nat.cast_sum,←eq,Finset.card_range] at bound
  simp only [Finset.sum_const,nsmul_eq_mul,I,Finset.card_product,Finset.card_range,Nat.cast_mul] at bound
  change (N:ℝ)≤_
  convert bound using 1;ring
end
end LogisticRenewal.MassCells

namespace LogisticRenewal.MassCells
open LogisticRenewal.Motif LogisticRenewal.Thermal LogisticRenewal.Isotonic
open LongTails.Proofs.SeparableLogisticIsotonic CutTree
noncomputable section
lemma sensitivity {A C D:ℝ} (A1:1≤A) (D16:16≤D) (bulk:256*D≤C) (size:2^20*Real.log (C*A)≤C):
    W A C≤2^24*(C+4)^3*Real.exp (2^20*D*(Real.log (C*A)/C)*Real.sqrt (Real.log (C*A)/C))*
      W (2*(C+4)^4*C*A) (C-D):=by
  let M:=⌊C/(16*D)⌋₊
  let z:=Real.log (C*A)
  let s:=z/M
  let w:=z/C
  let p:=2^20*D*w*Real.sqrt w
  have C1:1≤C:=by linarith
  have cp:=zero_lt_one.trans_le C1
  have dp:0<D:=by linarith
  have ca:0<C*A:=by positivity
  have z0:0≤z:=Real.log_nonneg (one_le_mul_of_one_le_of_one_le C1 A1)
  have w0:0≤w:=div_nonneg z0 cp.le
  have dpos:0<16*D:=by positivity
  have upper:(M:ℝ)≤C/(16*D):=Nat.floor_le (by positivity)
  have lower:C/(16*D)<(M:ℝ)+1:=Nat.lt_floor_add_one _
  have lowM:C≤32*D*M:=by nlinarith only [(div_lt_iff₀ dpos).mp lower,bulk,D16]
  have mp:0<M:=by
    by_contra! h
    have :M=0:=by omega
    rw [this,Nat.cast_zero,mul_zero] at lowM;linarith
  have mr:0<(M:ℝ):=Nat.cast_pos.mpr mp
  have mc:(M:ℝ)≤C:=(upper.trans ((div_le_self cp.le (by linarith))))
  have room:(M:ℝ)*(4*D+16)+2≤C-D:=by
    have cmp:=mul_le_mul_of_nonneg_left (show 4*D+16≤5*D by linarith) mr.le
    nlinarith only [cmp,(le_div_iff₀ dpos).mp upper,bulk,D16]
  have s0:0≤s:=div_nonneg z0 mr.le
  have smax:s≤32*D*w:=by
    have cmp:=mul_le_mul_of_nonneg_right lowM z0
    dsimp only [s,w];rw [div_le_iff₀ mr]
    field_simp [cp.ne'];nlinarith only [cmp]
  have u0:0≤s/D:=div_nonneg s0 dp.le
  let u:=4*Real.sqrt (s/D)
  have u2:u^2*D=16*s:=by dsimp only [u];rw [mul_pow,Real.sq_sqrt u0];field_simp;ring
  have wBound:w≤1/2^20:=by
    dsimp only [w,z];rw [div_le_iff₀ cp];linarith only [size]
  have uBound:u≤1/16:=by
    have b:s≤(32/2^20)*D:=(smax.trans (by nlinarith only [mul_le_mul_of_nonneg_left wBound dp.le]))
    have d:u^2≤1/16^2:=by
      apply le_of_mul_le_mul_right (a:=D) _ dp
      nlinarith only [u2,b,dp]
    nlinarith only [d,sq_nonneg (u-1/16)]
  have uCmp:u≤32*Real.sqrt w:=by
    have t:s/D≤32*w:=(div_le_iff₀ dp).mpr (by linarith only [smax,mul_assoc 32 D w,mul_comm D w,mul_assoc 32 w D])
    have ub':Real.sqrt (s/D)≤Real.sqrt (64*w):=Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤64),show Real.sqrt 64=8 by norm_num] at ub'
    dsimp only [u];linarith only [ub']
  have un:0≤u:=by dsimp [u];positivity
  have pn:0≤p:=by dsimp [p];positivity
  have bill:2*s*u≤p:=by
    have v:=mul_le_mul smax uCmp un (by positivity)
    dsimp only [p]
    nlinarith only [v,mul_nonneg (mul_nonneg dp.le w0) (Real.sqrt_nonneg w)]
  have exp1:1≤Real.exp s:=Real.one_le_exp s0
  have B:1≤W (Real.exp s) D:=Nat.one_le_cast.mpr (Balance.one exp1 (by linarith))
  let L:=8192*Real.exp p
  have lp:1≤L:=by dsimp only [L];linarith only [Real.one_le_exp pn]
  have cost:Real.exp s≤L*W (Real.exp s) D:=by
    by_cases large:8≤s
    · have sp:0<s:=by linarith
      have up:0<u:=by dsimp only [u];positivity
      have afford:2*s*(1+1/u)^2≤D:=by
        rw [show 1+1/u=(u+1)/u by field_simp,div_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos up)]
        have sq:(u+1)^2≤4:=by nlinarith only [mul_self_le_mul_self (by linarith : 0≤u+1) (by linarith : u+1≤2)]
        nlinarith only [mul_le_mul_of_nonneg_left sq s0,u2,s0]
      apply (CutLiquid.liquid large up uBound afford).trans
      dsimp only [L];gcongr
      have ex:=Real.exp_le_exp.mpr bill;linarith only [ex,Real.exp_pos p]
    · have e:Real.exp s≤8192:=by
        have h:=Real.exp_le_exp.mpr (le_of_not_ge large)
        rw [show (8:ℝ)=((8:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul] at h
        have en:Real.exp 1≤3:=by linarith only [Real.exp_one_lt_d9]
        exact h.trans ((pow_le_pow_left₀ (Real.exp_pos _).le en 8).trans (by norm_num))
      have l:8192≤L:=by dsimp [L];linarith only [Real.one_le_exp pn]
      exact (e.trans l).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left B (zero_le_one.trans lp))
  have top:(Real.exp s)^M=C*A:=by rw [←Real.exp_nat_mul];dsimp only [s,z];rw [show (M:ℝ)*(Real.log (C*A)/M)=Real.log (C*A) by field_simp,Real.exp_log ca]
  have raw:=single_grid A1 C1 exp1 (show 1≤D by linarith) top mp room lp cost
  have mc':(↑(M+1:ℕ):ℝ)≤C+4:=by push_cast;linarith
  have cc':(↑(⌈C⌉₊+2:ℕ):ℝ)≤C+4:=by push_cast;linarith only [Nat.ceil_lt_add_one cp.le]
  apply raw.trans
  change _≤2^24*(C+4)^3*Real.exp p*_
  dsimp only [L]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [show ∀ a:ℝ,a*(8192*Real.exp p)=a*8192*Real.exp p by intro a;ring]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have zc:1≤C+4:=by linarith
  nlinarith only [mul_le_mul mc' cc' (Nat.cast_nonneg _) (by linarith : 0≤C+4),
    mul_le_mul_of_nonneg_left zc (by positivity : 0≤(C+4)^2),sq_nonneg (C+4)]
end
end LogisticRenewal.MassCells

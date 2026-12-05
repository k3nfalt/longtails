import LongTails.Proofs.SeparableLogisticThreeSampleTime
import LongTails.Proofs.SeparableLogisticPivotClock

namespace LongTails.Proofs.SeparableLogisticCorrectedTime

open SeparableLogisticThreeSampleTime (epochs pairs tail noise depth rounds)
open SeparableLogisticThreeSampleModerate (cutoff)
open SeparableLogisticMixedPivots (lower)
open SeparableLogisticMixedStages (Timing)

noncomputable def tolerance (τ : ℝ) (J : ℕ) := τ/(128*((J:ℝ)+1))

lemma count {δ N c L : ℝ} (hp : 0<δ) (tiny : δ≤1/10^7) (large : 16384≤L) (_nu : 100000≤N)
    (eq : δ*(107*N+1)=1) (cl : 4≤c*δ) {b : ℕ} (initial : (b:ℝ)≤24*N+10) :
    let J := SeparableLogisticPivotClock.length b (epochs δ) (pairs δ L)
    (J:ℝ)≤2*c^2*L := by
  intro J
  have lp : 0<L := by linarith only [large]
  have cp : 0<c := pos_of_mul_pos_left (by linarith only [cl] : 0<c*δ) hp.le
  have crude : 1≤c := by
    by_contra! h
    nlinarith only [cl,tiny,mul_le_mul_of_nonneg_right h.le hp.le]
  have Ncap : 24*N+11≤c := by
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [eq,cl,tiny]
  have dh : 0<1024*δ := by positivity
  have hi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg lp.le dh.le)) dh
  rw [add_mul,div_mul_cancel₀ _ dh.ne',one_mul] at hi
  change (pairs δ L:ℝ)*(1024*δ)<L+1024*δ at hi
  have pair : ((pairs δ L:ℝ)*2+3)*δ≤L := by nlinarith only [hi,large,tiny]
  have ku := (rounds hp tiny).2
  have len := mul_le_mul ku pair (by positivity : 0≤((pairs δ L:ℝ)*2+3)*δ) (by norm_num : (0:ℝ)≤1/2^20)
  have cap : (epochs δ:ℝ)*((pairs δ L:ℝ)*2+3)≤c^2*L := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp
    have sq := mul_self_le_mul_self (by norm_num : (0:ℝ)≤4) cl
    nlinarith only [len,mul_le_mul_of_nonneg_right sq lp.le,large]
  have bigger := mul_le_mul crude (by linarith only [large] : 1≤L) zero_le_one cp.le
  change ((SeparableLogisticPivotClock.length b (epochs δ) (pairs δ L):ℕ):ℝ)≤_
  dsimp only [SeparableLogisticPivotClock.length,SeparableLogisticPivotClock.width]
  push_cast
  nlinarith only [initial,Ncap,cap,mul_le_mul_of_nonneg_left bigger cp.le]

lemma resources {δ c D L B : ℝ} (hp : 0<δ) (tiny : δ≤1/10^7) (hc : 1≤c)
    (ld : -Real.log δ≤Real.log c) (deep : 16384≤D) (dl : D≤L)
    (room : 2*Real.log c+Real.log D+Real.log L+240+D/256≤L) (big : cutoff c D L≤B)
    (J : ℕ) (uj : (J:ℝ)≤2*c^2*D) :
    let P := pairs δ D
    let τ := noise δ D
    let m := lower δ P
    let ξ := tolerance τ J
    let d := m/8
    Timing δ τ P (epochs δ) ∧ 0<B ∧ 0<ξ ∧ 24*(J:ℝ)*ξ≤τ ∧ τ≤1 ∧
      -Real.log m≤B*τ/2 ∧ 8192≤B*τ ∧ Real.exp (-(B*d))≤ξ ∧
      B*Real.exp (-(B*d))*(768*(J:ℝ)+1)≤ξ/2 ∧ 3*(J:ℝ)*ξ≤d ∧
      Real.exp (-(3*L/5))≤m ∧ ξ≤m/2 := by
  intro P τ m ξ d
  let b := cutoff c D L
  let u := B/b
  have large := deep.trans dl
  have dpos : 0<D := by linarith only [deep]
  have lD := Real.log_nonneg (show 1≤D by linarith only [deep])
  have lp : 0<L := by linarith only [large]
  have cp := zero_lt_one.trans_le hc
  have lc := Real.log_nonneg hc
  have ln := Real.log_nonneg (show 1≤L by linarith only [large])
  have bp : 0<b := by dsimp only [b,cutoff];positivity
  have Bp := bp.trans_le big
  have rp : 0<tail δ D := pow_pos (sq_pos_of_pos (by linarith only [tiny])) _
  have mp : 0<m := div_pos (mul_pos rp hp) (by norm_num)
  have me : m=tail δ D*δ/3 := rfl
  have te : τ=3*m/2^20 := by dsimp only [τ,noise];rw [me];ring
  have tp : 0<τ := te ▸ (by positivity)
  have xp : 0<ξ := by dsimp only [ξ,tolerance];positivity
  have j0 := Nat.cast_nonneg J (α:=ℝ)
  have je : ξ*(128*((J:ℝ)+1))=τ := div_mul_cancel₀ _ (by positivity)
  have R := depth hp tiny deep
  have timing : Timing δ τ P (epochs δ) := by
    refine ⟨tp,?_,R.2.1,?_,(rounds hp tiny).2⟩
    · change tail δ D*δ/2^20≤δ/2^20
      nlinarith only [mul_le_mul_of_nonneg_right (show tail δ D≤1 by linarith only [R.2.1]) hp.le]
    · change 100*(tail δ D*δ/2^20)≤tail δ D*δ;nlinarith only [mul_pos rp hp]
  have eqB : Real.log b=L-20*Real.log 2-Real.log c-Real.log D := by
    dsimp only [b,cutoff];rw [Real.log_div (by positivity) (by positivity),Real.log_exp,
      Real.log_mul (by positivity) dpos.ne',Real.log_mul (by positivity) cp.ne',Real.log_pow];norm_num;ring
  have logm : -D/256+Real.log δ-2≤Real.log m := by
    have lo := Real.log_le_log (Real.exp_pos _) R.1
    rw [Real.log_exp] at lo
    rw [me,Real.log_div (by positivity) (by norm_num),Real.log_mul rp.ne' hp.ne']
    linarith only [lo,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have logb : Real.log b≤L := by rw [eqB];linarith only [lD,lc,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  have strong : 2^35*L≤b*m := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) lp.ne',Real.log_pow,Real.log_mul bp.ne' mp.ne',eqB]
    norm_num only [Nat.cast_ofNat];linarith only [room,ld,logm,Real.log_two_lt_d9]
  have dp : 1≤u := (one_le_div bp).mpr big
  have d0 := zero_lt_one.trans_le dp
  have be : B=b*u := by dsimp only [u];field_simp
  have bm : 2^35*L*u≤B*m := by rw [be];nlinarith only [mul_le_mul_of_nonneg_right strong d0.le]
  have LD : L≤L*u := by nlinarith only [mul_le_mul_of_nonneg_left dp lp.le]
  have logB : Real.log B≤2*L*u := by
    rw [be,Real.log_mul bp.ne' d0.ne']
    nlinarith only [logb,Real.log_le_sub_one_of_pos d0,
      mul_nonneg (show 0≤2*L-1 by linarith only [large]) (sub_nonneg.mpr dp),large]
  have mlog : -(3*L/5)≤Real.log m := by linarith only [room,ld,logm,ln,lD,large,dl]
  have tlog : -L≤Real.log τ := by
    rw [te,Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) mp.ne',Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [mlog,Real.log_nonneg (by norm_num : (1:ℝ)≤3),Real.log_two_lt_d9,large]
  have dom := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hc) (by linarith only [deep] : 1≤D)
  have bound : 768*(J:ℝ)+1≤2048*c^2*D := by linarith only [uj,dom]
  have jlog := Real.log_le_log (by positivity) bound
  rw [Real.log_mul (by positivity) dpos.ne',Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    show (2048:ℝ)=2^11 by norm_num,Real.log_pow] at jlog
  norm_num only [Nat.cast_ofNat] at jlog
  have logJ : Real.log (768*(J:ℝ)+1)≤L := by linarith only [jlog,room,ln,deep,Real.log_two_lt_d9]
  have lj := Real.log_le_log (by positivity : 0<(J:ℝ)+1) (by linarith only [j0] : (J:ℝ)+1≤768*J+1)
  have logx : -(3*L)≤Real.log ξ := by
    rw [show ξ=τ/(128*((J:ℝ)+1)) by rfl,Real.log_div tp.ne' (by positivity),Real.log_mul (by norm_num) (by positivity),
      show (128:ℝ)=2^7 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat];linarith only [lj,logJ,tlog,large,Real.log_two_lt_d9]
  have mass := mul_le_mul_of_nonneg_left big mp.le
  refine ⟨timing,Bp,xp,by nlinarith only [je,xp,mul_nonneg xp.le j0],
    by linarith only [timing.small,tiny],?_,?_,?_,?_,?_,?_,?_⟩
  · rw [te];nlinarith only [bm,LD,mlog,large]
  · rw [te];nlinarith only [bm,LD,large]
  · apply (Real.log_le_log_iff (Real.exp_pos _) xp).mp
    rw [Real.log_exp];dsimp only [d];nlinarith only [bm,LD,large,logx]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul Bp.ne' (by positivity),Real.log_exp,
      Real.log_div xp.ne' (by norm_num)];dsimp only [d]
    nlinarith only [bm,LD,large,logB,logJ,logx,Real.log_two_lt_d9]
  · dsimp only [d];nlinarith only [je,te,xp,mp,mul_nonneg xp.le j0]
  · exact (Real.log_le_log_iff (Real.exp_pos _) mp).mp (by rw [Real.log_exp];exact mlog)
  · nlinarith only [je,te,mul_nonneg xp.le j0,mp]

end LongTails.Proofs.SeparableLogisticCorrectedTime

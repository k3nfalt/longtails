import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.SeparableLogisticPairedClock.Index
import LongTails.Proofs.SeparableLogisticPairedClock.Rows
import LongTails.Proofs.SeparableLogisticExactCalendar.Predecessor


open LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Proofs.SeparableLogisticPairedClock
open Real
namespace LongTails.Proofs.SeparableLogisticExactCalendar.Paired
open LongTails.Proofs.SeparableLogisticExactCalendar (mild)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma attenuated {G : I→I→ℝ} {f s ξ : ℝ} (net : Network G f s) (x0 : 0≤ξ) (x1 : ξ≤1) :
    Network (mild ξ G) ((1-ξ)*f) (ξ+(1-ξ)*s) := by
  have h (i j : I) : mild ξ G i j = (if i=j then ξ else 0)+(1-ξ)*G i j := by
    by_cases ij : i=j
    · subst j; simp [mild,net.unit]
    · simp [mild,ij]
  refine ⟨fun i j=>by simp [h,net.symmetric i j,eq_comm],fun i=>by simp [mild],?_,?_,?_,?_,?_⟩
  · intro i; simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,net.row,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  · intro i j ne; rw [mild,ite_eq_right (Ne.symm ne)]
    simpa using mul_le_mul_of_nonneg_left (net.floor i j ne) (sub_nonneg.mpr x1)
  · intro i j; by_cases eq : i=j
    · subst j; simp [mild]
    · rw [mild,ite_eq_right eq,abs_mul,abs_of_nonneg (sub_nonneg.mpr x1)]
      exact (mul_le_mul_of_nonneg_left (net.bounded i j) (sub_nonneg.mpr x1)).trans (by linarith)
  · exact add_nonneg x0 (mul_nonneg (sub_nonneg.mpr x1) net.slack)
  · exact mul_nonneg (sub_nonneg.mpr x1) net.angle

lemma histories {r m : ℕ} (eq : r=2*m) (mp : 0<m) {c ξ : ℝ} (space : 3*(r:ℝ)-1≤c)
    (x0 : 0≤ξ) (x1 : ξ≤1) (b K T : ℕ) (kp : 0<K)
    (weak : ((1-ξ)*(1-(3*r-2)/c))^K ≤ (1-ξ)/c)
    (count : K^(m-1)*T ≤ (b+(r-1)).choose (r-1)) :
    let G := Geometry.points (mate r m eq) c
    let q := (1-ξ)*(1-(3*r-2)/c)
    let f := (1-ξ)/c
    ∃key:Fin r, ∀v:Fin r→ℝ, (∀j,0≤v j) → ∃l:List (Fin r),l.length=T ∧
      pivots (mild ξ G) (q^b*f^(r-1)*v key) l v := by
  intro G q f
  have rr : (2:ℝ)≤r := by exact_mod_cast (show 2≤r by omega)
  have cp : 0<c := by linarith
  let M := mate r m eq
  have apart := different r m eq
  have net := Geometry.system M (involutive r m eq) apart rr space
  have net' := attenuated net x0 x1
  rw [mul_one_div] at net'
  have pos : 0≤1-(3*r-2)/c := sub_nonneg.mpr ((div_le_one cp).mpr (by linarith))
  have small : 1-(3*r-2)/c ≤1 := sub_le_self _ (div_nonneg (by linarith) cp.le)
  have edge (i : Fin r) : mild ξ G i (M i) ≤ -q := by
    dsimp only [q,G,M];rw [mild,ite_eq_right (Ne.symm (apart i)),Geometry.points_mate _ apart]; ring_nf; rfl
  exact LongTails.Proofs.SeparableLogisticPairedClock.histories eq mp net' edge K kp weak
    (mul_nonneg (by linarith) pos) (by dsimp only [q];nlinarith only [mul_le_mul_of_nonneg_left small (sub_nonneg.mpr x1),x0])
    ((div_le_one cp).mpr (by linarith)) b T count

def rate (n r m : ℕ) (c ε : ℝ) : ℕ :=
  let f:=(1-1/c)/c
  let q:=(1-1/c)*(1-(3*r-2)/c)
  let ρ := -log q
  let K := ⌈log (1/f)/ρ⌉₊
  let d := r-1
  let E := (n:ℝ)*ε
  (Finset.range (⌊log (1/E)/ρ⌋₊+1)).sup fun b=>
    let δ:=q^b*f^d/(128*c)
    min (((b+d).choose d)/K^(m-1)) ⌊δ/(32768*E*log (64*n*c^2/δ))⌋₊

lemma setup {r m : ℕ} (eq:r=2*m) (mp:0<m) {c:ℝ} (space:3*(r:ℝ)-1≤c) (large:64≤c) :
    let ζ:=1/c
    let f:=(1-ζ)/c
    let q:=(1-ζ)*(1-(3*r-2)/c)
    let ρ := -log q
    let K := ⌈log (1/f)/ρ⌉₊
    0<f ∧ f<1 ∧ 0<q ∧ q<1 ∧ 0<ρ ∧ 0<K ∧ q^K≤f := by
  intro ζ f q ρ K
  have rr : (2:ℝ)≤r := by exact_mod_cast (show 2≤r by omega)
  have cp : 0<c := by linarith
  have xp : 0<ζ := by dsimp [ζ];positivity
  have xu : ζ<1 := (div_lt_one cp).mpr (by linarith)
  have fp : 0<f := div_pos (sub_pos.mpr xu) cp
  have fu : f<1 := (div_lt_one cp).mpr (by linarith)
  have pos : 0<1-(3*r-2)/c := sub_pos.mpr ((div_lt_one cp).mpr (by linarith))
  have small : 1-(3*r-2)/c <1 := sub_lt_self _ (div_pos (by linarith) cp)
  have qp : 0<q := mul_pos (sub_pos.mpr xu) pos
  have qu : q<1 := (mul_le_of_le_one_left pos.le (by linarith)).trans_lt small
  have pp : 0<ρ := neg_pos.mpr (log_neg qp qu)
  have ff : 0<log (1/f) := log_pos ((one_lt_div fp).mpr fu)
  have km: log (1/f) ≤ (K:ℝ)*ρ := (div_le_iff₀ pp).mp (Nat.le_ceil _)
  refine ⟨fp,fu,qp,qu,pp,Nat.ceil_pos.mpr (div_pos ff pp),(log_le_log_iff (pow_pos qp _) fp).mp ?_⟩
  rw [log_div one_ne_zero fp.ne',log_one] at km
  rw [log_pow];dsimp only [ρ] at km;nlinarith only [km]

lemma realize {n r m T : ℕ} (eq : r=2*m) (mp : 0<m) {c ε:ℝ} (space : 3*(r:ℝ)-1≤c)
    (cp : 64≤c) (ht:T≤rate n r m c ε) :
    let f:=(1-1/c)/c
    let q:=(1-1/c)*(1-(3*r-2)/c)
    let d:=r-1
    ∃ b : ℕ, let δ:=q^b*f^d/(128*c)
             0<δ ∧ δ≤1/(128*c) ∧ T≤⌊δ/(32768*(n*ε)*log (64*n*c^2/δ))⌋₊ ∧
             ∃key:Fin r,∃l:List (Fin r),l.length=T ∧ pivots (mild (1/c) (Geometry.points (mate r m eq) c)) δ l (fun i=>if i=key then 1/(128*c) else 0) := by
  intro f q d
  let ρ := -log q
  let K:=⌈log (1/f)/ρ⌉₊
  let E:=(n:ℝ)*ε
  let R:=Finset.range (⌊log (1/E)/ρ⌋₊+1)
  let D:ℕ→ℝ:=fun b=>q^b*f^d/(128*c)
  let A:ℕ→ℕ:=fun b=>min (((b+d).choose d)/K^(m-1)) ⌊D b/(32768*E*log (64*n*c^2/D b))⌋₊
  have nonem : R.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  change T≤R.sup A at ht
  obtain ⟨b,_,hb⟩:=Finset.exists_mem_eq_sup R nonem A
  have bound:T≤A b:=hb.symm ▸ ht
  obtain ⟨fp,fu,qp,qu,_,kp,weak⟩:=setup eq mp space cp
  have xpos:0<c:=by linarith
  have count:K^(m-1)*T≤(b+d).choose d:=by
    rw [mul_comm];exact (Nat.le_div_iff_mul_le (pow_pos kp _)).mp (bound.trans (min_le_left ..))
  obtain ⟨i,path⟩:=histories eq mp space (show 0≤1/c by positivity) ((div_le_one xpos).mpr (by linarith)) b K T kp weak count
  let v := fun j : Fin r => if j=i then (1:ℝ)/(128*c) else 0
  obtain ⟨l,len,ready⟩:=path v (by intro j;dsimp only [v];split <;> positivity)
  have boundq : q^b≤1 := pow_le_one₀ qp.le qu.le
  have boundf : f^d≤1 := pow_le_one₀ fp.le fu.le
  refine ⟨b,by positivity,div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul boundq boundf (pow_nonneg fp.le _) zero_le_one]) (by positivity),bound.trans (min_le_right ..),i,l,len,?_⟩
  simpa only [v,q,f,d,ite_eq_left rfl,div_eq_mul_inv,one_mul] using ready

lemma noTruncation {n b d : ℕ} {c E q f : ℝ} (np:1≤n) (cp:64≤c) (ep:0<E) (qp:0<q) (qu:q<1) (fp:0<f) (fu:f≤1)
    (active:1≤⌊(q^b*f^d/(128*c))/(32768*E*log (64*n*c^2/(q^b*f^d/(128*c))))⌋₊) :
    b≤⌊log (1/E)/(-log q)⌋₊ := by
  let δ:=q^b*f^d/(128*c)
  have cp0:0<c:=by linarith
  have dp:0<δ:=by dsimp [δ];positivity
  have cost:δ≤q^b:=by
    dsimp only [δ];rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ((pow_le_one₀ fp.le fu).trans (by linarith)) (pow_nonneg qp.le _)
  have du:δ≤1:=cost.trans (pow_le_one₀ qp.le qu.le)
  have nn:(1:ℝ)≤n:=by exact_mod_cast np
  have lg:1≤log (64*n*c^2/δ):=by
    apply (le_log_iff_exp_le (by positivity)).2;rw [le_div_iff₀ dp]
    have ncc := mul_le_mul_of_nonneg_right nn (sq_nonneg c)
    nlinarith only [Real.exp_one_lt_d9,du,dp,Real.exp_pos 1, mul_le_mul_of_nonneg_left du (Real.exp_pos 1).le,ncc,sq_nonneg (c-1),cp]
  change 1≤⌊δ/(32768*E*log (64*n*c^2/δ))⌋₊ at active
  have pos:0<δ/(32768*E*log (64*n*c^2/δ)):=by positivity
  have h: (1:ℝ)≤δ/(32768*E*log (64*n*c^2/δ)) := (show (1:ℝ)≤(⌊δ/(32768*E*log (64*n*c^2/δ))⌋₊:ℕ) by exact_mod_cast active).trans (Nat.floor_le pos.le)
  have Ebound : E≤q^b:=by
    apply le_trans _ cost;rw [le_div_iff₀ (by positivity)] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left lg ep.le,ep]
  apply Nat.le_floor
  rw [le_div_iff₀ (neg_pos.mpr (log_neg qp qu)),log_div one_ne_zero ep.ne',log_one]
  have e:=log_le_log ep Ebound;rw [log_pow] at e;nlinarith only [e]
end
end LongTails.Proofs.SeparableLogisticExactCalendar.Paired

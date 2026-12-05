import LongTails.Proofs.SeparableLogisticNestedPair.PhysicalFamily
import LongTails.Proofs.SeparableLogisticNestedPair.ClippedCalendar

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting

open SeparableLogisticMixedEpoch (Frame)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedStages (Timing)
open scoped RealInnerProductSpace
variable {K P J : ℕ} {τ t : ℝ}

noncomputable section

def readout (δ r N c : ℝ) (x : Cube K P J τ t) :=
  let w := physical δ r N c x
  FiveGram.score (projected δ r x) w.Kx (slope N x) (helper N x) w.h

def gramAt (δ r N c : ℝ) (x : Cube K P J τ t) (i j : Fin 5) :=
  readout δ r N c x (fun a=>if a=i then 1 else 0) j

lemma gram_unit {δ r N c : ℝ} (S : Scale δ r (N/2)) (T : Timing δ τ P K) (hn : 100≤N)
    (capacity : 11000≤c*δ) (x : Cube K P J τ t) (i j : Fin 5) : |gramAt δ r N c x i j|≤1 := by
  let f:=projected δ r x
  let k:=priceScale δ r N c x
  let v:=slope N x
  let u:=helper N x
  let h:=(physical δ r N c x).h
  let rows:=FiveGram.row f k v u h
  have Q := (gateFit x T.noise.le).core
  obtain ⟨_,_,kp,_,ku,mul',room,_⟩ := FiveGram.bounds S Q.1 Q.2.1 (source hn x).2.2.1.le (source hn x).2.2.2.1
    (by linarith only [capacity] : 1000≤c*δ)
  change 0<k at kp
  change k≤1/2 at ku
  change 0<1-k*v^2 at mul'
  change f.z≤1-6*k at room
  have fpos : 0<f.s := by
    have z := (S.bounds Q.1 Q.2.1).2.1
    change 46/100≤f.s*(N/2) at z
    exact pos_of_mul_pos_left (by linarith only [z] : 0<f.s*(N/2)) (by linarith)
  have fm : 0≤f.m := S.pos.le.trans (S.bounds Q.1 Q.2.1).1.m_range.1
  have h1 : |h|≤k := by
    have eq : h=k*(v*(launch x true-launch x false)/N) := by dsimp [h,physical,v,k];ring
    rw [eq,abs_mul,abs_of_pos kp]
    apply mul_le_of_le_one_right kp.le ((source hn x).2.2.2.2.trans (by norm_num))
  have hu : |u|≤2 := by
    dsimp only [u,helper]
    rw [abs_le]; constructor <;> linarith only [(source hn x).2.2.1,(source hn x).2.2.2.1]
  have bound := (FiveGram.radius_bounds f kp ku mul' hu h1 fm fpos room).1
  have same := FiveGram.rowRead (v:=v) (u:=u) f kp (ku.trans_lt (by norm_num)) mul' fm fpos.le
      (fun a : Fin 5=>if a=i then (1:ℝ) else 0) j (h:=h)
  change ⟪∑a : Fin 5,(if a=i then (1:ℝ) else 0) • rows a, rows j⟫=gramAt δ r N c x i j at same
  simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at same
  rw [←same]
  exact (abs_real_inner_le_norm ..).trans ((mul_le_mul (bound i) (bound j) (norm_nonneg _) zero_le_one).trans_eq (mul_one _))

lemma readout_cont {δ r N c : ℝ} (S : Scale δ r (N/2)) (T : Timing δ τ P K)
    (hn : 100≤N) (cp : 0<c) (capacity : 11000≤c*δ) (n : Cube K P J τ t → Fin 5→ℝ)
    (cn : ∀i,Continuous (fun x=>n x i)) (i : Fin 5) :
    Continuous (fun x=>readout δ r N c x (n x) i) := by
  let X := Cube K P J τ t
  let w := physical δ r N c (K:=K) (P:=P) (J:=J) (τ:=τ) (t:=t)
  have cw := physicalContinuous (J:=J) (t:=t) S T hn cp capacity
  have coord (i : Axis K P J) : Continuous (fun x:X=>x.val i) := (continuous_apply i).comp continuous_subtype_val
  have v : Continuous (fun x:X=>slope N x) := by
    unfold slope BurnScale.slope
    apply Continuous.div continuous_const
    · exact continuous_const.add (continuous_const.mul ((coord (.inl 3)).add (coord (.inl 4))))
    · intro x;linarith only [(launch_range x true).1,(launch_range x false).1,hn]
  have u : Continuous (fun x:X=>helper N x) := continuous_const.add ((continuous_const.mul v).div_const _)
  have fa : Continuous (fun x:X=>(projected δ r x).a) := continuous_const
  have fb : Continuous (fun x:X=>(projected δ r x).b) := continuous_const.add (continuous_const.mul (coord (.inl 0)))
  have fk : Continuous (fun x:X=>(projected δ r x).k) := continuous_const.add (continuous_const.mul (coord (.inl 1)))
  have fs : Continuous (fun x:X=>(projected δ r x).s) :=
    continuous_const.mul (((continuous_const.add fb).add (fk.mul (continuous_const.add fa))).pow 2)
  have fm : Continuous (fun x:X=>(projected δ r x).m) := continuous_const.sub (fa.pow 2)
  have fd : Continuous (fun x:X=>(projected δ r x).d) := (fa.mul fb).sub (fk.mul fm)
  have fz : Continuous (fun x:X=>(projected δ r x).z) := (((fb.pow 2).add ((fk.pow 2).mul fm)).add fs)
  have kx : Continuous (fun x:X=>(w x).Kx) := cw.kx
  have h : Continuous (fun x:X=>(w x).h) := cw.h
  have core : Continuous (fun x:X=> FiveGram.coreReads (projected δ r x) (n x) i) := by
    fin_cases i <;> dsimp only [FiveGram.coreReads,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.cons_val_fin_one] <;> fun_prop
  have slow : Continuous (fun x:X=>FiveGram.slow (slope N x) (helper N x) i) := by
    fin_cases i <;> first | exact v.neg | exact u | exact continuous_const
  have fast : Continuous (fun x:X=>FiveGram.tilt (w x).Kx (w x).h i) := by
    fin_cases i <;> first | exact continuous_const | exact h | exact continuous_const.sub kx | exact (continuous_const.sub kx).neg
  have Y : Continuous (fun x:X=>FiveGram.meanRaw (w x).Kx (slope N x) (helper N x) (n x)) := by unfold FiveGram.meanRaw;fun_prop
  have F : Continuous (fun x:X=>FiveGram.fastRaw (w x).Kx (w x).h (n x)) := by unfold FiveGram.fastRaw;fun_prop
  have den (x:X) : 1-(w x).Kx≠0 := (sub_pos.mpr (cw.ku x)).ne'
  exact (((continuous_const.sub (kx.mul (v.pow 2))).mul core).add (slow.mul Y)).add
    ((fast.div (continuous_const.sub kx) den).mul F)

def tailAt {K P J : ℕ} (N : ℤ) (b j : ℕ) (i : Fin 5) : Option Bool :=
  if h:j<ExpandedClock.horizon b K P J then
    (mark N (ModularRead.excess N (j-1)) (ExpandedClock.visitAt N b ⟨j,h⟩ : ExpandedClock.Visit K P J) i).tail
  else none

def thermalError {K P J : ℕ} {τ t : ℝ} (δ r c B d : ℝ) (N : ℤ) (burn : ℕ) (x : Cube K P J τ t) :=
  let w := physical δ r N c x
  ghost B d (tailAt (K:=K) (P:=P) (J:=J) N burn) (gramAt δ r N c x)
    (fun j i=>readout δ r N c x (w.coefficients N burn j) i)

lemma thermal_cont {δ r c B d : ℝ} {N : ℤ} (S : Scale δ r ((N:ℝ)/2)) (T : Timing δ τ P K)
    (hn : 100≤(N:ℝ)) (cp : 0<c) (capacity : 11000≤c*δ) (burn j : ℕ) (i : Fin 5) :
    Continuous (fun x : Cube K P J τ t => thermalError δ r c B d N burn x j i) := by
  let X := Cube K P J τ t
  refine ghost_continuous B d (tailAt (K:=K) (P:=P) (J:=J) N burn) (gramAt δ r N c)
    (fun (x:X) j i=>readout δ r N c x ((physical δ r N c x).coefficients N burn j) i) ?_ ?_ j i
  · exact fun a b=>readout_cont S T hn cp capacity (fun _ i=>if i=a then 1 else 0) (fun _=>continuous_const) b
  · have cw := physicalContinuous (J:=J) (t:=t) S T hn cp capacity
    exact fun j i=>readout_cont S T hn cp capacity _ (coef_cont cw N burn j) i

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting

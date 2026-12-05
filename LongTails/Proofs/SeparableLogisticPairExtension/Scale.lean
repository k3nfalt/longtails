import LongTails.Proofs.SeparableLogisticPairExtension.Dates
import LongTails.Proofs.SeparableLogisticPairExtension.Geometry
import LongTails.Proofs.SeparableLogisticNestedPair.BurnCounts
import LongTails.Proofs.SeparableLogisticNestedPair.MatchedDoses
import LongTails.Proofs.SeparableLogisticPairExtension.Clock
import LongTails.Proofs.SeparableLogisticPairExtension.History

namespace LongTails.Proofs.SeparableLogisticPairExtension

open SeparableLogisticNestedPair SeparableLogisticMixedBurn
noncomputable section

def launchMass (N : ℤ) : ℝ := 9*(N:ℝ)-1/2+2*(ModularRead.M N:ℝ)

lemma terminalMass {K P J : ℕ} (w : Model K P J) (N : ℤ) {b : ℕ} (hn : 100≤N)
    (live : ∀j<b,Good N (Startup.integerState N j) ∧ ¬terminal N (Startup.integerState N j))
    (done : terminal N (Startup.integerState N b)) :
    Dates.cumulative w N b (b+1)=launchMass N := by
  obtain ⟨t,a,v⟩:=done
  have eq:=burn_counts w N b (fun j h=>(live j h).1) b le_rfl
  simp only [Dates.cumulative,eq,ModularRead.end_excess hn live ⟨t,a,v⟩,FiveGram.burnWeights,
    Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,t,a,v,launchMass]
  push_cast
  ring

lemma launchMass_bounds {N : ℤ} (hn : 100≤N) :
    8*(N:ℝ)≤launchMass N ∧ launchMass N≤10*(N:ℝ) := by
  have nr : (100:ℝ)≤N:=by exact_mod_cast hn
  have lu:=BurnScale.bounds nr
  have eq : (ModularRead.M N:ℝ)=(BurnScale.factor (N:ℝ):ℝ):=by simp [ModularRead.M]
  unfold launchMass
  rw [eq]
  constructor <;> linarith only [lu.1,lu.2.2.2,nr]

lemma burn_unit {K P J : ℕ} (w : Model K P J) (N : ℤ) {b j : ℕ} (hj : j<b) :
    1≤Dates.total w N b (j+1) := by
  simp only [Dates.total,burn_dose w N hj,ModularRead.stepWeights,Fin.sum_univ_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one]
  split_ifs <;> norm_num

lemma prefixGap {K P J : ℕ} {w : Model K P J} {τ v : ℝ} (W : Model.Windows w τ v)
    (N : ℤ) {b : ℕ} (hn : 100≤N)
    (live : ∀j<b,Good N (Startup.integerState N j) ∧ ¬terminal N (Startup.integerState N j))
    (done : terminal N (Startup.integerState N b)) {j : ℕ} (hj : j<b) :
    Dates.cumulative w N b (j+1)+1≤launchMass N := by
  have a:=burn_unit w N hj
  have end':=terminalMass w N hn live done
  have h:= (Dates.duration W N b (j+1+1) (b+1-(j+1+1))).1
  rw [Nat.add_sub_of_le (by omega : j+1+1≤b+1),Dates.cumulative_step,end'] at h
  linarith

lemma coldPrefix {S z k A : ℝ} (sp : 0<S) (zp : 0≤z) (kp : 0<k) (ap : 0≤A) (gap : A+1≤S) :
    let u:=1/(S+z)
    k*u≤k-k*u*A ∧ k-k*u*A≤k := by
  intro u
  have up : 0<u:=one_div_pos.mpr (by linarith)
  have eq : k=k*u*(S+z):=by dsimp only [u];field_simp [(by linarith : S+z≠0)]
  have unit:=mul_pos kp up
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left gap unit.le,eq,mul_nonneg unit.le zp]
  · linarith only [mul_nonneg unit.le ap]

end
end LongTails.Proofs.SeparableLogisticPairExtension

namespace LongTails.Proofs.SeparableLogisticPairExtension

open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open ExpandedClock (horizon)
open SeparableLogisticBoxInverse (odds)
noncomputable section
variable {K P burn : ℕ} {τ δ r c B Q : ℝ} {N : ℤ}

def adjustOld (δ r c B : ℝ) (N : ℤ) (burn : ℕ) (x : Controls K P τ c Q)
    (target : Pivot K P (sweepLength c)→ℝ) : Axis K P (sweepLength c)→ℝ
  | .inl i=>feedback δ r c B N burn x (.inl i)
  | .inr (.core k a)=>(target (.core k a)-(physical δ r N c x).correction k a)/factor δ r c N x
  | .inr p=>target p

lemma target_box (S : Scales δ r N c τ Q P K) (hot : ThermalResolution.heat Q≤B)
    (len : (horizon burn K P (sweepLength c):ℝ)≤c^4) (x : Controls K P τ c Q)
    (target : Pivot K P (sweepLength c)→ℝ) (width : ∀p,|target p|≤1/Q)
    (pos : ∀k s j b,0≤target (.aux k s j b)) :
    adjustOld δ r c B N burn x target∈Controls K P τ c Q := by
  let w:=physical δ r N c x
  have old:=feedback_box S hot len x
  have W:=tuned S x
  have side:=slope_room S x
  have qp:0<Q:=by linarith only [S.large]
  have one:0≤1/Q:=by positivity
  have atCoord (i : Axis K P (sweepLength c)) :
      low τ (1/Q) i≤adjustOld δ r c B N burn x target i ∧
        adjustOld δ r c B N burn x target i≤high τ (1/Q) i := by
    cases i with
    | inl a => exact ⟨old.1 (.inl a),old.2 (.inl a)⟩
    | inr p =>
      cases p with
      | aux k s j b => exact ⟨pos ..,(abs_le.mp (width (.aux k s j b))).2⟩
      | joint k b => exact abs_le.mp (width (.joint k b))
      | core k a =>
        have co:=Model.old_correction W k a
        have bound : |w.correction k a|≤τ/4:=co.trans (max_le (by linarith only [side.1])
          (by linarith only [S.small,one]))
        have f : 1/2≤factor δ r c N x:=side.2
        have fp : 0<factor δ r c N x:=by linarith
        change -τ≤(target (.core k a)-w.correction k a)/_ ∧ _≤τ
        apply abs_le.mp
        rw [abs_div,abs_of_pos fp,div_le_iff₀ fp]
        apply (abs_sub _ _).trans
        have tp:=S.time.noise.le
        nlinarith only [bound,width (.core k a),S.small,one,mul_le_mul_of_nonneg_right f tp]
  exact ⟨fun i=>(atCoord i).1,fun i=>(atCoord i).2⟩

lemma atFix {x : Controls K P τ c Q} (S : Scales δ r N c τ Q P K)
    (target : Pivot K P (sweepLength c)→ℝ) (fix : adjustOld δ r c B N burn x target=x.val) :
    LaunchMatches x δ r B N burn ∧ ∀p,prescribed δ r c N x p=target p := by
  refine ⟨fun i=>congrFun fix (.inl i),?_⟩
  intro p
  have h:=congrFun fix (.inr p)
  have half : 1/2≤factor δ r c N x:=(slope_room S x).2
  have nz : factor δ r c N x≠0:=by linarith
  cases p with
  | aux k s j b => exact h.symm
  | joint k b => cases b <;> exact h.symm
  | core k a =>
    change (target (.core k a)-(physical δ r N c x).correction k a)/factor δ r c N x=x.val _ at h
    rw [prescribed,coreAddress]
    have eq:=(div_eq_iff nz).mp h
    linarith only [eq,mul_comm (x.val (.inr (.core k a))) (factor δ r c N x)]

lemma tiltTarget {δ D V Q H B w : ℝ} (tune : 4≤H) (hot : ThermalResolution.heat H≤B)
    (dlo : 1/H≤w) (dhi : w≤3/4) (ghost : |D|≤1/(10*B)) (qp : 0<Q) (scale : 8*Q≤H)
    (skew : -(1/(8*Q))≤δ ∧ δ≤0) (vp : 1/2≤V) :
    let z:=(odds w/B-D-δ)/V
    |z|≤1/Q ∧ (w≤1/4→0≤z) ∧ V*z+δ+D=odds w/B := by
  intro z
  have inv:=ThermalResolution.inverse tune hot dlo dhi ghost
  have hp:0<H:=by linarith
  have small : 1/H≤1/(8*Q):=one_div_le_one_div_of_le (by positivity) scale
  have sp:0<V:=by linarith
  have debt:|δ|≤1/(8*Q):=by rw [abs_of_nonpos skew.2];linarith only [skew.1]
  refine ⟨?_,fun wl=>div_nonneg (by linarith only [inv.2 wl,skew.2]) sp.le,?_⟩
  · change |(odds w/B-D-δ)/V|≤1/Q
    rw [abs_div,abs_of_pos sp,div_le_iff₀ sp]
    apply (abs_sub _ _).trans
    have v:=mul_le_mul_of_nonneg_right vp (one_div_pos.mpr qp).le
    have t:1/(8*Q)=(1/Q)/8:=by ring
    nlinarith only [inv.1,small,debt,t,v,one_div_pos.mpr qp]
  · dsimp only [z]
    field_simp [sp.ne']
    ring

end
end LongTails.Proofs.SeparableLogisticPairExtension

namespace LongTails.Proofs.SeparableLogisticPairExtension

open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
noncomputable section

def resolution (c : ℝ) := c^12

structure Scale (c v S k m : ℝ) : Prop where
  huge : (10:ℝ)^100≤v
  fee : 10^200*v≤c
  small : v≤10^9*S
  cap : S≤10*v
  start : 2≤S
  interval : k∈Set.Icc (1/c) (101/(100*c))
  dose : 1/v^4≤m
  doseCap : m≤1

variable {c v S k m : ℝ}

lemma Scale.rates (G : Scale c v S k m) :
    let b:=k/(2*S)
    let Q:=Shooting.resolution v v
    let H:=resolution c
    0<k ∧ k≤1/4 ∧ 0<b ∧ 1/(20*c^2)≤b ∧ 129*b≤1/4 ∧
      65536*(1/H)≤b*m ∧ 8*Q≤H ∧ 129*b/S≤1/(8*Q) ∧
      4/H≤b*(b*m/8192) ∧ k/S≤1/(1024*v^2) := by
  intro b Q H
  have vp:0<v:=by linarith only [G.huge]
  have vc:v≤c:=by linarith only [G.fee,vp]
  have ch:=G.huge.trans vc
  have cp:0<c:=vp.trans_le vc
  have sp:0<S:=by linarith only [G.start]
  have kp:0<k:=(one_div_pos.mpr cp).trans_le G.interval.1
  have ku:k≤2/c:= G.interval.2.trans ((div_le_div_iff₀ (by positivity) cp).mpr (by linarith))
  have k4:k≤1/4:=ku.trans ((div_le_iff₀ cp).mpr (by linarith only [ch]))
  have bp:0<b:=div_pos kp (by positivity)
  have eq:b*(2*S)=k:=div_mul_cancel₀ _ (by positivity : (2*S:ℝ)≠0)
  have kl:1≤c*k:=by nlinarith only [(div_le_iff₀ cp).mp G.interval.1]
  have kh:k*c≤2:=(le_div_iff₀ cp).mp ku
  have spc:S≤10*c:=by linarith only [G.cap,vc]
  have cb:1/(20*c^2)≤b:=by
    rw [div_le_iff₀ (by positivity)]
    have a:=mul_le_mul_of_nonneg_right spc (mul_nonneg bp.le cp.le)
    nlinarith only [a,kl,congrArg (fun z:ℝ=>z*c) eq]
  have bs:b≤k:=by nlinarith only [eq,mul_le_mul_of_nonneg_right G.start bp.le,bp.le]
  have u:129*b≤1/4:=by
    have k3:k≤1/1024:=ku.trans ((div_le_iff₀ cp).mpr (by linarith only [ch]))
    linarith only [k3,bs]
  have powc (a d : ℕ) (hd : a+1≤d) : (10:ℝ)^100*c^a≤c^d := by
    calc _≤c*c^a:=mul_le_mul_of_nonneg_right ch (pow_nonneg cp.le a)
         _=c^(a+1):=by ring
         _≤c^d:=pow_le_pow_right₀ (by linarith only [ch]) hd
  have md:1/c^4≤m:=(one_div_le_one_div_of_le (pow_pos vp 4) (pow_le_pow_left₀ vp.le vc 4)).trans G.dose
  have f : 1/(20*c^6)≤b*m := by
    have lower:=mul_le_mul cb md (one_div_pos.mpr (pow_pos cp 4)).le bp.le
    convert lower using 1; ring
  have g : 1/(400*c^8)≤b*(b*m) := by
    have lower:=mul_le_mul cb f (by positivity) bp.le
    convert lower using 1; ring
  have qp:0<Q:=by dsimp only [Q,Shooting.resolution];positivity
  have hp:0<H:=pow_pos cp 12
  have qeq:Q=10^150*v^3:=by dsimp only [Q,Shooting.resolution];ring
  have qh:8*Q≤H:=by
    have va:=pow_le_pow_left₀ vp.le vc 3
    have ten:=mul_le_mul G.fee va (pow_nonneg vp.le 3) cp.le
    have v1:1≤v:=by linarith only [G.huge]
    have hv:=mul_le_mul_of_nonneg_right v1 (pow_nonneg vp.le 3)
    have c4:=pow_le_pow_right₀ (by linarith only [ch] : 1≤c) (show 4≤12 by decide)
    dsimp only [H,resolution];nlinarith only [qeq,ten,hv,c4,pow_nonneg vp.le 3]
  have bh:b≤1/(c*S):=by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [kh,congrArg (fun z:ℝ=>z*c) eq]
  have s2:=pow_le_pow_left₀ vp.le G.small 2
  have both:=mul_le_mul G.fee s2 (sq_nonneg v) cp.le
  have vS:=mul_le_mul G.fee G.small vp.le cp.le
  refine ⟨kp,k4,bp,cb,u,?_,qh,?_,?_,?_⟩
  · apply le_trans _ f
    rw [mul_one_div,div_le_div_iff₀ hp (by positivity)]
    dsimp only [H,resolution]
    nlinarith only [powc 6 12 (by decide),pow_nonneg cp.le 6]
  · have h:129*b/S≤129/(c*S^2):=by
      rw [div_le_div_iff₀ sp (by positivity)]
      have e: b*(c*S)≤1:=(le_div_iff₀ (by positivity)).mp bh
      nlinarith only [mul_le_mul_of_nonneg_right e sp.le]
    apply h.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [both,qeq,pow_nonneg vp.le 3]
  · apply le_trans _ (by simpa only [←mul_div_assoc] using div_le_div_of_nonneg_right g (by norm_num : (0:ℝ)≤8192))
    rw [div_div,div_le_div_iff₀ hp (by positivity)]
    dsimp only [H,resolution]
    nlinarith only [powc 8 12 (by decide),pow_nonneg cp.le 8]
  · have h:k/S≤2/(c*S):=by
      rw [div_le_div_iff₀ sp (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right kh sp.le]
    apply h.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [vS,sq_nonneg v]

end
end LongTails.Proofs.SeparableLogisticPairExtension

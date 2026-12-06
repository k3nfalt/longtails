import LongTails.Proofs.SeparableLogisticPairExtension.Matched
import LongTails.Proofs.SeparableLogisticPairExtension.Nominal
import LongTails.Proofs.SeparableLogisticPairExtension.Replay

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting ExpandedClock
noncomputable section
variable {δ r v c B τ Q : ℝ} {N : ℤ} {b K P : ℕ}
local notation "J" => sweepLength v
local notation "L" => sweepLength c
local notation "C" => Dates.count K P J
local notation "S" => launchMass N
local notation "H" => resolution c
local notation "X" => Box K P J L τ Q c H
local notation "D" => (schedule δ r v N b : X→Schedule)
local notation "W" => (model δ r v N : X→Model K P J)
variable {x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)}
variable (M : Matched (v:=v) (c:=c) (τ:=τ) (Q:=Q) (K:=K) (P:=P) (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x)
include M

open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace

omit M in
lemma liftedGram {n : ℕ} (U:Tilt) {k : ℝ} (kp:0≤k) (ku:k<1) (up:0≤U.unit k)
    (rows₀:Fin n→Space n) (G:Fin n→Fin n→ℝ) (dot:∀i j,⟪rows₀ i,rows₀ j⟫=G i j)
    (a i:Fin (n+2)) : ⟪rows U k rows₀ a,rows U k rows₀ i⟫=matrix U k G a i := by
  have extraOld (v:Space n) (e:ℝ):⟪extra n k e,lifted U k v⟫= -k*(U.mean+e*U.skew):=by
    rw [real_inner_comm,lifted_extra U kp ku]
  refine Fin.cases ?_ (fun b=>Fin.cases ?_ (fun q=>?_) b) a <;>
    refine Fin.cases ?_ (fun d=>Fin.cases ?_ (fun s=>?_) d) i <;>
    simp only [rows,matrix,join,Fin.cons_zero,Fin.cons_succ,extraOld,lifted_extra U kp ku,
      extra_dot n kp ku.le,lifted_dot U kp ku up,dot,Tilt.mean,Tilt.skew] <;> ring

lemma Matched.physicalRows {p:Params} (hn:(p.n:ℕ)=7) {g:ℝ}
    (gp:0<g) (rp:0<p.R) (actual:p.R*g=p.γ) (fee:c*g^2=1) :
    ∃r₀:Fin 7→Space 7,(margin (data hn r₀)=p.γ ∧ radius (data hn r₀)=p.R) ∧
      ∀a i,⟪r₀ a,r₀ i⟫=grams δ r v N x a i := by
  let w:=W x
  let f:=projected δ r (old x)
  let k:=w.Kx
  let s:=slope N (old x)
  let u₀:=helper N (old x)
  let oldRows:=FiveGram.row f k s u₀ w.h
  let U:=u S x
  let q:=FiveGram.dual f k s u₀ w.h
  have Z:=M.Z.scales
  have gates:=(gateFit (old x) Z.time.noise.le).core
  have src:=source Z.size (old x)
  have cap:1000≤v*δ:=by linarith only [Z.separated]
  obtain ⟨_,_,kp,_,ku,mult,room,cost⟩:=FiveGram.bounds Z.core gates.1 gates.2.1 src.2.2.1.le src.2.2.2.1 cap
  change 0<k at kp
  change k≤1/2 at ku
  change 0<1-k*s^2 at mult
  change f.z≤1-6*k at room
  change FiveGram.price f k s u₀=v at cost
  have k1:k<1:=ku.trans_lt (by norm_num)
  have un:u₀≤ -1:=by change -2+25*s/8≤ -1; have h:s≤1/100:=src.2.2.2.1;linarith only [h]
  have ub:|u₀|≤2:=by change |-2+25*s/8|≤2;rw [abs_le];constructor <;> linarith only [src.2.2.1,src.2.2.2.1]
  have hs:|w.h|≤k:=by
    have eq:w.h=k*(s*(Shooting.launch (old x) true-Shooting.launch (old x) false)/N):=by dsimp [w,model,physical,k,s];ring
    rw [eq,abs_mul,abs_of_pos kp]
    exact mul_le_of_le_one_right kp.le (src.2.2.2.2.trans (by norm_num))
  have bounds:=Z.core.bounds gates.1 gates.2.1
  have box:SeparableLogisticMixedGates.Box f δ:=bounds.1
  have ang:f.a∈Set.Ico (0:ℝ) 1:=by rw [box.angle];exact ⟨by linarith only [Z.core.tiny],by linarith only [Z.core.pos]⟩
  have fm:0≤f.m:=Z.core.pos.le.trans box.m_range.1
  have fs:0<f.s:=by
    have lo:=bounds.2.1
    change 46/100≤f.s*((N:ℝ)/2) at lo
    exact pos_of_mul_pos_left (by linarith only [lo] : 0<f.s*((N:ℝ)/2)) (by linarith only [Z.size])
  have nn:∀i,0≤q i:=FiveGram.positive f kp ku src.2.2.1.le un (hs.trans ku) ang
    (by linarith only [box.first.1]) (by linarith only [box.multiple.1]) fs mult
  have sm:(∑i,q i)=v:=(FiveGram.mass f ang.2 fs).trans cost
  have rd(i:Fin 5):readVec oldRows q i=1:=by
    simp only [readVec,oldRows,q,sum_inner,real_inner_smul_left,FiveGram.rowGram f kp.le k1 mult.le]
    exact FiveGram.intercepts f kp k1 ang.2 fs fm mult i
  have dot(i j:Fin 5):⟪oldRows i,oldRows j⟫=gramAt δ r N v (old x) i j:=by
    have entry:=FiveGram.rowRead (v:=s) (u:=u₀) (h:=w.h) f kp k1 mult fm fs.le (fun a:Fin 5=>if a=i then 1 else 0) j
    change ⟪∑a : Fin 5,(if a=i then (1:ℝ) else 0) • oldRows a,oldRows j⟫=gramAt δ r N v (old x) i j at entry
    simpa only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using entry
  have R:=(M.Z.both x).1.rates
  have unit:0<U.unit (rate x):=lt_of_lt_of_le (by norm_num) (M.Z.fit x).1
  have T:=M.Z.tilts x
  refine ⟨rows U (rate x) oldRows,realized hn U R.1 (R.2.1.trans (by norm_num))
    (by linarith only [M.Z.large]) T.1.1 T.2.1 unit oldRows q nn sm rd
    (FiveGram.radius_bounds f kp ku mult ub hs fm fs room).1 gp rp actual (by rw [M.price];exact fee),?_⟩
  exact liftedGram U R.1.le (R.2.1.trans_lt (by norm_num)) unit.le oldRows _ dot

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family

namespace LongTails.Proofs.SeparableLogisticPairExtension.Family
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting ExpandedClock
noncomputable section
variable {δ r v c B τ Q : ℝ} {N : ℤ} {b K P : ℕ}
local notation "J" => sweepLength v
local notation "L" => sweepLength c
local notation "C" => Dates.count K P J
local notation "S" => launchMass N
local notation "H" => resolution c
local notation "X" => Box K P J L τ Q c H
local notation "D" => (schedule δ r v N b : X→Schedule)
local notation "W" => (model δ r v N : X→Model K P J)
variable {x : Box K P (sweepLength v) (sweepLength c) τ Q c (resolution c)}
variable (M : Matched (v:=v) (c:=c) (τ:=τ) (Q:=Q) (K:=K) (P:=P) (δ:=δ) (r:=r) (B:=B) (N:=N) (b:=b) x)
include M

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticTrajectory (point)
open scoped RealInnerProductSpace

lemma Matched.miss {p:Params} (hn:(p.n:ℕ)=7) {g:ℝ}
    (gp:0<g) (rp:0<p.R) (actual:p.R*g=p.γ) (fee:c*g^2=1) (gap:7*p.ε<1/H)
    (T:ℕ) (live:T<Clock.horizon b K P J L) :
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[t] 0) := by
  obtain ⟨r₀,valid,dot⟩:=M.physicalRows hn gp rp actual fee
  let D₀:=data hn r₀
  let e:=index hn
  let ξ(i:Fin p.n):=embed hn (r₀ (e.symm i))
  let z (j:ℕ) (i:Fin 7):=⟪point ξ B j,ξ (e i)⟫
  have prod(i a:Fin 7):⟪ξ (e a),ξ (e i)⟫=grams δ r v N x a i:=by
    simp only [ξ,e.symm_apply_apply,LinearIsometry.inner_map_map,dot]
  have recurrence (j:ℕ) (_:j<T) (i:Fin 7):
      z (j+1) i=z j i+∑a,Real.sigmoid (-(B*z j a))*grams δ r v N x a i:=by
    simp only [z,point,inner_add_left,sum_inner,real_inner_smul_left]
    rw [←e.sum_comp (fun a=>Real.sigmoid (-(B*⟪point ξ B j,ξ a⟫))*⟪ξ a,ξ (e i)⟫)]
    simp only [prod]
  have re:=M.corrected z T live (fun i=>by simp [z,point]) recurrence
  have norm(i:Fin p.n):signed D₀ i=p.R • ξ i:=signed_data hn r₀ i
  have rn:(p.n:ℝ)=7:=by exact_mod_cast hn
  have raw (j:ℕ) (jt:j≤T):p.ε<loss D₀ ((step D₀ (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
    obtain ⟨i,hi⟩:=M.witness j (jt.trans_lt live)
    rw [←re j jt i] at hi
    have lo:=SeparableLogisticActiveData.row_loss D₀ ((B/p.R) • point ξ B j) (e i)
    rw [SeparableLogisticNormalization.score_scaled D₀ ξ rp.ne' norm B,rn] at lo
    rw [SeparableLogisticNormalization.path_scaled D₀ ξ rp.ne' norm]
    change Real.sigmoid (-(B*z j i))/7≤_ at lo
    linarith only [lo,hi,gap]
  refine ⟨⟨D₀,valid⟩,fun t ht=>?_⟩
  change p.ε<loss D₀ ((stoppedStep D₀ _)^[t] 0)
  rw [stopped_of_miss D₀ _ t (fun j hj=>raw j (by omega))]
  exact raw t ht

end
end LongTails.Proofs.SeparableLogisticPairExtension.Family

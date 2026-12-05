import LongTails.Proofs.SeparableLogisticNestedPair.ContinuousCalendar
import LongTails.Proofs.SeparableLogisticNestedPair.SweepLength
import LongTails.Proofs.SeparableLogisticNestedPair.BurnScale

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting

open SeparableLogisticShiftedScale (frame)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedStages (Timing)
open FiveGram (ratio weighted chosen)
variable {K P J : ℕ} {τ t : ℝ}
noncomputable section

def launch (x : Cube K P J τ t) (plus : Bool) := x.val (.inl (if plus then 3 else 4))
lemma launch_range (x : Cube K P J τ t) (p : Bool) : launch x p ∈ Set.Icc (0:ℝ) (1/64) := by
  cases p
  · exact ⟨x.property.1 (.inl 4),x.property.2 (.inl 4)⟩
  · exact ⟨x.property.1 (.inl 3),x.property.2 (.inl 3)⟩
def slope (N : ℝ) (x : Cube K P J τ t) := BurnScale.slope N (launch x true) (launch x false)
def helper (N : ℝ) (x : Cube K P J τ t) := -2+25*slope N x/8
def projected (δ r : ℝ) (x : Cube K P J τ t) := frame δ r (gates x).source.β (gates x).source.κ
def fee (δ r N : ℝ) (x : Cube K P J τ t) := weighted (projected δ r x) (1+slope N x) (1-helper N x)
def priceScale (δ r N c : ℝ) (x : Cube K P J τ t) := chosen c (fee δ r N x) (slope N x)

def physical (δ r N c : ℝ) (x : Cube K P J τ t) : Model K P J :=
  let k := priceScale δ r N c x
  let v := slope N x
  let b := k*v
  ⟨δ,r,N/2,k,b,k*helper N x,b*(launch x true-launch x false)/N,gates x⟩

lemma source {N : ℝ} (hn : 100≤N) (x : Cube K P J τ t) :
    (BurnScale.factor N:ℝ)/(4*N)≤slope N x ∧ slope N x≤(BurnScale.factor N:ℝ)/N ∧ 0<slope N x ∧ slope N x≤1/100 ∧
      |slope N x*(launch x true-launch x false)/N|≤1/64 :=
  BurnScale.parameters hn (launch_range x true) (launch_range x false)

lemma physicalPrice {δ r N c : ℝ} (S : Scale δ r (N/2)) (hn : 100≤N) (capacity : 11000≤c*δ)
    (tp : 0≤τ) (x : Cube K P J τ t) :
    let k := priceScale δ r N c x
    0<k ∧ k≤δ/200 ∧ 1≤c*k ∧ c*k≤101/100 ∧ 0<1-k*(slope N x)^2 := by
  intro k
  have src := source hn x
  have Q := (gateFit x tp).core
  have a := FiveGram.bounds S Q.1 Q.2.1 src.2.2.1.le src.2.2.2.1 (by linarith only [capacity] : 1000≤c*δ)
  obtain ⟨_,ku,kp,ds,_,mult,_,cal⟩ := a
  have u:=FiveGram.feeBounds S Q.1 Q.2.1 src.2.2.1.le src.2.2.2.1
  change 0≤fee δ r N x ∧ fee δ r N x≤11/δ at u
  have t1000 : 11/δ≤c/1000 := (div_le_iff₀ S.pos).mpr (by nlinarith only [capacity])
  have cp : 0<c := pos_of_mul_pos_left (by linarith only [capacity] : 0<c*δ) S.pos.le
  have cap : 1000≤c := by nlinarith only [mul_le_mul_of_nonneg_left S.tiny cp.le,capacity]
  have v2 : (slope N x)^2≤1 := pow_le_one₀ src.2.2.1.le (by linarith only [src.2.2.2.1])
  have close := closePrice cap kp ku ⟨u.1,u.2.trans t1000⟩ v2 cal
  exact ⟨kp,ds,close.1,close.2,mult⟩

lemma physicalFee {δ r N c : ℝ} (S : Scale δ r (N/2)) (hn : 100≤N) (capacity : 11000≤c*δ)
    (tp : 0≤τ) (x : Cube K P J τ t) : fee δ r N x≤c/2 := by
  have s := source hn x
  have q := (gateFit x tp).core
  have z := (FiveGram.feeBounds S q.1 q.2.1 s.2.2.1.le s.2.2.2.1).2
  exact z.trans ((div_le_iff₀ S.pos).mpr (by nlinarith only [capacity]))

lemma physicalContinuous {δ r N c : ℝ} (S : Scale δ r (N/2)) (T : Timing δ τ P K)
    (hn : 100≤N) (cp : 0<c) (capacity : 11000≤c*δ) :
    ContinuousModel (fun x : Cube K P J τ t=>physical δ r N c x) := by
  let X := Cube K P J τ t
  have coord (i : Axis K P J) : Continuous (fun x : X=>x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have y (p : Bool) : Continuous (fun x : X=>launch x p) := coord _
  have v : Continuous (slope (K:=K) (P:=P) (J:=J) (τ:=τ) (t:=t) N) := by
    unfold slope BurnScale.slope
    apply Continuous.div continuous_const
    · exact continuous_const.add (continuous_const.mul ((y true).add (y false)))
    · intro x; linarith only [(launch_range x true).1,(launch_range x false).1,hn]
  have u : Continuous (fun x:X=>helper N x) :=
    continuous_const.add ((continuous_const.mul v).div_const _)
  have cb : Continuous (fun x:X=>(gates x).source.β) := coord _
  have ck : Continuous (fun x:X=>(gates x).source.κ) := coord _
  have fb : Continuous (fun x:X=>(projected δ r x).b) := continuous_const.add (continuous_const.mul cb)
  have fk : Continuous (fun x:X=>(projected δ r x).k) := continuous_const.add (continuous_const.mul ck)
  have fa : Continuous (fun x:X=>(projected δ r x).a) := continuous_const
  have fs : Continuous (fun x:X=>(projected δ r x).s) :=
    continuous_const.mul (((continuous_const.add fb).add (fk.mul (continuous_const.add fa))).pow 2)
  have fs0 (x:X) : (projected δ r x).s≠0 := by
    have q := (gateFit x T.noise.le).core
    have cost := (S.bounds q.1 q.2.1).2.1
    change 46/100≤(projected δ r x).s*(N/2) at cost
    intro z;rw [z,zero_mul] at cost;norm_num at cost
  have feeC : Continuous (fun x:X=>fee δ r N x) := by
    unfold fee weighted FiveGram.top
    apply Continuous.add
    · change Continuous (fun x:X=>2*(1+slope N x)^2/(1-(1-δ)))
      exact (continuous_const.mul ((continuous_const.add v).pow 2)).div_const _
    · exact (((continuous_const.sub u).add ((continuous_const.add v).mul (fb.add (fk.mul (continuous_const.add fa))))).pow 2).div fs fs0
  have kc := FiveGram.continuous_chosen cp _ _ feeC v (physicalFee S hn capacity T.noise.le)
  have kcp : Continuous (fun x:X=>priceScale δ r N c x) := kc
  refine ⟨kcp,kcp.mul v,kcp.mul u,((kcp.mul v).mul ((y true).sub (y false))).div_const _,?_,?_,?_,?_,?_⟩
  · exact fun x=>(physicalPrice S hn capacity T.noise.le x).1
  · intro x
    change priceScale _ _ _ _ _ < _
    linarith only [(physicalPrice S hn capacity T.noise.le x).2.1,S.tiny]
  · exact fun k a=>weightContinuous S T k a
  · exact fun k=>⟨coord _,coord _⟩
  · exact fun k s j plus=>coord _

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting

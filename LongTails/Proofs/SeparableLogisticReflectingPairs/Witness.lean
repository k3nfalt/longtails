import LongTails.Proofs.SeparableLogisticReflectingPairs.Geometry
import LongTails.Proofs.SeparableLogisticReflectingPairs.Price

open Real LongTails.Proofs.SeparableLogisticObtuse LongTails.Proofs.SeparableLogisticExactCalendar
open LongTails.Setups.SeparableLogisticLossGD
namespace LongTails.Proofs.SeparableLogisticReflectingPairs
noncomputable section

lemma witness {d r:ℕ}(tag:Label d ≃ Fin r){u c δ:ℝ}(rr:1≤r)(room:16*(r:ℝ)≤c)
    (up:0<u)(uq:u≤1/4)(dp:0<δ)(tail:u^d≤δ)(T:ℕ)(pos:0<T)
    (money:(T:ℝ)*(1024*c*r*(PriorityStock.ratio u (lossRate r c))^d*δ)≤1):
    let A:=flux tag (lossRate r c) u
    let G:=matrix A c
    Network G (1/c) (2*(r:ℝ)/c) ∧
    ∃key:Fin r,∃l:List (Fin r),l.length=T ∧ pivots (mild (1/c) G) δ l (fun j=>if j=key then 1/(128*c) else 0):=by
  intro A G
  let s:=lossRate r c
  let R:=PriorityStock.ratio u s
  let h:=fun i=>PriorityStock.weight R d (level tag i)
  obtain ⟨sn,_,su⟩:=lossBounds rr room
  obtain ⟨R1,dr,di⟩:=PriorityStock.transfer up sn
  change 1≤R at R1
  have rp:0<R:=zero_lt_one.trans_le R1
  have r1:1≤(r:ℝ):=by exact_mod_cast rr
  have cp:0<c:=by linarith only [r1,room]
  obtain ⟨net,off⟩:=realize tag rr room up.le uq
  have amin:0≤1-s-2*u:=by dsimp only [s];linarith only [su,uq]
  have posA:=nonneg tag amin up.le
  have bd(i:Fin r):level tag i≤d:=Nat.lt_succ_iff.mp (tag.symm i).1.isLt
  have wh(i:Fin r):0≤h i ∧ h i≤1:=PriorityStock.weightBounds R1 (bd i)
  have good (i:Fin r)(live:level tag i<d):h i≤∑j,A i j*h j:=by
    change h i≤∑j,flux tag s u i j*h j
    rw [mass]
    let k:=level tag i
    have m (e:Fin (d+1)→Fin (d+1)):level tag (move tag e i)=(e (tag.symm i).1).val:=by simp [level,move,aim]
    have mid:level tag (move tag id i)=k:=m id
    have nxt:level tag (move tag right i)=k+1:=by rw [m];exact min_eq_left live
    have prv:level tag (move tag left i)=k-1:=m left
    dsimp only [h];rw [mid,nxt,prv]
    change PriorityStock.weight R d k≤_
    cases k with
    | zero=>
      have one:=PriorityStock.rootDrift (u:=u) (e:=s) rp dr d
      simp only [Nat.zero_add,Nat.zero_sub]
      linarith only [one]
    | succ j=>
      have step:=PriorityStock.interiorDrift (u:=u) (e:=s) rp di d j
      simp only [Nat.succ_sub_one];linarith only [step]
  let key:=tag (⟨0,by omega⟩,false)
  have lk:level tag key=0:=by simp [key,level]
  have seedp:0<1/(128*c):=by positivity
  have seedle:1/(128*c)≤1:=(div_le_one (by positivity)).mpr (by linarith only [r1,room])
  have Rdp:0<R^d:=pow_pos rp d
  have W: 8*(T:ℝ)*r*δ≤(1/(128*c))/R^d:=by
    apply (le_div_iff₀ Rdp).mpr
    apply (le_div_iff₀ (by positivity:0<128*c)).mpr
    change (T:ℝ)*(1024*c*r*R^d*δ)≤1 at money
    linarith only [money]
  have td:r*δ≤(T:ℝ)*(r*δ):=le_mul_of_one_le_left (by positivity) (by exact_mod_cast pos)
  have sr:u^d*(1/(128*c))≤r*δ:=(mul_le_mul tail (seedle.trans r1) seedp.le dp.le).trans_eq (mul_comm ..)
  refine ⟨net,key,?_⟩
  apply PriorityStock.seeded (A:=A) (h:=h) posA (fun i=>(row tag s u i).le.trans (sub_le_self _ sn)) (same tag s u)
    (fun i=>by simp [mild]) off (leak tag s u) (fun i=>(wh i).1) (fun i=>(wh i).2.trans (by norm_num)) good
    up.le (by linarith only [uq]) dp seedp.le key lk T
  rw [Fintype.card_fin]
  change _≤(1/(128*c))*PriorityStock.weight R d (level tag key)
  rw [lk,PriorityStock.weight,pow_zero]
  calc
    _ ≤ 8*(T:ℝ)*r*δ := by nlinarith only [td,mul_le_mul_of_nonneg_left sr (Nat.cast_nonneg T (α:=ℝ))]
    _ ≤ (1/(128*c))/R^d := W
    _ = _ := by ring
end
end LongTails.Proofs.SeparableLogisticReflectingPairs

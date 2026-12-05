import LongTails.Proofs.SeparableLogisticIsotonic.PeriodLadder
import LongTails.Proofs.SeparableLogisticIsotonic.ThermalWord
namespace LogisticRenewal.Motif.Ladder
noncomputable section
open LogisticRenewal.Thermal
def widths (k:ℕ→ℕ) (j:ℕ):ℕ:=k j+1
def word (Q:ℝ) (a:ℕ→ℝ) (k:ℕ→ℕ) (t:ℕ):ℝ:=
  let j:=owner (ends (widths k)) t
  rung Q (a j) (k j) (t-ends (widths k) j)
lemma at_slot (Q:ℝ) (a:ℕ→ℝ) (k:ℕ→ℕ) (j i:ℕ) (hi:i≤k j):
    word Q a k (ends (widths k) j+i)=rung Q (a j) (k j) i:=by
  have id:owner (ends (widths k)) (ends (widths k) j+i)=j:=owner_at _ (empty _) (increasing _ fun _=>Nat.succ_pos _) (Nat.le_add_right ..)
    (by rw [next];exact Nat.add_lt_add_left (Nat.lt_succ_of_le hi) _)
  simp [word,id]
lemma mass (Q:ℝ) (qp:0<Q) (a:ℕ→ℝ) (k:ℕ→ℕ) (n:ℕ):
    (∑i∈Finset.range (ends (widths k) n),word Q a k i)=∑i∈Finset.range n,a i:=by
  rw [←join];apply Finset.sum_congr rfl;intro j _
  apply Eq.trans _ (sum_rung qp (k j))
  apply Finset.sum_congr rfl;intro i hi;apply at_slot;exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
lemma positive {Q:ℝ} (qp:0<Q) (a:ℕ→ℝ) (ap:∀i,0<a i) (k:ℕ→ℕ) (t:ℕ):0<word Q a k t:=by
  unfold word rung;exact div_pos (mul_pos (ap _) (pow_pos qp _)) (geom_pos qp _)
lemma cert {Q C:ℝ} (q:2≤Q) (a:ℕ→ℝ) (ap:∀i,0<a i) (k:ℕ→ℕ) (N:ℕ)
    (old:∀j<N,∀v:ℕ→ℝ,(∀t,0<v t)→Monotone v→∑t∈Finset.range j,value (a t) ((a t)^2) (v t)≤C):
    ∀T<ends (widths k) N,∀v:ℕ→ℝ,(∀t,0<v t)→Monotone v→
    (cut Q)^2*(∑t∈Finset.range T,value (word Q a k t) ((word Q a k t)^2) (v t))≤C+1:=by
  intro T tm v vp vm
  let u:=ends (widths k)
  let j:=owner u T
  have z0:u 0=0:=empty _
  have inc:StrictMono u:=increasing _ fun _=>Nat.succ_pos _
  have ij:u j≤T ∧ T<u (j+1):=owner_slot _ z0 inc T
  have jn:j<N:=by by_contra! no;have le:=inc.monotone no;change T<u N at tm;omega
  have qp:0<Q:=by linarith
  have zp:0<cut Q:=by unfold cut;linarith only [one_div_le_one_div_of_le (by norm_num:0<(2:ℝ)) q]
  let p:=word Q a k
  let til i:=v (u i+k i)
  have ti:Monotone til:=by
    apply monotone_nat_of_le_succ;intro i;apply vm;change (u i+k i)≤u (i+1)+k (i+1)
    have eq:u (i+1)=u i+k i+1:=by simp only [u,next,widths,Nat.add_assoc]
    omega
  have all (i:ℕ):(cut Q)^2*(∑l∈Finset.range (widths k i),value (p (u i+l)) ((p (u i+l))^2) (v (u i+l)))≤value (a i) ((a i)^2) ((cut Q)^2*til i):=by
    let t (l:ℕ):=p (u i+l)
    have loc (l:ℕ) (hl:l≤k i):t l=rung Q (a i) (k i) l:=at_slot Q a k i l hl
    have total:(∑l∈Finset.range (k i+1),t l)=a i:=by
      apply Eq.trans _ (sum_rung qp (k i));apply Finset.sum_congr rfl;intro l hl;exact loc l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    apply fee zp.le t (fun l=>v (u i+l)) (fun _=>(positive qp a ap k _).le) (fun _=>(vp _).le) (vm.comp (monotone_const.add monotone_id)) total
    have bnd:=prefix_head (ap i).le q (k i) (k i);rw [sum_rung qp,←loc _ le_rfl] at bnd;exact bnd
  have part: (cut Q)^2*(∑t∈Finset.range (u j),value (p t) ((p t)^2) (v t))≤C:=by
    rw [←join (fun t=>value (p t) ((p t)^2) (v t)) (widths k) j,Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _=>all i).trans (old j jn _ (fun i=>mul_pos (sq_pos_of_pos zp) (vp _)) (monotone_const.mul ti (fun _=>sq_nonneg _) (fun _=>(vp _).le)))
  let l:=T-u j
  have close:u j+l=T:=by dsimp [l];omega
  rw [←close,Finset.sum_range_add,mul_add]
  apply add_le_add part
  cases hl:l with
  | zero=>simp
  | succ b=>
    have tw:u (j+1)=u j+k j+1:=by simp only [u,next,widths,Nat.add_assoc]
    have small:b≤k j:=by omega
    let sample i:=p (u j+i)
    apply partial_fee zp.le (v:=fun i=>v (u j+i)) sample (fun _=>(positive qp a ap k _).le) (fun _=>(vp _).le) (vm.comp (monotone_const.add monotone_id))
    have eq:(∑i∈Finset.range (b+1),sample i)=∑i∈Finset.range (b+1),rung Q (a j) (k j) i:=by
      apply Finset.sum_congr rfl;intro i hi;exact at_slot _ _ _ _ _ ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans small)
    rw [eq,show sample b=rung Q (a j) (k j) b from at_slot _ _ _ _ _ small]
    exact prefix_head (ap j).le q _ _
end
end LogisticRenewal.Motif.Ladder

import LongTails.Proofs.SeparableLogisticReflectingPairs.Witness
open Real LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticExactCalendar
namespace LongTails.Proofs.SeparableLogisticReflectingPairs
noncomputable section

def gain (d:ℕ)(δ:ℝ):ℝ:=min (1/4) (δ^(1/(d:ℝ)))
lemma gainSpec {d:ℕ}{δ:ℝ}(dp:0<δ)(rank:0<d):0<gain d δ ∧ gain d δ≤1/4 ∧ (gain d δ)^d≤δ:=by
  have q:=rpow_pos_of_pos dp (1/(d:ℝ))
  refine ⟨lt_min (by norm_num) q,min_le_left ..,?_⟩
  calc
    _ ≤ (δ^(1/(d:ℝ)))^d:=pow_le_pow_left₀ (le_min (by norm_num) q.le) (min_le_right ..) _
    _ = δ:=by rw [←rpow_mul_natCast dp.le,one_div_mul_cancel (by exact_mod_cast rank.ne' : (d:ℝ)≠0),rpow_one]

def count (n r d:ℕ)(c E:ℝ):ℕ:=
  let δ:=sqrt E
  let u:=gain d δ
  let R:=PriorityStock.ratio u (lossRate r c)
  let L:=log (64*(n:ℝ)*c^2/δ)
  ⌊1/(32768*δ*max (c*r*R^d) L)⌋₊

lemma paidPlan {p:Params}{d T:ℕ}{c:ℝ} (ep:0<p.ε)(rank:0<d) (room:2*(d+1)<(p.n:ℕ))
    (space:16*(p.n:ℝ)≤c)(price:64≤c)
    (fit:1+(1+2*((2*(d+1):ℕ):ℝ)/(((p.n:ℕ)-2*(d+1):ℕ):ℝ))^2≤c)
    (small:(p.n:ℝ)*p.ε≤1/8192)(pos:0<T)(cap:T≤count p.n (2*(d+1)) d c ((p.n:ℝ)*p.ε)):
    Nonempty (Paired.Plan p (2*(d+1)) ((p.n:ℕ)-2*(d+1)) T c):=by
  let n:ℕ:=p.n
  let r:=2*(d+1)
  let N:=n-r
  let E:=(n:ℝ)*p.ε
  let δ:=sqrt E
  let u:=gain d δ
  let R:=PriorityStock.ratio u (lossRate r c)
  let L:=log (64*(n:ℝ)*c^2/δ)
  let M:=max (c*r*R^d) L
  change r<n at room
  have hn:r+N=n:=by dsimp [N];omega
  have hN:1≤N:=by dsimp only [N];omega
  have rr:2≤r:=by dsimp only [r];omega
  have r0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have n1:1≤(n:ℝ):=by exact_mod_cast p.n.pos
  have np:0<(n:ℝ):=by linarith only [n1]
  have cp:0<c:=by linarith only [price]
  have En:0<E:=mul_pos np ep
  have dp:0<δ:=sqrt_pos.mpr En
  have de:δ^2=E:=sq_sqrt En.le
  have du:δ≤1:=by change E≤1/8192 at small;nlinarith only [de,small,sq_nonneg (δ-1)]
  have rs:16*(r:ℝ)≤c:=(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr room.le) (by norm_num)).trans space
  obtain ⟨up,uq,ud⟩:=gainSpec dp rank
  have sn:0≤lossRate r c:=(lossBounds (by omega) rs).1
  have Rp:0<R:=zero_lt_one.trans_le (PriorityStock.transfer up sn).1
  have c2:1≤c^2:=one_le_pow₀ (by linarith only [price]) (n:=2)
  have gl:0<L:=by
    apply log_pos;apply (lt_div_iff₀ dp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right n1 (sq_nonneg c),c2,du]
  have mp:0<M:=gl.trans_le (le_max_right ..)
  have denom:0<32768*δ*M:=by positivity
  change T≤⌊1/(32768*δ*M)⌋₊ at cap
  have paid: (T:ℝ)*(32768*δ*M)≤1:=(le_div_iff₀ denom).mp ((Nat.cast_le.mpr cap).trans (Nat.floor_le (by positivity)))
  have budget:(T:ℝ)*(1024*c*r*R^d*δ)≤1:=by
    have A:0≤c*r*R^d:=by positivity
    have B:c*r*R^d≤M:=le_max_left ..
    apply le_trans _ paid;apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg T)
    nlinarith only [mul_le_mul_of_nonneg_right B dp.le,mul_nonneg A dp.le]
  let tag:=LongTails.Proofs.SeparableLogisticPairedClock.index r (d+1) rfl
  obtain ⟨net,key,l,len,ok⟩:=witness tag (by omega) rs up uq dp ud T pos budget
  have cost:(T:ℝ)≤δ/(32768*E*L):=by
    have e1:0<32768*E*L:=by positivity
    apply (le_div_iff₀ e1).mpr
    have w: (T:ℝ)*(32768*δ*L)≤1:=by
      apply le_trans _ paid
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)) (Nat.cast_nonneg T)
    have v:=mul_le_mul_of_nonneg_right w dp.le
    rw [←de];linarith only [v]
  have fit':3*(r:ℝ)-1≤c:=by linarith only [rs,r0]
  exact ⟨⟨hn,rr,hN,price,fit',fit,δ,_,net,key,l,len,_,(fun i=>by split <;> positivity),
    (by simp),ok,dp,du,small,len.symm ▸ cost⟩⟩
end
end LongTails.Proofs.SeparableLogisticReflectingPairs

import LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource
import LongTails.Proofs.SeparableLogisticIsotonic.LogisticPilotSource

namespace LogisticRenewal.Motif.DoubleAtoms
noncomputable section
def twin (f:ℕ→ℝ) (N:ℕ) (B:ℝ) (i:ℕ) :=
  if i<2*N then if i%2=0 then f (i/2) else B*f (i/2) else (B+1)*f N

lemma even {f:ℕ→ℝ} {N j:ℕ} {B:ℝ} (h:j<N): twin f N B (2*j)=f j := by
  simp only [twin,ite_eq_left (show 2*j<2*N by omega),Nat.mul_mod_right,ite_true]
  congr 1; omega
lemma odd {f:ℕ→ℝ} {N j:ℕ} {B:ℝ} (h:j<N): twin f N B (2*j+1)=B*f j := by
  simp only [twin,ite_eq_left (show 2*j+1<2*N by omega),ite_eq_right (show ¬(2*j+1)%2=0 by omega)]
  congr 2; omega
lemma pairs (g:ℕ→ℝ) (k:ℕ):
    ∑i∈Finset.range (2*k),g i=∑i∈Finset.range k,(g (2*i)+g (2*i+1)):=by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ];ring

lemma two {B x y f:ℝ} (b:1≤B) (xp:0≤x) (order:x≤y) :
    value f (f^2) x+value (B*f) ((B*f)^2) y ≤
      (1+3/B)*value f (f^2) ((x+B*y)/(1+3/B)):=by
  have bp:0<B:=zero_lt_one.trans_le b
  have yn:=xp.trans order
  have gain:0<1+3/B:=by positivity
  have cross : 2*B*x*y≤2*B*y^2:=by nlinarith only [mul_le_mul_of_nonneg_right order (mul_nonneg bp.le yn)]
  have en:(x+B*y)^2≤(1+3/B)*(x^2+(B*y)^2):=by
    have h:0≤3/B*x^2:=by positivity
    have eq:3/B*(B*y)^2=3*B*y^2:=by field_simp
    nlinarith only [h,eq,cross,mul_nonneg bp.le (sq_nonneg y)]
  have en':(x+B*y)^2/(1+3/B)≤x^2+(B*y)^2:=(div_le_iff₀ gain).mpr (by linarith only [en,mul_comm (1+3/B) (x^2+(B*y)^2)])
  have scaled:=mul_le_mul_of_nonneg_left en' (sq_nonneg f)
  dsimp only [value]
  have a:(1+3/B)*(2*f*((x+B*y)/(1+3/B))-f^2*((x+B*y)/(1+3/B))^2)
        =2*f*(x+B*y)-f^2*((x+B*y)^2/(1+3/B)):=by field_simp
  rw [a];nlinarith only [scaled]

lemma cert {f:ℕ→ℝ} {N:ℕ} {B U:ℝ} (b:1≤B) (pay:U≤B)
    (src:tests f (fun i=>f i^2) 0 (N+1) U):
    tests (twin f N B) (fun i=>(twin f N B i)^2) 0 (2*N+1) (U+4):=by
  intro l hl v vp vm
  simp only [Nat.zero_add]
  let g:=1+3/B
  have bp:=zero_lt_one.trans_le b
  have gp:0<g:=by dsimp [g];positivity
  let comb (j:ℕ):=(v (2*j)+B*v (2*j+1))/g
  have cmp:Monotone comb:=by
    intro i j ij
    exact div_le_div_of_nonneg_right (add_le_add (vm (by omega)) (mul_le_mul_of_nonneg_left (vm (by omega)) bp.le)) gp.le
  let t i:=value (twin f N B i) ((twin f N B i)^2) (v i)
  have evenBound (k:ℕ) (hk:k≤N): (∑i∈Finset.range (2*k),t i)≤U+3:=by
    have bound:=src k (by omega) comb (fun i=>div_pos (add_pos (vp _) (mul_pos bp (vp _))) gp) cmp
    simp only [Nat.zero_add] at bound
    rw [pairs]
    have localBound (i:ℕ) (hi:i∈Finset.range k): t (2*i)+t (2*i+1)≤g*value (f i) ((f i)^2) (comb i):=by
      have h: i<N:=(Finset.mem_range.mp hi).trans_le hk
      dsimp only [t];rw [even h,odd h]
      exact two b (vp _).le (vm (by omega))
    have sum:=Finset.sum_le_sum localBound
    rw [←Finset.mul_sum] at sum
    have fit:g*U≤U+3:=by
      have h:=mul_le_mul_of_nonneg_left pay (show 0≤3/B by positivity)
      dsimp only [g]
      nlinarith only [h,show 3/B*B=3 by field_simp]
    exact sum.trans ((mul_le_mul_of_nonneg_left bound gp.le).trans fit)
  rcases Nat.mod_two_eq_zero_or_one l with h|h
  · have eq:l=2*(l/2):=by omega
    change (∑i∈Finset.range l,t i)≤_
    rw [eq];linarith only [evenBound (l/2) (by omega)]
  · have eq:l=2*(l/2)+1:=by omega
    have cap:t (2*(l/2))≤1:=by dsimp only [t,value];nlinarith only [sq_nonneg (1-twin f N B (2*(l/2))*v (2*(l/2)))]
    change (∑i∈Finset.range l,t i)≤_
    rw [eq,Finset.sum_range_succ];linarith only [evenBound (l/2) (by omega),cap]

end
end LogisticRenewal.Motif.DoubleAtoms

namespace LogisticRenewal.Motif.DoubleAtoms
open LogisticRenewal.PilotLedger LongTails.Proofs.SeparableLogisticIsotonic CalendarSource
open LogisticRenewal.Motif.Ladder LogisticRenewal.Thermal LogisticRenewal.Isotonic
noncomputable section

lemma totals (f:ℕ→ℝ) (N:ℕ) (B:ℝ) :
    roll (twin f N B) 0 (2*N)=(B+1)*roll f 0 N ∧
    roll (twin f N B) 0 (2*N+1)=(B+1)*roll f 0 (N+1) := by
  have first: roll (twin f N B) 0 (2*N)=(B+1)*roll f 0 N:=by
    simp only [roll,Nat.zero_add]
    rw [pairs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [even (Finset.mem_range.mp hj),odd (Finset.mem_range.mp hj)]
    ring
  refine ⟨first,?_⟩
  simp only [roll,Nat.zero_add] at first ⊢
  rw [Finset.sum_range_succ,Finset.sum_range_succ (f:=f),first,show twin f N B (2*N)=(B+1)*f N by simp [twin]]
  ring

lemma raw {f:ℕ→ℝ} {N:ℕ} {B Q:ℝ} (b:1≤B) (_q:1≤Q) (lo:∀i,1/2≤f i) (rise:∀i,f (i+1)≤Q*f i):
    (∀i,1≤2*twin f N B i) ∧ ∀i,twin f N B (i+1)≤(2*max B Q)*twin f N B i := by
  have bp:=zero_lt_one.trans_le b
  have kB:=le_max_left B Q
  have kQ:=le_max_right B Q
  have kp:1≤max B Q:=b.trans kB
  have fp (i:ℕ):0≤f i:=by linarith only [lo i]
  constructor
  · intro i
    unfold twin
    split_ifs with h parity
    · linarith only [lo (i/2)]
    · nlinarith only [mul_le_mul_of_nonneg_right b (fp (i/2)),lo (i/2)]
    · nlinarith only [mul_le_mul_of_nonneg_right b (fp N),lo N]
  · intro i
    rcases Nat.mod_two_eq_zero_or_one i with parity|parity
    · obtain ⟨j,rfl⟩ : ∃j,i=2*j:=⟨i/2,by omega⟩
      by_cases old:j<N
      · rw [odd old,even old]
        nlinarith only [mul_le_mul_of_nonneg_right kB (fp j),mul_nonneg (zero_le_one.trans kp) (fp j)]
      · simp only [twin,ite_eq_right (show ¬2*j+1<2*N by omega),ite_eq_right (show ¬2*j<2*N by omega)]
        exact le_mul_of_one_le_left (mul_nonneg (by linarith only [b]) (fp N)) (by linarith only [kp])
    · obtain ⟨j,rfl⟩ : ∃j,i=2*j+1:=⟨i/2,by omega⟩
      rw [show 2*j+1+1=2*(j+1) by omega]
      by_cases inside:j+1<N
      · rw [even inside,odd (by omega : j<N)]
        have h:Q≤(2*max B Q)*B:=by nlinarith only [kQ,mul_le_mul_of_nonneg_left b (zero_le_one.trans kp),kp]
        exact (rise j).trans (by nlinarith only [mul_le_mul_of_nonneg_right h (fp j)])
      by_cases last:j<N
      · have eq:j+1=N:=by omega
        rw [odd last]
        simp only [twin,ite_eq_right (show ¬2*(j+1)<2*N by omega)]
        rw [←eq]
        have fee:(B+1)*Q≤(2*max B Q)*B:=by
          nlinarith only [mul_le_mul_of_nonneg_left kQ (by linarith only [b]:0≤B+1),
            mul_le_mul_of_nonneg_left b (zero_le_one.trans kp)]
        exact (mul_le_mul_of_nonneg_left (rise j) (by linarith only [b])).trans
          (by nlinarith only [mul_le_mul_of_nonneg_right fee (fp j)])
      · simp only [twin,ite_eq_right (show ¬2*(j+1)<2*N by omega),ite_eq_right (show ¬2*j+1<2*N by omega)]
        exact le_mul_of_one_le_left (mul_nonneg (by linarith only [b]) (fp N)) (by linarith only [kp])

lemma doubled {A C:ℝ} {J:ℕ} (M:Source A C (C+16) J) (cn:0≤C):
    let B:=C+16
    let N:=M.core.N
    let p:=fun i=>2*twin M.core.f N B i
    tests p (fun i=>(p i)^2) 0 (2*N+1) (C+9) ∧
    (∀i,1≤p i) ∧ (∀i,p (i+1)≤4*B*p i) ∧
    roll p 0 (2*N+1)=8*(B+1)*M.F ∧ 2*roll p 0 (2*N)≤p (2*N) ∧
    2*envelope A C+1≤2*N+1 ∧ 2*N+1≤2*((envelope A C+2)*(J+1)):=by
  intro B N p
  have b:1≤B:=by dsimp [B];linarith only [cn]
  have src:=cert (f:=M.core.f) (N:=N) (B:=B) b (show (C+1)+4≤B by dsimp [B];linarith)
    (by intro i hi t tp tm; simpa only [pulseEnergy,mul_one] using M.core.fee i hi t tp tm)
  have scale:=unitPrice (v:=2) (d:=1) (by norm_num) (by norm_num) src
  have detail:=raw (N:=N) b (by linarith only [b]:1≤2*B) M.core.low M.core.next
  have m:=totals M.core.f N B
  have doubleMass (j:ℕ):roll p 0 j=2*roll (twin M.core.f N B) 0 j:=by
    simp only [roll,p,Finset.mul_sum]
  have mass:roll M.core.f 0 (N+1)=4*M.F:=by simpa only [roll,Nat.zero_add] using M.core.mass
  have last:2*roll M.core.f 0 N≤M.core.f N:=by simpa only [roll,Nat.zero_add] using M.core.last
  refine ⟨?_,detail.1,?_,?_,?_,?_,?_⟩
  · intro i hi t tp tm
    simpa only [pulseEnergy,mul_one,one_pow,div_one,show C+1+4+4=C+9 by ring] using scale i hi t tp tm
  · intro i
    have e:=detail.2 i
    rw [max_eq_right (by linarith only [b]:B≤2*B)] at e
    dsimp only [p];linarith only [e]
  · rw [doubleMass,m.2,mass];ring
  · rw [doubleMass,m.1]
    dsimp only [p];rw [show twin M.core.f N B (2*N)=(B+1)*M.core.f N by simp [twin]]
    nlinarith only [mul_le_mul_of_nonneg_left last (by linarith only [b]:0≤B+1)]
  · have ne:=M.core.length
    dsimp only [N]
    omega
  · have nv:=M.core.size
    dsimp only [N]
    rw [show envelope A C+2=envelope A C+1+1 by omega]
    omega
end
end LogisticRenewal.Motif.DoubleAtoms

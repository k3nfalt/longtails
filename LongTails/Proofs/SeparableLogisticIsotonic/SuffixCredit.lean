import LongTails.Proofs.SeparableLogisticIsotonic.IsotonicPrefix
import LongTails.Proofs.SeparableLogisticIsotonic.PoolBudget

namespace LogisticRenewal.PilotLedger
open Motif
noncomputable section

def Bill (p e : ℕ → ℝ) (s n : ℕ) (C : ℝ) :=
  ∀ v : ℕ → ℝ, (∀ i, 0 < v i) → Monotone v →
    ∑ i ∈ Finset.range n, value (p (s+i)) (e (s+i)) (v i) ≤ C

lemma split {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i) {s k n : ℕ}
    (kp : 0 < k) {C : ℝ} (bill : Bill p e s (k+n) C)
    (tail : PilotFrontier.Ceiling p e (s+k) n (height p e s k)) :
    Bill p e (s+k) n (C-(roll p s k)^2/roll e s k) := by
  let U := roll p s k / roll e s k
  have sp := roll_pos p pp s kp
  have vp := roll_pos e ep s kp
  have up : 0<U := div_pos sp vp
  have id : U * height p e s k = 1 := by dsimp [U,height]; field_simp
  have good j (hj : j ≤ n) : 0 ≤ ∑ i ∈ Finset.range j, (p (s+k+i) - U*e (s+k+i)) := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    apply sub_nonneg.mpr
    change U * roll e (s+k) j ≤ roll p (s+k) j
    simpa only [←mul_assoc,id,one_mul] using mul_le_mul_of_nonneg_left (tail j hj) up.le
  intro v _ vm
  let w i := if i<k then U else max U (v (i-k))
  have wm : Monotone w := by
    intro i j hij
    dsimp only [w]
    split_ifs with hi hj hj
    · exact le_rfl
    · exact le_max_left ..
    · omega
    · exact max_le_max_left _ (vm (by omega))
  have wp i : 0 < w i := by dsimp only [w];split <;> first | exact up | exact up.trans_le (le_max_left ..)
  have cost := bill w wp wm
  rw [Finset.sum_range_add] at cost
  have first : (∑ i ∈ Finset.range k,value (p (s+i)) (e (s+i)) (w i)) =
      (roll p s k)^2/roll e s k := by
    calc _ = ∑ i ∈ Finset.range k,value (p (s+i)) (e (s+i)) U :=
           Finset.sum_congr rfl fun i hi => by rw [show w i=U from ite_eq_left (Finset.mem_range.mp hi)]
         _ = _ := by rw [test_const];dsimp [U];field_simp [vp.ne'];ring
  rw [first] at cost
  have more := pooled_floor (fun i => p (s+k+i)) (fun i => e (s+k+i)) v n
    (fun i _ => (ep _).le) vm U good
  simp only [w, Nat.not_lt.mpr (Nat.le_add_right k _), ite_false, Nat.add_sub_cancel_left,
    ←Nat.add_assoc] at cost
  linarith only [more,cost]

lemma rescale {p e l : ℕ → ℝ} (pp : ∀ i, 0 ≤ p i) (ep : ∀ i, 0 ≤ e i)
    {s n : ℕ} {C r : ℝ} (rp : 0 < r) (bounds : ∀ i < n, r ≤ l (s+i) ∧ l (s+i) ≤ 1)
    (cert : Bill p e s n C) : Bill (fun j => l j*p j) (fun j => (l j)^2*e j) s n (C/r^2) := by
  intro v vp vm
  apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
  rw [mul_comm, Finset.mul_sum]
  have old := cert (fun i => r^2*v i) (fun i => mul_pos (sq_pos_of_pos rp) (vp i))
    (fun i j h => mul_le_mul_of_nonneg_left (vm h) (sq_nonneg r))
  apply le_trans _ old
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨lo,up⟩ := bounds i (Finset.mem_range.mp hi)
  have sq := sub_nonneg.mpr (pow_le_pow_left₀ rp.le lo 2)
  dsimp only [value]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg r) (ep (s+i))) (sq_nonneg (v i))) sq,
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg r) (pp (s+i))) (vp i).le) (sub_nonneg.mpr up)]

def cut (k : ℕ) (r : ℝ) (i : ℕ) : ℝ := if k ≤ i then r else 1

lemma crop {p e : ℕ → ℝ} (pp : ∀ i, 0 ≤ p i) (ep : ∀ i, 0 ≤ e i)
    {s n k : ℕ} {C Q r : ℝ} (half : 1/2 ≤ r) (one : r ≤ 1) (cq : C ≤ Q)
    (cert : Bill p e s n C) :
    Bill (fun j => cut k r j*p j) (fun j => (cut k r j)^2*e j) s n
      (C + if k < s+n then 8*(1-r)*Q else 0) := by
  by_cases active : k < s+n
  · rw [ite_eq_left active]
    have rp : 0 < r := by linarith only [half]
    have hx := rescale pp ep rp (l:=cut k r) (s:=s) (n:=n) (by
      intro i _
      unfold cut
      split <;> simp [one]) cert
    have qn : 0 ≤ Q := by
      by_contra! qneg
      have cneg : C < 0 := cq.trans_lt qneg
      let a := roll p s n
      let b := roll e s n
      have an : 0 ≤ a := Finset.sum_nonneg fun _ _ => pp _
      have bn : 0 ≤ b := Finset.sum_nonneg fun _ _ => ep _
      let t := min 1 ((-C)/(b+1))
      have tp : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr cneg) (by linarith))
      have tl : t ≤ 1 := min_le_left ..
      have tz : t*(b+1) ≤ -C := (le_div_iff₀ (by linarith)).mp (min_le_right ..)
      have test := cert (fun _ => t) (fun _ => tp) monotone_const
      rw [test_const] at test
      change 2*t*a-t^2*b ≤ C at test
      nlinarith only [test,tz,mul_nonneg tp.le an,mul_nonneg tp.le (mul_nonneg (sub_nonneg.mpr tl) bn),tp]
    intro v vp vm
    apply (hx v vp vm).trans
    have small : (1/4:ℝ) ≤ r^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr half) (add_nonneg rp.le (by norm_num : 0≤(1/2:ℝ)))]
    apply (div_le_iff₀ (sq_pos_of_pos rp)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr cq) (sub_nonneg.mpr (show r^2 ≤ 1 by simpa using pow_le_pow_left₀ rp.le one 2)),
      mul_le_mul_of_nonneg_left (show 1-r^2 ≤ 2*(1-r) by nlinarith only [sq_nonneg (1-r)]) qn,
      mul_le_mul_of_nonneg_left small (mul_nonneg (sub_nonneg.mpr one) qn)]
  · rw [ite_eq_right active,add_zero]
    intro v vp vm
    convert cert v vp vm using 1
    apply Finset.sum_congr rfl
    intro i hi
    have h : ¬k ≤ s+i := by have := Finset.mem_range.mp hi; omega
    simp [cut,h]

end
end LogisticRenewal.PilotLedger

namespace LogisticRenewal.PilotFunding
open LogisticRenewal.Motif
noncomputable section

lemma nominalRent {n:ℕ} (p e w:ℕ→ℝ) (wm:Monotone w) (wn:∀i,0≤w i) (pn:∀i,0≤p i) (en:∀i,0≤e i)
    {S V H:ℝ} (sp:0<S) (vp:0<V) (mass:∑i∈Finset.range n,p i=S)
    (energy:∑i∈Finset.range n,e i=V) (height:H*S=V)
    (peak:∀k≤n,(∑i∈Finset.range k,e i)≤H*∑i∈Finset.range k,p i):
    let A:=∑i∈Finset.range n,p i*w i
    let E:=∑i∈Finset.range n,e i*(w i)^2
    0<E → A^2/E≤S^2/V:=by
  intro A E ep
  let t:=A/E
  let h:=S/V
  have ap:0≤A:=Finset.sum_nonneg (fun i _=>mul_nonneg (pn _) (wn _))
  have tp:0≤t:=div_nonneg ap ep.le
  have hp:0≤h:=div_nonneg sp.le vp.le
  have id:h*H=1:=by dsimp only [h];field_simp;linarith only [height]
  have pay(k:ℕ)(kn:k≤n):0≤∑i∈Finset.range k,(p i-h*e i):=by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,sub_nonneg]
    have le:=mul_le_mul_of_nonneg_left (peak k kn) hp
    rwa [←mul_assoc,id,one_mul] at le
  have paid:=pool_best p e (fun i=>t*w i) n (fun i _=>en _) (fun i j ij=>mul_le_mul_of_nonneg_left (wm ij) tp) h pay
    (by rw [Finset.sum_sub_distrib,←Finset.mul_sum,mass,energy,div_mul_cancel₀ S vp.ne',sub_self])
  have full:(∑i∈Finset.range n,value (p i) (e i) (t*w i))=2*t*A-t^2*E:=by
    dsimp only [A,E];rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i _;dsimp only [value];ring
  have fixed:(∑i∈Finset.range n,value (p i) (e i) h)=2*h*S-h^2*V:=by
    rw [←mass,←energy,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i _;dsimp only [value];ring
  rw [full,fixed] at paid
  have left:2*t*A-t^2*E=A^2/E:=by dsimp only [t];field_simp;ring
  have right:2*h*S-h^2*V=S^2/V:=by dsimp only [h];field_simp;ring
  rwa [left,right] at paid

end
end LogisticRenewal.PilotFunding

namespace LogisticRenewal.PilotFunding
noncomputable section

lemma expansion {D Q A B u S s a E:ℝ}
    (dp:0<D) (qp:0<Q) (ap:0<A) (sp:0<S) (ss:0<s)
    (threshold:512*Q≤D^2) (reserve:256*B≤D^2*A^2)
    (terminal:1+u≤2 ∨ A^2*Q*(1+u)≤B)
    (inner:D*s≤Q*a) (radius:a^2≤4*E) (outer:Q*E≤S^2*(1+u)):
    8*s≤S:=by
  have cut:256*(Q*(1+u))≤D^2:=by
    rcases terminal with h|h
    · nlinarith only [threshold,mul_le_mul_of_nonneg_left h qp.le]
    · apply le_of_mul_le_mul_right (a:=A^2) _ (sq_pos_of_pos ap)
      nlinarith only [h,reserve]
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) sp.le
  apply le_of_mul_le_mul_right (a:=D^2) _ (sq_pos_of_pos dp)
  have nested:=pow_le_pow_left₀ (mul_pos dp ss).le inner 2
  have obs:=mul_le_mul_of_nonneg_left outer qp.le
  have en:=mul_le_mul_of_nonneg_left radius (sq_nonneg Q)
  nlinarith only [nested,obs,en,mul_le_mul_of_nonneg_right cut (sq_nonneg S)]

end
end LogisticRenewal.PilotFunding

namespace LogisticRenewal.PilotLedger
open Motif PilotFrontier
noncomputable section

structure Account (p e : ℕ → ℝ) (s : ℕ) (Q : ℝ) (a v : ℕ → ℝ) (t : ℕ) (q : ℝ) where
  weight : ℕ → ℝ
  decreasing : Antitone weight
  positive : ∀ i, 0 < weight i
  amplitude : ∀ i, a i = weight i * p i
  energy : ∀ i, v i = (weight i)^2 * e i
  start : s ≤ t
  cheaper : q ≤ Q
  paid : (roll p s (t-s))^2 ≤ (Q-q)*roll e s (t-s)

def Account.beginning (p e : ℕ → ℝ) (s : ℕ) (Q : ℝ) : Account p e s Q p e s Q where
  weight := fun _ => 1
  decreasing := antitone_const
  positive := by simp
  amplitude := by simp
  energy := by simp
  start := le_rfl
  cheaper := le_rfl
  paid := by simp [roll]

def Account.contract {p e a v : ℕ → ℝ} {s t j : ℕ} {Q q r : ℝ} (rp : 0 < r) (ru : r ≤ 1)
    (A : Account p e s Q a v t q) :
    Account p e s Q (fun i => cut j r i*a i) (fun i => (cut j r i)^2*v i) t q where
  weight i := cut j r i*A.weight i
  decreasing i k hik := by
    have dec : cut j r k ≤ cut j r i := by unfold cut;split_ifs <;> first | exact le_rfl | exact ru | omega
    have pos : 0 ≤ cut j r k := by unfold cut;split <;> positivity
    exact mul_le_mul dec (A.decreasing hik) (A.positive k).le (pos.trans dec)
  positive i := by unfold cut;split <;> exact mul_pos (by positivity) (A.positive _)
  amplitude i := by rw [A.amplitude, mul_assoc]
  energy i := by rw [A.energy, mul_pow, mul_assoc]
  start := A.start
  cheaper := A.cheaper
  paid := A.paid

lemma rentReference {p e a v : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i)
    {s t k : ℕ} {Q q : ℝ} (acc : Account p e s Q a v t q) (kp : 0 < k)
    (attained : Ceiling a v t k (height a v t k)) :
    (roll p t k)^2/roll e t k ≤ (roll a t k)^2/roll v t k := by
  have an i : 0 < a i := (acc.amplitude i).symm ▸ mul_pos (acc.positive _) (pp _)
  have vn i : 0 < v i := (acc.energy i).symm ▸ mul_pos (sq_pos_of_pos (acc.positive _)) (ep _)
  have atest := PilotFunding.nominalRent (n:=k) (fun j => a (t+j)) (fun j => v (t+j))
    (fun j => 1/acc.weight (t+j))
    (fun i j h => one_div_le_one_div_of_le (acc.positive _) (acc.decreasing (Nat.add_le_add_left h t)))
    (fun j => (one_div_pos.mpr (acc.positive _)).le) (fun j => (an _).le) (fun j => (vn _).le)
    (roll_pos a an t kp) (roll_pos v vn t kp) rfl rfl
    (H:=height a v t k) (div_mul_cancel₀ _ (roll_pos a an t kp).ne') attained
  have pa i : a i*(1/acc.weight i) = p i := by rw [acc.amplitude];field_simp [(acc.positive i).ne']
  have ve i : v i*(1/acc.weight i)^2 = e i := by rw [acc.energy];field_simp [(acc.positive i).ne']
  simpa only [roll,pa,ve] using (atest (by simpa only [roll,ve] using roll_pos e ep t kp))

lemma sumPrice {a b u v C D : ℝ} (up : 0 ≤ u) (vp : 0 ≤ v) (cp : 0 ≤ C) (dp : 0 ≤ D)
    (low : a^2 ≤ C*u) (high : b^2 ≤ D*v) : (a+b)^2 ≤ (C+D)*(u+v) := by
  have cross : 2*a*b ≤ C*v+D*u := by
    have h := mul_le_mul low high (sq_nonneg _) (mul_nonneg cp up)
    have left : (2*a*b)^2 ≤ (C*v+D*u)^2 := by
      nlinarith only [h, sq_nonneg (C*v-D*u)]
    exact le_of_sq_le_sq left (add_nonneg (mul_nonneg cp vp) (mul_nonneg dp up))
  nlinarith only [low,high,cross]

def Account.right {p e a v : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i)
    {s t k : ℕ} {Q q : ℝ} (A : Account p e s Q a v t q) (kp : 0 < k)
    (attained : Ceiling a v t k (height a v t k)) :
    Account p e s Q a v (t+k) (q-(roll a t k)^2/roll v t k) := by
  let F := (roll a t k)^2/roll v t k
  have en i : 0 < v i := (A.energy i).symm ▸ mul_pos (sq_pos_of_pos (A.positive _)) (ep _)
  have fn : 0 ≤ F := div_nonneg (sq_nonneg _) (roll_pos v en t kp).le
  have re := (div_le_iff₀ (roll_pos e ep t kp)).mp (rentReference pp ep A kp attained)
  refine ⟨A.weight,A.decreasing,A.positive,A.amplitude,A.energy,by have := A.start;omega,
    by change q-F ≤ Q;linarith only [fn,A.cheaper],?_⟩
  have h := A.start
  have all := sumPrice (show 0 ≤ roll e s (t-s) from Finset.sum_nonneg fun _ _ => (ep _).le)
    (roll_pos e ep t kp).le (sub_nonneg.mpr A.cheaper) fn A.paid re
  rw [show t+k-s=(t-s)+k by omega, roll_add, roll_add, show s+(t-s)=t by omega]
  change _ ≤ (Q-(q-F))*_
  rwa [show Q-(q-F)=(Q-q)+F by ring]

end
end LogisticRenewal.PilotLedger

namespace LogisticRenewal.PilotLedger
open Motif PilotFrontier PilotFunding
noncomputable section

lemma markerShare {p e a v : ℕ → ℝ} (pp : ∀ i, 0 ≤ p i) {s t l : ℕ} {Q q D : ℝ}
    (acc : Account p e s Q a v t q) (dn : 0 ≤ D)
    (inner : D * roll a t l ≤ q*a (t+l)) : D * roll p t l ≤ Q*p (t+l) := by
  have charged : acc.weight (t+l) * roll p t l ≤ roll a t l := by
    unfold roll
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [acc.amplitude]
    exact mul_le_mul_of_nonneg_right (acc.decreasing (by have := Finset.mem_range.mp hi;omega)) (pp _)
  have h := mul_le_mul_of_nonneg_left charged dn
  rw [acc.amplitude] at inner
  apply le_of_mul_le_mul_left (a:=acc.weight (t+l)) _ (acc.positive _)
  have cap := mul_le_mul_of_nonneg_right acc.cheaper (pp (t+l))
  nlinarith only [h,inner,mul_le_mul_of_nonneg_left cap (acc.positive (t+l)).le]

lemma exposurePair {p e a v : ℕ → ℝ} (pp : ∀ i, 0 < p i) (en : ∀ i, 0 ≤ e i)
    (e4 : ∀ i, (p i)^2 ≤ 4*e i) {s t m l : ℕ} {Q q D α B u : ℝ}
    (acc : Account p e s Q a v t q) (lp : 0 < l) (nested : t+l < s+m)
    (sameDose : 3 * roll p s m ≤ 8 * roll p s (t+l-s))
    (dp : 0 < D) (qp : 0 < Q) (ap : 0 < α)
    (threshold : 512*Q ≤ D^2) (reserve : 256*B ≤ D^2*α^2)
    (gate : 1+u ≤ 2 ∨ α^2*Q*(1+u) ≤ B)
    (inner : D*roll a t l ≤ q*a (t+l)) (outer : Q*roll e s m ≤ (roll p s m)^2*(1+u)) :
    Q ≤ 16*(1+u)*(Q-q) := by
  have st := acc.start
  have mp : 0 < m := by omega
  have S := roll_pos p pp s mp
  have ip := roll_pos p pp t lp
  have idx : s+(t+l-s)=t+l := by omega
  have single : e (t+l) ≤ roll e s m := by
    rw [←idx]
    exact Finset.single_le_sum (f:=fun i => e (s+i)) (fun _ _ => en _) (Finset.mem_range.mpr (by omega))
  have grows := expansion dp qp ap S ip threshold reserve gate
    (markerShare (fun i => (pp i).le) acc dp.le inner) (le_trans (e4 _) (by linarith only [single])) outer
  rw [show t+l-s = (t-s)+l by omega, roll_add, show s+(t-s)=t by omega] at sameDose
  have mass : roll p s m /4 ≤ roll p s (t-s) := by linarith only [sameDose,grows]
  have earlier := roll_mono e en s (by omega : t-s ≤ m)
  have charged := acc.paid.trans (mul_le_mul_of_nonneg_left earlier (sub_nonneg.mpr acc.cheaper))
  have cut := (pow_le_pow_left₀ (div_nonneg S.le (by norm_num)) mass 2).trans charged
  apply le_of_mul_le_mul_right (a:=(roll p s m)^2) _ (sq_pos_of_pos S)
  nlinarith only [mul_le_mul_of_nonneg_right cut qp.le,
    mul_le_mul_of_nonneg_right outer (sub_nonneg.mpr acc.cheaper)]

end
end LogisticRenewal.PilotLedger

namespace LogisticRenewal.PilotLedger
open Motif PilotFrontier PilotFunding
noncomputable section

structure Tariff where
  floor : ℝ
  topFee : ℝ
  potential : ℝ → ℝ
  monotone : ∀ {a b}, floor ≤ a → a ≤ b → potential a ≤ potential b
  floor_pos : 0 < floor
  fee_nonneg : 0 ≤ topFee

def Tariff.allowance (T : Tariff) (root : ℝ) :=
  T.potential root - T.potential T.floor + T.topFee

structure Exposure (D : ℝ) (T : Tariff) where
  p : ℕ → ℝ
  e : ℕ → ℝ
  s : ℕ
  m : ℕ
  Q : ℝ
  u : ℝ
  α : ℝ
  B : ℝ
  fee : ℝ
  pos : ∀ i, 0 < p i
  nonneg : ∀ i, 0 ≤ e i
  radius : ∀ i, (p i)^2 ≤ 4*e i
  price : 1 ≤ Q
  un : 0 ≤ u
  alpha : 0 < α
  threshold : 512*Q ≤ D^2
  reserve : 256*B ≤ D^2*α^2
  gate : 1+u ≤ 2 ∨ α^2*Q*(1+u) ≤ B
  top : Q*roll e s m ≤ (roll p s m)^2*(1+u)
  fee_nonneg : 0 ≤ fee
  activePrice : T.floor ≤ Q
  last : fee ≤ T.topFee
  retired : ∀ q, T.floor ≤ q → q ≤ Q → Q ≤ 16*(1+u)*(Q-q) →
    fee ≤ T.potential Q - T.potential q

inductive Credit (D : ℝ) (T : Tariff) (root : ℝ) (p e : ℕ → ℝ) (s stop obs : ℕ) (Q : ℝ) (spent : ℝ) : Type
  | fresh : spent ≤ 0 → Credit D T root p e s stop obs Q spent
  | previous (x : Exposure D T) (a : Account x.p x.e x.s x.Q p e s Q)
      (active : 3*roll x.p x.s x.m ≤ 8*roll x.p x.s (obs-x.s))
      (inside : stop ≤ x.s+x.m)
      (paid : spent ≤ T.potential root - T.potential x.Q + x.fee) :
      Credit D T root p e s stop obs Q spent

lemma Credit.bound {D root Q spent : ℝ} {T : Tariff} {p e : ℕ → ℝ} {s stop obs : ℕ}
    (cr : Credit D T root p e s stop obs Q spent) (cover : T.floor ≤ root) :
    spent ≤ T.allowance root := by
  unfold Tariff.allowance
  cases cr with
  | fresh h =>
    linarith only [T.monotone le_rfl cover,T.fee_nonneg,h]
  | previous x a active inside paid =>
    linarith only [T.monotone le_rfl x.activePrice,x.last,paid]

def Credit.shorter {D root Q spent : ℝ} {T : Tariff} {p e : ℕ → ℝ} {s stop newStop obs : ℕ}
    (cr : Credit D T root p e s stop obs Q spent) (short : newStop ≤ stop) :
    Credit D T root p e s newStop obs Q spent := by
  cases cr with
  | fresh h => exact .fresh h
  | previous x a active inside paid => exact .previous x a active (short.trans inside) paid

def Credit.cropIdle {D root Q spent r : ℝ} {T : Tariff} {p e : ℕ → ℝ} {s stop newStop obs j : ℕ}
    (cr : Credit D T root p e s stop obs Q spent) (short : newStop ≤ stop) (rp : 0 < r) (ru : r ≤ 1) :
    Credit D T root (fun i => cut j r i*p i) (fun i => (cut j r i)^2*e i) s newStop obs Q spent := by
  cases cr with
  | fresh h => exact .fresh h
  | previous x a active inside paid => exact .previous x (a.contract rp ru) active (short.trans inside) paid

def Credit.right {D root Q spent : ℝ} {T : Tariff} {p e : ℕ → ℝ} {s stop obs k : ℕ}
    (cr : Credit D T root p e s stop obs Q spent)
    (kp : 0 < k) (line : Ceiling p e s k (height p e s k)) :
    Credit D T root p e (s+k) stop obs (Q-(roll p s k)^2/roll e s k) spent := by
  cases cr with
  | fresh h => exact .fresh h
  | previous x a active inside paid =>
    have ep i : 0 < x.e i := by
      have pos := sq_pos_of_pos (x.pos i)
      linarith only [pos,x.radius i]
    exact .previous x (a.right x.pos ep kp line) active inside paid

def Credit.replace {D root spent r : ℝ} {T : Tariff} (y : Exposure D T) {j obs : ℕ}
    (cr : Credit D T root y.p y.e y.s (y.s+y.m+1) obs y.Q spent)
    (dp : 0 < D) (under : y.Q ≤ root) (mp : 0 < y.m)
    (reaches : obs ≤ y.s+y.m) (active : 3*roll y.p y.s y.m ≤ 8*roll y.p y.s (obs-y.s))
    (inner : D*roll y.p y.s y.m ≤ y.Q*y.p (y.s+y.m)) (rp : 0 < r) (ru : r ≤ 1) :
    Credit D T root (fun i => cut j r i*y.p i) (fun i => (cut j r i)^2*y.e i)
      y.s (y.s+y.m) obs y.Q (spent+y.fee) := by
  apply Credit.previous y ((Account.beginning y.p y.e y.s y.Q).contract rp ru) active le_rfl
  have yp := zero_lt_one.trans_le y.price
  have rootOrder := T.monotone y.activePrice under
  cases cr with
  | fresh h =>
    linarith only [h,rootOrder]
  | previous x a paid inside cost =>
    have stretch := roll_mono x.p (fun i => (x.pos i).le) x.s (by omega : obs-x.s ≤ y.s+y.m-x.s)
    have xp := zero_lt_one.trans_le x.price
    have dec := exposurePair x.pos x.nonneg x.radius a mp (by omega)
      (paid.trans (mul_le_mul_of_nonneg_left stretch (by norm_num)))
      dp xp x.alpha x.threshold x.reserve x.gate inner x.top
    have prev := x.retired y.Q y.activePrice a.cheaper dec
    linarith only [cost,prev]

end
end LogisticRenewal.PilotLedger

namespace LogisticRenewal.PilotLedger
open Motif PilotFrontier
noncomputable section

structure State (D : ℝ) (T : Tariff) (root reserve : ℝ) (p e : ℕ → ℝ) (s stop : ℕ) (Q : ℝ) where
  under : Q ≤ root
  spent : ℕ → ℝ
  credit : ∀ i, s ≤ i → i < stop → Credit D T root p e s stop i Q (spent i)
  bill : ∀ i, s ≤ i → i < stop → Bill p e s (i-s) (Q-reserve+spent i)
  raw : ∀ i, s ≤ i → i < stop → 0 ≤ T.floor*Real.log (p i)+spent i

def State.initial {D root reserve : ℝ} {T : Tariff} {p e : ℕ → ℝ} {s n : ℕ}
    (raw : ∀ i, 1 ≤ p i) (bounds : tests p e s n (root-reserve)) :
    State D T root reserve p e s (s+n) root where
  under := le_rfl
  spent _ := 0
  credit _ _ _ := .fresh le_rfl
  bill i lo hi := by simpa [Bill] using bounds (i-s) (by omega)
  raw i _ _ := by simpa using mul_nonneg T.floor_pos.le (Real.log_nonneg (raw i))

lemma State.cap {D root reserve Q : ℝ} {T : Tariff} {p e : ℕ → ℝ} {s n : ℕ}
    (st : State D T root reserve p e s (s+n) Q) (cover : T.floor ≤ root)
    (budget : T.allowance root+D ≤ reserve) :
    tests p e s n (Q-D) := by
  intro j hj v vp vm
  have i := st.credit (s+j) (by omega) (by omega)
  have bill := st.bill (s+j) (by omega) (by omega)
  simp only [Nat.add_sub_cancel_left] at bill
  linarith only [bill v vp vm,i.bound cover,budget]

lemma State.price {D root reserve Q : ℝ} {T : Tariff} {p e : ℕ → ℝ} {s n : ℕ}
    (st : State D T root reserve p e s (s+n) Q) (np : 0 < n) (cover : T.floor ≤ root)
    (budget : T.allowance root+D ≤ reserve) : D ≤ Q := by
  have zero := st.cap cover budget 0 np (fun _ => 1) (by simp) monotone_const
  simpa [sub_nonneg] using zero

def State.left {D root reserve Q : ℝ} {T : Tariff} {p e : ℕ → ℝ} {s stop stop' : ℕ}
    (st : State D T root reserve p e s stop Q) (h : stop' ≤ stop) :
    State D T root reserve p e s stop' Q where
  under := st.under
  spent := st.spent
  credit i lo hi := (st.credit i lo (hi.trans_le h)).shorter h
  bill i lo hi := st.bill i lo (hi.trans_le h)
  raw i lo hi := st.raw i lo (hi.trans_le h)

def State.right {D root reserve Q : ℝ} {T : Tariff} {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i)
    (ep : ∀ i, 0 < e i) {s k n : ℕ} (st : State D T root reserve p e s (s+k+n+1) Q)
    (kp : 0 < k) (line : Ceiling p e s k (height p e s k))
    (tail : Ceiling p e (s+k) n (height p e s k)) :
    State D T root reserve p e (s+k) (s+k+n+1) (Q-(roll p s k)^2/roll e s k) where
  under := (sub_le_self _ (div_nonneg (sq_nonneg _) (roll_pos e ep s kp).le)).trans st.under
  spent := st.spent
  credit i lo hi := (st.credit i (by omega) hi).right kp line
  bill i lo hi := by
    have cert := st.bill i (by omega) hi
    rw [show i-s=k+(i-(s+k)) by omega] at cert
    have next := split pp ep kp cert (fun j hj => tail j (by omega))
    convert next using 1; ring
  raw i lo hi := st.raw i (by omega) hi

lemma logPayment {D Q r : ℝ} (dp : 0 < D) (dq : D ≤ Q) (half : 1/2 ≤ r) (ru : r ≤ 1) :
    0 ≤ D*Real.log r + 8*(1-r)*Q := by
  have rp : 0 < r := by linarith only [half]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr rp)
  rw [Real.log_inv] at h
  have two : 1/r ≤ 2 := (div_le_iff₀ rp).mpr (by linarith only [half])
  have compare := mul_le_mul_of_nonneg_right two (sub_nonneg.mpr ru)
  rw [mul_sub, mul_one, one_div_mul_cancel rp.ne'] at compare
  rw [one_div] at compare
  nlinarith only [h,compare,mul_le_mul_of_nonneg_left (show -Real.log r ≤ 2*(1-r) by linarith only [h,compare]) dp.le,
    mul_le_mul_of_nonneg_right dq (sub_nonneg.mpr ru),mul_nonneg dp.le (sub_nonneg.mpr ru)]

def State.cropped {D root reserve r : ℝ} {T : Tariff} (y : Exposure D T) {j : ℕ}
    (st : State D T root reserve y.p y.e y.s (y.s+y.m+1) y.Q) (dp : 0 < D)
    (mp : 0 < y.m) (half : 1/2 ≤ r) (ru : r ≤ 1)
    (fee : y.fee = 8*(1-r)*y.Q)
    (late : 3*roll y.p y.s y.m ≤ 8*roll y.p y.s (j-y.s))
    (inner : D*roll y.p y.s y.m ≤ y.Q*y.p (y.s+y.m))
    (cover : T.floor ≤ root) (budget : T.allowance root+D ≤ reserve) :
    State D T root reserve (fun i => cut j r i*y.p i) (fun i => (cut j r i)^2*y.e i)
      y.s (y.s+y.m) y.Q := by
  have rp : 0 < r := by linarith only [half]
  refine ⟨st.under,fun i => st.spent i + if j ≤ i then y.fee else 0, ?_, ?_, ?_⟩
  · intro i lo hi
    have old := st.credit i lo (by omega)
    by_cases active : j ≤ i
    · rw [ite_eq_left active]
      have start := roll_mono y.p (fun t => (y.pos t).le) y.s (Nat.sub_le_sub_right active y.s)
      exact old.replace y dp st.under mp hi.le
        (late.trans (mul_le_mul_of_nonneg_left start (by norm_num))) inner rp ru
    · rw [ite_eq_right active,add_zero]
      exact old.cropIdle (by omega) rp ru
  · intro i lo hi
    have prev := st.bill i lo (by omega)
    have old := st.credit i lo (by omega)
    have hcap : y.Q-reserve+st.spent i ≤ y.Q := by linarith only [old.bound cover,budget,dp]
    have cx := crop (k:=j) (fun t => (y.pos t).le) y.nonneg half ru hcap prev
    intro v vp vm
    have c := cx v vp vm
    rw [show y.s+(i-y.s)=i by omega] at c
    by_cases small : j < i
    · simpa only [ite_eq_left small,ite_eq_left small.le,fee,add_assoc] using c
    · rw [ite_eq_right small,add_zero] at c
      split_ifs <;> linarith only [c,y.fee_nonneg]
  · intro i lo hi
    have old := st.raw i lo (by omega)
    by_cases active : j ≤ i
    · simp only [cut,ite_eq_left active,Real.log_mul rp.ne' (y.pos i).ne',fee]
      linarith only [old, logPayment T.floor_pos y.activePrice half ru]
    · simpa [cut,active] using old

end
end LogisticRenewal.PilotLedger

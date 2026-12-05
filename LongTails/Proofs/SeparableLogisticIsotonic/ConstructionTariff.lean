import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticIsotonic.TerminalReconstruction
import LongTails.Proofs.SeparableLogisticIsotonic.TerminalDose
import LongTails.Proofs.SeparableLogisticIsotonic.PoolExtraction

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma perPrice {Q f u α:ℝ} (qp:0<Q) (_fp:0≤f) (up:0≤u) (ap:0<α)
    (gate:u≤1 ∨ α^2*Q*(1+u)≤524288) (cov:f^2*Q≤262144*(1+u)):
    Q*f*(1+u)≤2^40*(Real.sqrt Q+1/(α^3*Q)):=by
  let v:=1+u
  have vp:0<v:=by dsimp [v];linarith only [up]
  have pos:0<α^3*Q:=mul_pos (pow_pos ap _) qp
  have small:0<1/(α^3*Q):=one_div_pos.mpr pos
  have root:=Real.sqrt_pos.mpr qp
  have rs:=Real.sq_sqrt qp.le
  have sq:(Q*f*v)^2≤262144*Q*v^3:=by
    nlinarith only [mul_le_mul_of_nonneg_left cov (mul_nonneg qp.le (sq_nonneg v))]
  rcases gate with low|huge
  · have cube:v^3≤2^3:=pow_le_pow_left₀ vp.le (by dsimp [v];linarith only [low]) 3
    have cheap:Q*f*v≤2048*Real.sqrt Q:=by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [sq,mul_le_mul_of_nonneg_left cube qp.le,rs,qp]
    linarith only [cheap,root,small]
  · have cub:=pow_le_pow_left₀ (mul_nonneg (mul_nonneg (sq_nonneg α) qp.le) vp.le) huge 3
    have price:(α^3*Q)*(Q*f*v)≤2^38:=by
      apply le_of_sq_le_sq _ (by positivity)
      change (α^2*Q*v)^3≤524288^3 at cub
      nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg (α^3*Q)),cub]
    have inv:1/(α^3*Q)*(α^3*Q)=1:=one_div_mul_cancel pos.ne'
    apply le_of_mul_le_mul_right (a:=α^3*Q) _ pos
    nlinarith only [price,inv,mul_pos root pos]

lemma window {Q q α f u:ℝ} (qp:0<q) (order:q≤Q) (fp:0≤f) (up:0≤u)
    (ap:0<α) (gate:u≤1 ∨ α^2*Q*(1+u)≤524288)
    (cov:f^2*Q≤262144*(1+u)) (rent:Q≤16*(1+u)*(Q-q)):
    Q*f≤2^44*(2*(Real.sqrt Q-Real.sqrt q)+(1/(α^3*q)-1/(α^3*Q))):=by
  have Qp:=qp.trans_le order
  have dx:0≤Q-q:=sub_nonneg.mpr order
  have aq:=pow_pos ap 3
  have small:=perPrice Qp fp up ap gate cov
  have root:=Real.sqrt_nonneg Q
  have subroot:=Real.sqrt_nonneg q
  have rs:=Real.sq_sqrt Qp.le
  have r0:=Real.sq_sqrt qp.le
  have rm:=Real.sqrt_le_sqrt order
  have chord:(Q-q)*Real.sqrt Q≤2*Q*(Real.sqrt Q-Real.sqrt q):=by
    nlinarith only [congrArg (fun z:ℝ=>z*Real.sqrt Q) rs,
      congrArg (fun z:ℝ=>z*Real.sqrt q) rs,
      congrArg (fun z:ℝ=>z*Real.sqrt Q) r0,mul_nonneg root (sq_nonneg (Real.sqrt Q-Real.sqrt q))]
  have reciproc:(Q-q)*(1/(α^3*Q))≤Q*(1/(α^3*q)-1/(α^3*Q)):=by
    field_simp [aq.ne',Qp.ne',qp.ne'];nlinarith only [sq_nonneg (Q-q)]
  apply le_of_mul_le_mul_right (a:=Q) _ Qp
  nlinarith only [mul_le_mul_of_nonneg_right rent (mul_nonneg Qp.le fp),
    mul_le_mul_of_nonneg_right small dx,chord,reciproc]

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.PilotLedger
open Motif PilotFrontier MixedPilot
noncomputable section

def tariff (A : ℝ) (ap : 0 < A) : Tariff where
  floor := A^9
  topFee := 2^44*A^6
  potential q := 2^47*(2*Real.sqrt q - 1/((1/A^5)^3*q))
  monotone := by
    intro a b lo inc
    have pos : 0<a := (pow_pos ap _).trans_le lo
    have scale : 0 < (1/A^5)^3 := by positivity
    have inv := one_div_le_one_div_of_le (mul_pos scale pos) (mul_le_mul_of_nonneg_left inc scale.le)
    nlinarith only [inv,Real.sqrt_le_sqrt inc]
  floor_pos := pow_pos ap _
  fee_nonneg := by positivity

lemma sqrtPrice {A q : ℝ} (a1 : 1 ≤ A) (qq : 0 ≤ q) (cap : q ≤ A^11) :
    Real.sqrt q ≤ A^6 := by
  apply le_of_sq_le_sq _ (pow_nonneg (zero_le_one.trans a1) _)
  rw [Real.sq_sqrt qq,←pow_mul]
  exact cap.trans (pow_le_pow_right₀ a1 (by decide))

lemma invPrice {A q : ℝ} (ap : 0 < A) (low : A^9 ≤ q) : 1/((1/A^5)^3*q) ≤ A^6 := by
  have pos := (pow_pos ap 9).trans_le low
  have scale : 0 < (1/A^5)^3 := by positivity
  rw [div_le_iff₀ (mul_pos scale pos)]
  have h := mul_le_mul_of_nonneg_left low (mul_nonneg (pow_nonneg ap.le 6) scale.le)
  have id : A^6*(1/A^5)^3*A^9=1 := by field_simp [ap.ne']
  linarith only [h,id]

lemma affordable {A Q : ℝ} (big : 2^30 ≤ A) (cover : A^9 ≤ Q) (top : Q ≤ A^11) :
    let ap : 0 < A := by linarith only [big]
    (tariff A ap).allowance Q ≤ 2^50*A^6 ∧
      2*(tariff A ap).allowance Q ≤ A^9 := by
  intro ap
  have qpos := (pow_pos ap _).trans_le cover
  have a1 : 1 ≤ A := by linarith only [big]
  have fixed : 0 ≤ 1/((1/A^5)^3*Q) := by positivity
  have sub := invPrice ap (le_refl (A^9))
  have root := sqrtPrice a1 qpos.le top
  change 2^47*(2*Real.sqrt Q-1/((1/A^5)^3*Q)) -
    2^47*(2*Real.sqrt (A^9)-1/((1/A^5)^3*A^9))+2^44*A^6 ≤ _ ∧ _
  have strong : (2:ℝ)^51 ≤ A^3 := by
    have h := pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)^30) big 3
    norm_num at h ⊢;linarith only [h]
  have upper := mul_le_mul_of_nonneg_right strong (pow_nonneg ap.le 6)
  dsimp only [Tariff.allowance,tariff]
  constructor <;> nlinarith only [sub,root,fixed,Real.sqrt_nonneg (A^9),upper,pow_nonneg ap.le 6]

lemma State.rawBound {D root reserve A Q : ℝ} (ap : 0 < A) {p e : ℕ → ℝ} {s stop i : ℕ}
    (st : State D (tariff A ap) root reserve p e s stop Q) (pp : 0 < p i)
    (lo : s ≤ i) (hi : i < stop) (cover : A^9 ≤ root)
    (fit : 2*(tariff A ap).allowance root ≤ A^9) : 1/2 ≤ p i := by
  have debt := (st.credit i lo hi).bound cover
  have raw := st.raw i lo hi
  change 0 ≤ A^9*Real.log (p i)+_ at raw
  have log := Real.log_le_sub_one_of_pos pp
  have pos := pow_pos ap 9
  by_contra! small
  nlinarith only [raw,debt,fit,mul_le_mul_of_nonneg_left log pos.le,mul_lt_mul_of_pos_left small pos]

def live {p e : ℕ → ℝ} {s m : ℕ} {A D Q f : ℝ} (big : 2^30 ≤ A)
    (pp : ∀i, 0 < p i) (ep : ∀i, 0 ≤ e i) (e4 : ∀i, (p i)^2 ≤ 4*e i)
    (sp : 0 < roll p s m) (low : A^9 ≤ Q) (high : Q ≤ A^11) (tar : D=4096*A^6)
    (gate : p (s+m)/roll p s m ≤ 1 ∨ (1/A^5)^2*Q*(1+p (s+m)/roll p s m) ≤ 524288)
    (shape : Q*roll e s m ≤ (roll p s m)^2*(1+p (s+m)/roll p s m))
    (f0 : 0 ≤ f) (cov : f^2*Q ≤ 262144*(1+p (s+m)/roll p s m)) :
    Exposure D (tariff A (by linarith only [big])) := by
  have ap : 0 < A := by linarith only [big]
  have a1 : 1 ≤ A := by linarith only [big]
  have q1 := (one_le_pow₀ (n:=9) a1).trans low
  have qp : 0<Q := zero_lt_one.trans_le q1
  let u := p (s+m)/roll p s m
  have up : 0 ≤ u := (div_pos (pp _) sp).le
  have alpha : 0 < 1/A^5 := by positivity
  have pr := perPrice qp f0 up alpha gate cov
  refine ⟨p,e,s,m,Q,u,1/A^5,524288,8*f*Q,pp,ep,e4,q1,up,alpha,?_,?_,?_,shape,
    by positivity,low,?_,?_⟩
  · rw [tar,mul_pow,←pow_mul]
    have inc := pow_le_pow_right₀ a1 (by decide : 11≤6*2)
    nlinarith only [high,inc,pow_nonneg ap.le (6*2)]
  · rw [tar]
    have id : (4096*A^6)^2*(1/A^5)^2=4096^2*A^2 := by field_simp [ap.ne']
    rw [id]; nlinarith only [pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)^30) big 2]
  · exact gate.imp (fun h => by linarith only [h]) id
  · change 8*f*Q ≤ 2^44*A^6
    nlinarith only [pr,mul_nonneg (mul_nonneg qp.le f0) up,sqrtPrice a1 qp.le high,invPrice ap low]
  · intro q qlow qhi take
    have w := window ((pow_pos ap 9).trans_le qlow) qhi f0 up alpha gate cov take
    dsimp only [tariff]
    linarith only [w]

end
end LogisticRenewal.PilotLedger

namespace LogisticRenewal.MixedPilot
open LogisticRenewal.Motif
noncomputable section

lemma atoms {S a H Q b α D E:ℝ} (sp:0<S) (ap:0<a) (bp:0<b) (an:0<α)
    (bd:D≤Q) (big:2^40≤D) (head:2^30≤α*D) (mixed:α*a<2*b)
    (bad:Q*H≤S+a) (work:E≤H*S) (X:Dose S a H Q b)
    {p:ℝ} (size:p^2≤2*E):8*p≤S:=by
  have g:=(cropGuard sp ap bp an bd big head mixed X).2.1
  have qp:0<Q:=by linarith only [bd,big]
  have id:(1+a/S)*S=S+a:=by rw [add_mul,one_mul,div_mul_cancel₀ _ sp.ne']
  have gs:=mul_le_mul_of_nonneg_right g sp.le
  have ch:128*(S+a)≤Q*S:=by
    nlinarith only [gs,id,mul_pos sp ap,sp,ap]
  apply le_of_sq_le_sq _ sp.le
  apply le_of_mul_le_mul_left (a:=Q) _ qp
  nlinarith only [mul_le_mul_of_nonneg_right bad sp.le,mul_le_mul_of_nonneg_left size qp.le,
    mul_le_mul_of_nonneg_right ch sp.le,mul_le_mul_of_nonneg_left work qp.le]

lemma cutDonor (p:ℕ→ℝ) (s n:ℕ) {S:ℝ} (sp:0<S) (mass:roll p s n=S)
    (atom:∀i<n,8*p (s+i)≤S):
    ∃ l≤n, S/2≤roll p (s+l) (n-l) ∧ roll p (s+l) (n-l)≤5*S/8:=by
  classical
  have ex:∃ l:ℕ, l≤n ∧ 3*S/8≤roll p s l:=⟨n,le_rfl,by rw [mass];linarith only [sp]⟩
  let j:=Nat.find ex
  have sat:j≤n ∧ 3*S/8≤roll p s j:=Nat.find_spec ex
  have jp:0<j:=by
    by_contra! no
    have eq:j=0:=by omega
    have h:=sat.2;rw [eq] at h;simp only [roll,Finset.range_zero,Finset.sum_empty] at h
    linarith only [h,sp]
  have past:roll p s (j-1)<3*S/8:=by
    by_contra! no
    have minimal:=Nat.find_min' ex (m:=j-1) ⟨by omega,no⟩
    change j≤j-1 at minimal;omega
  have inc:j-1+1=j:=by omega
  have add:roll p s j=roll p s (j-1)+p (s+(j-1)):=inc ▸ Finset.sum_range_succ _ _
  have low:=atom (j-1) (by omega)
  have tally:roll p s j+roll p (s+j) (n-j)=S:=by rw [←roll_add, Nat.add_sub_of_le sat.1,mass]
  exact ⟨j,sat.1,by linarith only [past,add,low,tally],by linarith only [sat.2,tally]⟩

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.PilotLedger
open Motif MixedPilot PilotFrontier
noncomputable section

lemma selectCut (p e : ℕ → ℝ) (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 ≤ e i)
    (radii : ∀ i, (p i)^2 ≤ 2*e i) {s m : ℕ} {Q D H α h b V : ℝ} (mp : 0 < m)
    (hp : 0 < H) (bd : D ≤ Q) (big : 2^40 ≤ D) (an : 0 < α) (head : 2^30 ≤ α*D)
    (hlo : 1/2 ≤ h) (hhi : α+h ≤ 1) (old : roll p s m ≤ Q*H)
    (strong : D*H ≤ p (s+m)) (bad : Q*H ≤ roll p s m+p (s+m))
    (src : (roll p s m)^2 ≤ Q*roll e s m) (peak : roll e s m ≤ H*roll p s m)
    (flo : b^2 ≤ 16*V) (hi : V ≤ b^2) (X : Dose (roll p s m) (p (s+m)) H Q b) :
    ∃ k ≤ m, ∃ Y : Repaired (roll p (s+k) (m-k)) (roll e (s+k) (m-k)) (p (s+m)) h b V,
      (Y.factor=1 ∨ (3*roll p s m ≤ 8*roll p s k ∧
        (p (s+m)/roll p s m ≤ 1 ∨ α^2*Q*(1+p (s+m)/roll p s m) ≤ 524288))) ∧
      31/32 ≤ Y.factor ∧ (1-Y.factor)^2*Q ≤ 262144*(1+p (s+m)/roll p s m) ∧
      let Δ := Y.factor^2*roll e (s+k) (m-k)+V-roll e (s+k) (m-k)
      (roll p s m+Y.cut)*(roll p s m+p (s+m)) ≤ Q*(roll e s m+Δ) ∧
      H*(roll p s m+Y.cut) ≤ roll e s m+Δ ∧
      roll e s m+Δ ≤ (roll p s m+Y.cut)*(p (s+m)/4) := by
  have sp := roll_pos p pp s mp
  have zero : 0 ≤ roll e s m := Finset.sum_nonneg (fun _ _ => ep _)
  have bp : 0 < b := by linarith only [X.base,hp]
  obtain ⟨k,km,size,cond⟩ : ∃ k≤m, roll p s m ≤ 2*roll p (s+k) (m-k) ∧
      (2*b ≤ α*p (s+m) ∨ 3*roll p s m ≤ 8*roll p s k) := by
    by_cases direct : 2*b ≤ α*p (s+m)
    · exact ⟨0,Nat.zero_le _,by simp; linarith only [sp],Or.inl direct⟩
    have small i (im : i < m) : 8*p (s+i) ≤ roll p s m := by
      have ei : e (s+i) ≤ roll e s m := Finset.single_le_sum (f:=fun j => e (s+j))
        (fun _ _ => ep _) (Finset.mem_range.mpr im)
      exact atoms sp (pp _) bp an bd big head (lt_of_not_ge direct) bad peak X
        ((radii _).trans (by linarith only [ei]))
    obtain ⟨k,km,lo,top⟩ := cutDonor p s m sp rfl small
    have eq := roll_add p s k (m-k)
    rw [Nat.add_sub_of_le km] at eq
    exact ⟨k,km,by linarith only [lo],Or.inr (by linarith only [top,eq])⟩
  have en : 0 ≤ roll e (s+k) (m-k) := Finset.sum_nonneg fun _ _ => ep _
  have eq := roll_add e s k (m-k)
  rw [Nat.add_sub_of_le km] at eq
  have before : 0 ≤ roll e s k := Finset.sum_nonneg fun _ _ => ep _
  obtain ⟨Y,pure,gate,flo',bill,_,_,gain,cap,height⟩ := selected sp (pp _) hp bd big an head hlo hhi old
    strong bad src peak size en (by linarith only [eq,before]) flo hi X
  refine ⟨k,km,Y,?_,flo',bill,gain,cap,height⟩
  rcases cond with pure' | observed
  · exact Or.inl (pure pure')
  · exact gate.imp_right (fun h => ⟨observed,h.1⟩)

end
end LogisticRenewal.PilotLedger

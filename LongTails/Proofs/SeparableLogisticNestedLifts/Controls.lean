import LongTails.Proofs.SeparableLogisticNestedLifts.Nominal

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair Envelope
noncomputable section

lemma high_decay {ρ:ℝ} (rp:0≤ρ) (ru:ρ≤1/1024) {N:ℕ} (big:1000≤N) : 128*ρ^N*(N:ℝ)^60≤1 := by
  have compare (m:ℕ) (large:1000≤m):128*(m:ℝ)^60≤(1024:ℝ)^m:=by
    induction m,large using Nat.le_induction with
    | base=>exact le_trans (by norm_num : 128*((1000:ℕ):ℝ)^60≤(1024:ℝ)^64) (pow_le_pow_right₀ (by norm_num) (by decide : 64≤1000))
    | succ m hm ih=>
      have nr:(1000:ℝ)≤m:=by exact_mod_cast hm
      have m':0≤(m:ℝ):=Nat.cast_nonneg _
      have step:((m:ℝ)+1)^60≤((11/10)*(m:ℝ))^60:=pow_le_pow_left₀ (by positivity) (by linarith only [nr]) 60
      have exp:((11/10):ℝ)^60≤1024:=by norm_num
      rw [mul_pow] at step
      rw [Nat.cast_succ,pow_succ (1024:ℝ) m]
      nlinarith only [step,mul_le_mul_of_nonneg_right exp (pow_nonneg m' 60),
        mul_le_mul_of_nonneg_right ih (show (0:ℝ)≤1024 by norm_num)]
  have base:=compare N big
  have upper:=pow_le_pow_left₀ rp ru N
  rw [div_pow,one_pow] at upper
  have denom:0<(1024:ℝ)^N:=by positivity
  have scaled:= (le_div_iff₀ denom).mp upper
  nlinarith only [mul_le_mul_of_nonneg_left base (pow_nonneg rp N),scaled]

lemma window_scales {N:ℕ} {P ρ:ℝ} (big:1000≤N) (rp:0≤ρ) (ru:ρ≤1/1024) (rl:1/2048≤ρ)
    (pp:0<P) (size:P≤(N:ℝ)^6) :
    let α:=1/(10^6*(N:ℝ))
    0<α ∧ α≤1/65536 ∧ 2*α*((N:ℝ)+1)≤ρ ∧ 4*ρ^N*32≤1/P^10 := by
  intro α
  have nr:(1000:ℝ)≤N:=by exact_mod_cast big
  have den:0<(10:ℝ)^6*N:=by positivity [show 0<(N:ℝ) by linarith]
  have eq:(10:ℝ)^6*(N:ℝ)*α=1:=by dsimp only [α];field_simp
  have ap:0<α:=one_div_pos.mpr den
  have a1:α*(N:ℝ)=1/10^6:=by linarith only [eq]
  have a2:=mul_le_mul_of_nonneg_left nr ap.le
  have scale:2*α*((N:ℝ)+1)≤ρ:=by nlinarith only [a1,a2,rl]
  refine ⟨ap,by linarith only [a1,a2],scale,?_⟩
  apply (le_div_iff₀ (pow_pos pp 10)).mpr
  have price:=pow_le_pow_left₀ pp.le size 10
  rw [←pow_mul] at price
  change P^10≤(N:ℝ)^60 at price
  have checked:=high_decay rp ru big
  nlinarith only [checked,mul_le_mul_of_nonneg_left price (pow_nonneg rp N)]

lemma short_history {D:Schedule} {C:ℕ} {α:ℝ} (A:Variable D α C) (cap:∀h<C,D.weight h≤32)
    (h:ℕ) (hc:h≤C) : history (carry D) D.weight h≤4 := by
  induction h with
  | zero=>change (0:ℝ)≤4;norm_num
  | succ h ih=>
    change carry D*(history (carry D) D.weight h+D.weight h)≤4
    have t:=mul_le_mul_of_nonneg_left (add_le_add (ih (by omega)) (cap h (by omega))) (pow_nonneg (sq_nonneg D.rate) D.length)
    change carry D*(history (carry D) D.weight h+D.weight h)≤carry D*(4+32) at t
    nlinarith only [t,A.depth.2]

lemma landing_box {D:Schedule} {α:ℝ} {C:ℕ} (A:Variable D α C) (lp:0<D.length)
    (cap:∀h<C,D.weight h≤32) (upper:∀h<C,Y D.rate (D.endOfSweep h)≤2*(gain D*profile D h))
    (small:gain D≤4*D.plus ∧ gain D≤4*D.minus) :
    (D.stop C).p∈Set.Icc 0 D.plus ∧ (D.stop C).m∈Set.Icc 0 D.minus := by
  cases C with
  | zero=>exact ⟨⟨le_rfl,A.pn⟩,le_rfl,A.mn⟩
  | succ h=>
    have hc:h<h+1:=Nat.lt_succ_self _
    let s:=D.endOfSweep h
    let b:=gain D*profile D h
    let T:=width D α h
    have bp:0≤b:=mul_nonneg A.gn (A.pf h hc)
    have Tp:0≤T:=mul_nonneg A.tiny.1 bp
    have pay:profile D h≤36:=by
      change history (carry D) D.weight h+D.weight h≤36
      linarith only [short_history A cap h hc.le,cap h hc]
    have last:0≤(D.stop (h+1)).p ∧ 0≤(D.stop (h+1)).m:=by
      obtain ⟨j,eq⟩:=Nat.exists_eq_succ_of_ne_zero lp.ne'
      have dose:=(div_nonneg bp (by norm_num)).trans (A.receipt hc (show j<D.length by omega) false)
      change 0≤(D.stage h D.length).p ∧ 0≤(D.stage h D.length).m
      rw [eq]
      exact ⟨add_nonneg (A.left h hc j).1 (mul_nonneg A.qn dose),(A.right h hc j).1⟩
    have Z:= (range A.qn A.qu Tp s (D.left h) (D.right h)
      (fun j=>⟨(A.left h hc j).1,(A.right h hc j).1⟩)
      (fun j=>⟨(A.left h hc j).2,(A.right h hc j).2⟩) D.length).2
    change Y D.rate (D.stop (h+1))≤carry D*Y D.rate s+2*T*(1-carry D) at Z
    have R:=mul_le_mul_of_nonneg_left (upper h hc) (pow_nonneg (sq_nonneg D.rate) D.length)
    change carry D*Y D.rate s≤carry D*(2*b) at R
    have decay:=mul_le_mul_of_nonneg_right A.depth.2 bp
    have t:=mul_le_mul_of_nonneg_right A.tiny.2 bp
    change T≤_ at t
    have σ:=mul_le_mul_of_nonneg_left pay A.gn
    change b≤_ at σ
    have cross:0≤T*carry D:=mul_nonneg Tp (pow_nonneg (sq_nonneg D.rate) D.length)
    have eq:Y D.rate (D.stop (h+1))≤gain D/8:=by
      nlinarith only [Z,R,decay,t,σ,A.gn,cross]
    change (D.stop (h+1)).m+D.rate*(D.stop (h+1)).p≤_ at eq
    refine ⟨⟨last.1,?_⟩,last.2,?_⟩ <;> linarith only [eq,last.2,
      mul_le_mul_of_nonneg_right A.qlo last.1,mul_nonneg A.qn last.1,small.1,small.2,A.mn]

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting Envelope
noncomputable section

def weighted (w:ℕ→ℝ) (u:Tilt) (k α:ℝ) (J:ℕ) (v:ℕ→ℕ→Bool→ℝ) : Schedule :=
  let ρ:=((1-2*k)^2)^J
  let σ:=(1-2*k)*(k*u.plus)+k*u.minus
  let W:=fun h=>α*(σ*(Envelope.history ρ w h+w h))
  ⟨1-2*k,k*u.plus,k*u.minus,J,w,fun h i=>W h*v h i true,fun h i=>W h*v h i false⟩

lemma weighted_variable {w:ℕ→ℝ} {u:Tilt} {k α:ℝ} {J C:ℕ} {v:ℕ→ℕ→Bool→ℝ}
    (kp:0≤k) (ku:k≤1/4) (up:0≤u.plus) (um:0≤u.minus) (balance:u.minus≤2*u.plus)
    (tiny:0≤α ∧ α≤1/65536) (depth:1/2048≤((1-2*k)^2)^J ∧ ((1-2*k)^2)^J≤1/1024)
    (positive:∀h<C,0≤w h) (unit:∀h<C,∀j b,v h j b∈Set.Icc 0 1) :
    Variable (weighted w u k α J v) α C := by
  let D:=weighted w u k α J v
  have q:0≤1-2*k:=by linarith only [ku]
  have gain':0≤gain D:=add_nonneg (mul_nonneg q (mul_nonneg kp up)) (mul_nonneg kp um)
  have hist (h:ℕ) (hc:h≤C):0≤Envelope.history (carry D) w h:=by
    induction h with
    | zero=>exact le_rfl
    | succ h ih=>exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (add_nonneg (ih (by omega)) (positive _ (by omega)))
  have targets (h:ℕ) (hc:h<C) (j:ℕ) (b:Bool):width D α h*v h j b∈Set.Icc 0 (width D α h):=by
    have wn:0≤width D α h:=mul_nonneg tiny.1 (mul_nonneg gain' (add_nonneg (hist h hc.le) (positive h hc)))
    have w':=unit h hc j b
    exact ⟨mul_nonneg wn w'.1,mul_le_of_le_one_right wn w'.2⟩
  exact ⟨by change 1/2≤1-2*k;linarith only [ku],by change 1-2*k≤1;linarith only [kp],
    mul_nonneg kp up,mul_nonneg kp um,by change k*u.minus≤2*(k*u.plus);nlinarith only [mul_le_mul_of_nonneg_left balance kp],
    tiny,depth,positive,fun h hc j=>targets h hc j true,fun h hc j=>targets h hc j false⟩

def coords {C J:ℕ} (x:Fin C×Fin J×Bool→ℝ) (h i:ℕ) (b:Bool):=
  if fit:h<C ∧ i<J then x (⟨h,fit.1⟩,⟨i,fit.2⟩,b) else 0

lemma coord_box {C J:ℕ} {x:Fin C×Fin J×Bool→ℝ} (box:∀k,x k∈Set.Icc 0 1) (h i:ℕ) (b:Bool) :
    coords x h i b∈Set.Icc (0:ℝ) 1 := by
  unfold coords
  split
  · apply box
  · norm_num

structure ContinuousSchedule {X:Type*} [TopologicalSpace X] (D:X→Schedule) (J:ℕ) : Prop where
  length : ∀x,(D x).length=J
  rate : Continuous (fun x=>(D x).rate)
  plus : Continuous (fun x=>(D x).plus)
  minus : Continuous (fun x=>(D x).minus)
  weight : ∀h,Continuous (fun x=>(D x).weight h)
  left : ∀h j,Continuous (fun x=>(D x).left h j)
  right : ∀h j,Continuous (fun x=>(D x).right h j)

variable {X:Type*} [TopologicalSpace X]

lemma history_cont {q:X→ℝ} {w:X→ℕ→ℝ} (qr:Continuous q) (wc:∀h,Continuous (fun x=>w x h)) (h:ℕ) :
    Continuous (fun x=>Envelope.history (q x) (w x) h) := by
  induction h with
  | zero=>exact continuous_const
  | succ h ih=>exact qr.mul (ih.add (wc h))

lemma weighted_cont {w:X→ℕ→ℝ} {u:X→Tilt} {k:X→ℝ} (α:ℝ) (J:ℕ) {v:X→ℕ→ℕ→Bool→ℝ}
    (wc:∀h,Continuous (fun x=>w x h)) (up:Continuous (fun x=>(u x).plus)) (um:Continuous (fun x=>(u x).minus))
    (kc:Continuous k) (vc:∀h i b,Continuous (fun x=>v x h i b)) :
    ContinuousSchedule (fun x=>weighted (w x) (u x) (k x) α J (v x)) J := by
  have q:Continuous (fun x=>1-2*k x):=continuous_const.sub (continuous_const.mul kc)
  have ρ:Continuous (fun x=>((1-2*k x)^2)^J):=(q.pow 2).pow J
  have sg:Continuous (fun x=>(1-2*k x)*(k x*(u x).plus)+k x*(u x).minus):=
    (q.mul (kc.mul up)).add (kc.mul um)
  exact ⟨fun _=>rfl,q,kc.mul up,kc.mul um,wc,fun h j=>((continuous_const.mul (sg.mul ((history_cont ρ wc h).add (wc h)))).mul (vc h j true)),
    fun h j=>((continuous_const.mul (sg.mul ((history_cont ρ wc h).add (wc h)))).mul (vc h j false))⟩

variable {D:X→Schedule} {J:ℕ} (A:ContinuousSchedule D J)
include A
lemma ContinuousSchedule.stop (h:ℕ) : ContinuousScores (fun x=>(D x).stop h) := by
  induction h with
  | zero=>exact ⟨continuous_const,continuous_const⟩
  | succ h ih=>
    have next (x:X):(D x).stop (h+1)=walk (D x).rate ((D x).endOfSweep h) ((D x).left h) ((D x).right h) J:=by
      rw [←A.length x];rfl
    simp only [next]
    exact walk_cont A.rate ⟨ih.1.add (A.plus.mul (A.weight h)),ih.2.add (A.minus.mul (A.weight h))⟩
      (A.left h) (A.right h) J

lemma ContinuousSchedule.amount (h j:ℕ) (b:Bool):Continuous (fun x=>(D x).amount h j b) := by
  have s:=A.stop h
  have en:ContinuousScores (fun x=>(D x).endOfSweep h):=⟨s.1.add (A.plus.mul (A.weight h)),s.2.add (A.minus.mul (A.weight h))⟩
  have z:=walk_cont A.rate en (A.left h) (A.right h) j
  have fst:=z.1.sub (A.left h j)
  cases b
  · exact (z.2.add (A.rate.mul fst)).sub (A.right h j)
  · exact fst

lemma ContinuousSchedule.fine (h i:ℕ) : Continuous (fun x=>fineMass (D x) h i) := by
  have part:=A.amount h (i/2) (decide (i%2=0))
  by_cases z:i=0
  · exact part.add (by simpa only [ite_eq_left z] using A.weight h)
  · exact part.add (by simp only [ite_eq_right z]; exact continuous_const)

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock

namespace LongTails.Proofs.SeparableLogisticPairExtension.StackClock
open SeparableLogisticNestedPair Envelope
open SeparableLogisticBoxInverse (odds)
noncomputable section

lemma normalized_inverse {w B H θ V tilt error:ℝ} (hot:ThermalResolution.heat H≤B) (hp:4≤H)
    (dose:1/H≤w ∧ w≤1/4) (ghost:|error|≤1/(10*B)) (floor:4/H≤θ)
    (room:3/4≤V) (shift:2*|tilt|≤θ) (cool:tilt≤0) :
    let t:=(odds w/B-error-tilt)/(V*θ)
    t∈Set.Icc 0 1 ∧ V*(θ*t)+tilt+error=odds w/B := by
  intro t
  have tw:=ThermalResolution.inverse hp hot dose.1 (dose.2.trans (by norm_num)) ghost
  have small:odds w/B-error≤1/H:=(abs_le.mp tw.1).2
  have low:=tw.2 dose.2
  have vp:0<V:=by linarith only [room]
  have Hpos:0<H:=by linarith only [hp]
  have positive:0<θ:=(div_pos (by norm_num) Hpos).trans_le floor
  have den:0<V*θ:=mul_pos vp positive
  have scale:1/H≤θ/4:=by linarith only [floor,show 4/H=4*(1/H) by ring]
  have prod:=mul_le_mul_of_nonneg_right room positive.le
  rw [abs_of_nonpos cool] at shift
  have bound:odds w/B-error-tilt≤V*θ:=by linarith only [small,shift,scale,prod]
  refine ⟨⟨div_nonneg (by linarith only [low,cool]) den.le,(div_le_one den).mpr bound⟩,?_⟩
  have mul: t*(V*θ)=odds w/B-error-tilt:=div_mul_cancel₀ _ den.ne'
  linarith only [mul,show t*(V*θ)=V*(θ*t) by ring]

end
end LongTails.Proofs.SeparableLogisticPairExtension.StackClock

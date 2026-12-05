import LongTails.Proofs.SeparableLogisticIsotonic.ConstructionTariff

namespace LogisticRenewal.PilotLedger
open PilotFrontier

lemma fundedLarger {L : List Block} {Q U : ℝ} (f : funded L Q) (h : Q ≤ U) : funded L U := by
  induction L with
  | nil => trivial
  | cons B L ih => exact ⟨ih f.1,f.2.trans h⟩

end LogisticRenewal.PilotLedger

namespace LogisticRenewal.PilotStage
open Motif PilotLedger PilotFrontier MixedPilot
noncomputable section

def pricing (α F B:ℝ) (ap:0<α) (fp:0<F) (bn:0≤B) : Tariff where
  floor:=F
  topFee:=B
  potential q:=2^47*(2*Real.sqrt q - 1/(α^3*q))
  monotone:=by
    intro a b lo inc
    have pos:=fp.trans_le lo
    have scale:=pow_pos ap 3
    have inv:=one_div_le_one_div_of_le (mul_pos scale pos) (mul_le_mul_of_nonneg_left inc scale.le)
    nlinarith only [inv,Real.sqrt_le_sqrt inc]
  floor_pos:=fp
  fee_nonneg:=bn

structure Settings where
  root : ℝ
  D : ℝ
  reserve : ℝ
  α : ℝ
  cutoff : ℝ
  pending : ℝ
  U : ℝ
  R : ℝ
  J : ℕ
  sizes : Sizes
  alpha_pos : 0 < α
  positive : 0 < cutoff
  permit : 0 ≤ pending
  floor : cutoff ≤ root
  cheapBase : D ≤ cutoff
  tariffLarge : 2^40 ≤ D
  headroom : 2^30 ≤ α*D
  wide : 512*root ≤ D^2
  slope : 256*(524288:ℝ) ≤ D^2*α^2
  contact : 2^43*(Real.sqrt root+1/(α^3*cutoff)) ≤ pending
  budget : (pricing α cutoff pending alpha_pos positive permit).allowance root + D ≤ reserve
  small : 2*(pricing α cutoff pending alpha_pos positive permit).allowance root ≤ cutoff
  range : U ≤ ((2:ℝ)^(J+1)-1)/4
  rails : 2 ≤ sizes.ratio ∧ 2 ≤ sizes.jump ∧ root ≤ sizes.jump ∧
    2*sizes.ratio ≤ sizes.jump ∧ R*sizes.ratio ≤ sizes.jump
  base : 0 ≤ sizes.base ∧ sizes.base ≤ 1/80
  steps : J+2 ≤ sizes.steps

namespace Settings
abbrev T (c : Settings) := pricing c.α c.cutoff c.pending c.alpha_pos c.positive c.permit
lemma diameter (c : Settings) {Q:ℝ} (top:Q≤c.root) : 16*Q≤c.D^2 :=by
  linarith only [top,c.wide,c.positive,c.floor]

def live (c : Settings) {p e : ℕ → ℝ} {s m : ℕ} {Q f : ℝ}
    (pp : ∀i, 0 < p i) (ep : ∀i, 0 ≤ e i) (e4 : ∀i, (p i)^2 ≤ 4*e i)
    (sp : 0 < roll p s m) (low : c.cutoff ≤ Q) (high : Q ≤ c.root)
    (gate : p (s+m)/roll p s m ≤ 1 ∨ c.α^2*Q*(1+p (s+m)/roll p s m) ≤ 524288)
    (shape : Q*roll e s m ≤ (roll p s m)^2*(1+p (s+m)/roll p s m))
    (f0 : 0 ≤ f) (cov : f^2*Q ≤ 262144*(1+p (s+m)/roll p s m)) : Exposure c.D c.T := by
  let u := p (s+m)/roll p s m
  have up : 0≤u := (div_pos (pp _) sp).le
  have qp := c.positive.trans_le low
  have q1:1≤Q:=by linarith only [c.tariffLarge,c.cheapBase,low]
  have pr:=perPrice qp f0 up c.alpha_pos gate cov
  refine ⟨p,e,s,m,Q,u,c.α,524288,8*f*Q,pp,ep,e4,q1,up,c.alpha_pos,by linarith only [c.wide,high],
    c.slope,gate.imp (fun h=>by linarith only [h]) id,shape,by positivity,low,?_,?_⟩
  · have inv:=one_div_le_one_div_of_le (mul_pos (pow_pos c.alpha_pos 3) c.positive)
      (mul_le_mul_of_nonneg_left low (pow_nonneg c.alpha_pos.le 3))
    change 8*f*Q ≤ c.pending
    nlinarith only [pr,Real.sqrt_le_sqrt high,inv,c.contact,mul_nonneg (mul_nonneg qp.le f0) up]
  · intro q qlow qhi paid
    have diff:=window (c.positive.trans_le qlow) qhi f0 up c.alpha_pos gate cov paid
    change 8*f*Q ≤ 2^47*(2*Real.sqrt Q-1/(c.α^3*Q))-2^47*(2*Real.sqrt q-1/(c.α^3*q))
    linarith only [diff]

end Settings

def stateAt (c : Settings) {Q:ℝ} (under:Q≤c.root) {p e:ℕ→ℝ} {s n:ℕ}
    (raw:∀i<n,1≤p (s+i)) (src:tests p e s n (Q-c.reserve)) :
    State c.D c.T c.root c.reserve p e s (s+n) Q where
  under:=under
  spent _:=0
  credit _ _ _:=.fresh le_rfl
  bill i lo hi:=by simpa [Bill] using src (i-s) (by omega)
  raw i lo hi:=by
    have bound:=raw (i-s) (by omega)
    rw [Nat.add_sub_of_le lo] at bound
    exact add_nonneg (mul_nonneg c.positive.le (Real.log_nonneg bound)) le_rfl

structure Input (c : Settings) (p d : ℕ → ℝ) (s n : ℕ) (Q : ℝ) where
  state : State c.D c.T c.root c.reserve p (pulseEnergy p d) s (s+n) Q
  pos : ∀ i, 0<p i
  max : ∀ i, p i ≤ c.U
  radius : ∀ i, 1/2 ≤ d i ∧ d i ≤ 1 ∧ 1/2 ≤ (d i)^2 ∧ c.α+(d i)^2 ≤ 1
  rise : ∀ i, p (i+1) ≤ c.R*p i

namespace Input
variable {c : Settings} {p d : ℕ → ℝ} {s n : ℕ} {Q : ℝ}

lemma energy (I : Input c p d s n Q) (i : ℕ) : 0 < pulseEnergy p d i :=
  sq_pos_of_pos (mul_pos (I.pos i) (lt_of_lt_of_le (by norm_num) (I.radius i).1))
lemma radiusTwo (I : Input c p d s n Q) (i : ℕ) : (p i)^2 ≤ 2*pulseEnergy p d i := by
  dsimp only [pulseEnergy];rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left (I.radius i).2.2.1 (sq_nonneg (p i))]
lemma radiusFour (I : Input c p d s n Q) (i : ℕ) : (p i)^2 ≤ 4*pulseEnergy p d i := by
  linarith only [I.radiusTwo i,I.energy i]
lemma rawRange (I : Input c p d s n Q) (i : ℕ) (lo : s ≤ i) (hi : i < s+n) : 1/2 ≤ p i :=
  by
    have debt:=(I.state.credit i lo hi).bound c.floor
    have raw:=I.state.raw i lo hi
    change 0≤c.cutoff*Real.log (p i)+_ at raw
    have lg:=Real.log_le_sub_one_of_pos (I.pos i)
    by_contra! small
    nlinarith only [raw,debt,c.small,mul_le_mul_of_nonneg_left lg c.positive.le,
      mul_lt_mul_of_pos_left small c.positive]

lemma price (I : Input c p d s n Q) (np : 0 < n) : c.D ≤ Q :=
  I.state.price np c.floor c.budget
lemma cert (I : Input c p d s n Q) : tests p (pulseEnergy p d) s n (Q-c.D) :=
  I.state.cap c.floor c.budget

def left (I : Input c p d s n Q) {k : ℕ} (kn : k ≤ n) : Input c p d s k Q :=
  ⟨I.state.left (by omega),I.pos,I.max,I.radius,I.rise⟩

def right {k m : ℕ} (I : Input c p d s (k+m+1) Q) (kp : 0<k)
    (line : Ceiling p (pulseEnergy p d) s k (height p (pulseEnergy p d) s k))
    (tail : Ceiling p (pulseEnergy p d) (s+k) m (height p (pulseEnergy p d) s k)) :
    Input c p d (s+k) (m+1) (Q-(roll p s k)^2/roll (pulseEnergy p d) s k) := by
  have src : State c.D c.T c.root c.reserve p (pulseEnergy p d) s (s+k+m+1) Q := by
    simpa only [Nat.add_assoc] using I.state
  exact ⟨by simpa only [Nat.add_assoc] using src.right I.pos I.energy kp line tail,I.pos,I.max,I.radius,I.rise⟩

lemma boundary (I : Input c p d s n Q) {k : ℕ} (kp : 0<k) :
    p (s+k) ≤ c.sizes.jump*(p (s+(k-1))/c.sizes.ratio) := by
  have fixed : s+k=s+(k-1)+1 := by omega
  nth_rw 1 [fixed]
  have prev := I.rise (s+(k-1))
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (show 0 < c.sizes.ratio by linarith only [c.rails.1])).mpr
  nlinarith only [mul_le_mul_of_nonneg_right prev (show 0 ≤ c.sizes.ratio by linarith only [c.rails.1]),
    mul_le_mul_of_nonneg_right c.rails.2.2.2.2 (I.pos (s+(k-1))).le]

def newInput (I : Input c p d s n Q) {m j : ℕ} {r : ℝ} (rp : 0<r) (ru : r ≤ 1)
    (h : State c.D c.T c.root c.reserve (fun i => cut j r i*p i) (fun i => (cut j r i)^2*pulseEnergy p d i) s (s+m) Q) :
    Input c (fun i => cut j r i*p i) d s m Q := by
  let w i := cut j r i
  have pos i : 0<w i := by dsimp [w,cut];split <;> positivity
  have top i : w i≤1 := by dsimp [w,cut];split <;> first | exact ru | exact le_rfl
  have down i : w (i+1) ≤ w i := by dsimp [w,cut];split_ifs <;> first | exact le_rfl | exact ru | omega
  have v : (fun i => (cut j r i)^2*pulseEnergy p d i) = pulseEnergy (fun i => cut j r i*p i) d := by
    funext i;dsimp [pulseEnergy];ring
  rw [v] at h
  refine ⟨h,fun i => mul_pos (pos i) (I.pos i),fun i => ?_,I.radius,fun i => ?_⟩
  · exact (mul_le_of_le_one_left (I.pos i).le (top i)).trans (I.max i)
  · change w (i+1)*p (i+1) ≤ c.R*(w i*p i)
    nlinarith only [mul_le_mul_of_nonneg_left (I.rise i) (pos i).le,
      mul_le_mul_of_nonneg_right (down i) (I.pos (i+1)).le]
end Input

lemma madeInput {c : Settings} {p d : ℕ → ℝ} {s m k : ℕ} {Q r : ℝ}
    (I : Input c p d s (m+1) Q) (mp : 0<m) (low : c.cutoff ≤ Q) (half : 1/2 ≤ r) (ru : r ≤ 1)
    (gate : r=1 ∨ (3*roll p s m ≤ 8*roll p s k ∧ (p (s+m)/roll p s m ≤ 1 ∨
      c.α^2*Q*(1+p (s+m)/roll p s m) ≤ 524288)))
    (cov : (1-r)^2*Q ≤ 262144*(1+p (s+m)/roll p s m))
    (top : Q*roll (pulseEnergy p d) s m ≤ (roll p s m)^2*(1+p (s+m)/roll p s m))
    (inner : c.D*roll p s m ≤ Q*p (s+m)) :
    Nonempty (Input c (fun i => cut (s+k) r i*p i) d s m Q) := by
  have rp : 0<r := by linarith only [half]
  rcases gate with rfl | ⟨observed,hard⟩
  · exact ⟨I.newInput rp ru (by simpa [cut] using (I.left (show m≤m+1 by omega)).state)⟩
  apply Nonempty.intro
  apply I.newInput rp ru
  let y := c.live I.pos (fun i => (I.energy i).le) I.radiusFour (roll_pos p I.pos s mp)
    low I.state.under hard top (sub_nonneg.mpr ru) cov
  have init : State c.D c.T c.root c.reserve y.p y.e y.s (y.s+y.m+1) y.Q := by
    change State c.D c.T c.root c.reserve p (pulseEnergy p d) s (s+m+1) Q
    simpa only [Nat.add_assoc] using I.state
  apply State.cropped y init (by linarith only [c.tariffLarge] : 0<c.D) mp half ru rfl
  · change 3*roll p s m ≤ 8*roll p s ((s+k)-s)
    simpa using observed
  · exact inner
  · exact c.floor
  · exact c.budget

lemma largeMarker {c : Settings} {p d : ℕ → ℝ} {s m : ℕ} {Q H : ℝ}
    (I : Input c p d s (m+1) Q) (mp : 0<m) (hp : 0<H) (low : c.cutoff ≤ Q)
    (prev : Ceiling p (pulseEnergy p d) s m H) (hard : Q*H < roll p s m+p (s+m))
    (minH : 1/4 ≤ H)
    (recur : ∀ w : ℕ → ℝ, Input c w d s m Q → Nonempty (Prepared w (pulseEnergy w d) s m Q c.sizes)) :
    Nonempty (Prepared p (pulseEnergy p d) s (m+1) Q c.sizes) := by
  let S := roll p s m
  let a := p (s+m)
  let e := pulseEnergy p d
  let E := roll e s m
  let h := (d (s+m))^2
  let b := demand S a H Q
  have sp : 0<S := roll_pos _ I.pos s mp
  have ap : 0<a := I.pos _
  have dq := I.price (Nat.zero_lt_succ _)
  have dp : 0<c.D := by linarith only [c.tariffLarge]
  have qp := dp.trans_le dq
  have ceiling : E≤H*S := prev m le_rfl
  have price := (div_le_iff₀ hp).mp (old_room p e s m hp I.cert ceiling)
  change S ≤ (Q-c.D)*H at price
  have old : S ≤ Q*H := by nlinarith only [price,mul_pos dp hp]
  have strong : c.D*H ≤ a := by change Q*H < S+a at hard;linarith only [hard,price]
  have sq := RampGrain.square p e I.pos I.energy I.cert (Nat.lt_succ_self m)
  have sw : S^2 ≤ Q*E := by change S^2≤(Q-c.D)*E at sq;nlinarith only [sq,mul_nonneg dp.le (roll_pos _ I.energy s mp).le]
  have x0 : 0<b := hp.trans_le (show H≤b by
    dsimp [b,demand];exact (by linarith only [hp] : H≤256*H).trans (le_max_left ..))
  have X := dose (b:=b) sp ap qp hard.le (le_refl _) (by change b≤2*b;linarith only [x0])
  have cb := smallDose ap hp dq c.tariffLarge c.headroom old strong X
  let previous := p (s+(m-1))/2
  have ix : s+(m-1)+1 = s+m := by omega
  have rawPrev := I.rawRange (s+(m-1)) (by omega) (by omega)
  have ppv : 0<previous := div_pos (I.pos _) (by norm_num)
  have cap : b ≤ previous*((2:ℝ)^(c.J+1)-1) := by
    have le := I.max (s+m)
    have mult : 0 ≤ (2:ℝ)^(c.J+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hprev : 1/4 ≤ previous := by dsimp [previous];linarith only [rawPrev]
    nlinarith only [c.range,mul_le_mul_of_nonneg_right hprev mult,cb.2.2.1,le,x0]
  obtain ⟨x,t,tp,tj,xp,xlim,xlow,doseEq⟩ := chooseDyad x0 ppv cap
  obtain ⟨_,massSq,workMax,_⟩ := prices xp le_rfl tp
  have fl : b^2 ≤ 16*work x t := by rw [doseEq] at massSq;nlinarith only [massSq,sq_nonneg b]
  have fc : work x t ≤ b^2 := by simpa only [doseEq] using workMax
  have choice := selectCut p e I.pos (fun i => (I.energy i).le) I.radiusTwo mp hp dq c.tariffLarge
    c.alpha_pos c.headroom (I.radius (s+m)).2.2.1 (I.radius (s+m)).2.2.2 old strong hard.le sw ceiling fl fc X
  obtain ⟨k,km,Y,gate,rho,cov,gain⟩ := choice
  have sumId : S^2*(1+a/S) = S*(S+a) := by field_simp
  have shape : Q*E ≤ S^2*(1+a/S) := by
    rw [sumId]
    nlinarith only [mul_le_mul_of_nonneg_left ceiling qp.le,mul_le_mul_of_nonneg_left hard.le sp.le]
  have hardRatio : c.D*S ≤ Q*a := by
    nlinarith only [mul_le_mul_of_nonneg_left strong qp.le,mul_le_mul_of_nonneg_left old dp.le]
  let w i := cut (s+k) Y.factor i*p i
  let v i := (cut (s+k) Y.factor i)^2*e i
  have rr : 1/2 ≤ Y.factor := by linarith only [rho]
  obtain ⟨fresh⟩ := madeInput I mp low rr Y.factor1 gate cov shape hardRatio
  obtain ⟨pre⟩ := recur w fresh
  have eqv : pulseEnergy w d = v := by funext i;dsimp only [w,v,e,pulseEnergy];ring
  have cert : tests w v s m (Q-c.D) := eqv ▸ fresh.cert
  have prepared : Prepared w v s m Q c.sizes := eqv ▸ pre
  have first : x ≤ 2*w (s+(m-1)) := by
    have c0 : 1/2 ≤ cut (s+k) Y.factor (s+(m-1)) := by unfold cut;split <;> first | exact rr | norm_num
    dsimp [w];dsimp [previous] at xlim
    nlinarith only [xlim,mul_le_mul_of_nonneg_right c0 (I.pos (s+(m-1))).le, I.pos (s+(m-1))]
  have ix' : s+m-1=s+(m-1) := by omega
  have link : x ≤ c.sizes.jump*(w (s+(m-1))/c.sizes.ratio) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by linarith only [c.rails.1])).mpr
    nlinarith only [mul_le_mul_of_nonneg_right first (show 0 ≤ c.sizes.ratio by linarith only [c.rails.1]),
      mul_le_mul_of_nonneg_right c.rails.2.2.2.1 (fresh.pos (s+(m-1))).le]
  have loX : c.sizes.base ≤ x := by
    have non : c.sizes.base*3 ≤ min previous b := by
      apply le_min
      · dsimp [previous];linarith only [rawPrev,c.base.2]
      · linarith only [minH,X.base,c.base.2]
    linarith only [xlow,non]
  have last : a ≤ c.sizes.jump*(mass x t/2) := by
    rw [doseEq]
    nlinarith only [X.linear,mul_le_mul_of_nonneg_right (I.state.under.trans c.rails.2.2.1) x0.le,sp,ap]
  have loA : 2*c.sizes.base ≤ a := by
    have z := I.rawRange (s+m) (by omega) (by omega);change 2*c.sizes.base ≤ p (s+m);linarith only [z,c.base.2]
  have cutmax : 2*Y.cut ≤ a := by nlinarith only [cb.2.2.1,Y.cut1,x0]
  have hol := attainedHard I.pos (fun i => (I.energy i).le) I.radiusFour hp
    (by linarith only [c.tariffLarge] : 16≤c.D) (c.diameter I.state.under) prev price hard
  have endpoint : e (s+m)=a^2*h := by dsimp only [e,a,h,pulseEnergy];ring
  have comp : k+(m-k)=m := Nat.add_sub_of_le km
  exact hardAfter I.pos I.energy I.radiusFour (s:=s) (k:=k) (l:=m-k) (Q:=Q) comp doseEq
    mp tp xp (by linarith only [c.tariffLarge] : 520 ≤ c.D) hp.le prev hol
    (I.radius (s+m)).2.2.1 endpoint Y (by linarith only [rho]) cutmax gain c.rails.2.1
    c.base.1 ((by omega : t+1≤c.J+2).trans c.steps) loX loA c.rails.1
    (by rwa [←doseEq]) cert (by rwa [ix']) link prepared


lemma construct (c : Settings) (d : ℕ → ℝ)
    (cheap : ∀ {p : ℕ → ℝ} {s n : ℕ} {q Q : ℝ},
      Input c p d s n Q → 0<n → q≤c.cutoff → c.D≤q → q≤Q → tests p (pulseEnergy p d) s n (q-c.D) →
      Ceiling p (pulseEnergy p d) s n (height p (pulseEnergy p d) s n) →
      Nonempty (Prepared p (pulseEnergy p d) s n Q c.sizes))
    (n : ℕ) : ∀ {p : ℕ → ℝ} {s : ℕ} {Q : ℝ}, 0<n →
    Input c p d s n Q → Nonempty (Prepared p (pulseEnergy p d) s n Q c.sizes) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p s Q np I
    let e := pulseEnergy p d
    have dq := I.price np
    have dp : 0<c.D := by linarith only [c.tariffLarge]
    by_cases first : n=1
    · subst n
      have tiny : tests p e s 1 (c.D-c.D) := by
        intro j hj v _ _
        simp [show j=0 by omega]
      have ce : Ceiling p e s 1 (height p e s 1) := by
        intro j hj
        rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
        · simp [roll]
        · rw [height,div_mul_cancel₀ _ (roll_pos p I.pos s (by decide : 0<1)).ne']
      exact cheap I (by decide) c.cheapBase le_rfl dq tiny ce
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
    have mp : 0<m := by omega
    obtain ⟨k,kp,km,hp,before,tail⟩ := first_pool p e I.pos I.energy s mp
    let H := height p e s k
    have prev : Ceiling p e s m H := before
    have fin : roll p s (m+1)=roll p s m+p (s+m) := Finset.sum_range_succ ..
    by_cases fits : roll p s (m+1) ≤ Q*H
    · let l := m-k
      have split : k+l=m := Nat.add_sub_of_le km
      have sr : k+(l+1)=m+1 := by omega
      have line : Ceiling p e s k H := fun j hj => before j (hj.trans km)
      have child := (show Input c p d s (k+l+1) Q by simpa only [split] using I).right kp line tail
      obtain ⟨left⟩ := ih k (by omega) kp (I.left (by omega))
      obtain ⟨right⟩ := ih (l+1) (by omega) (Nat.zero_lt_succ _) child
      have both := Prepared.regular I.pos I.energy kp (Nat.zero_lt_succ l)
        (show 0≤c.sizes.jump by linarith only [c.rails.2.1]) (I.boundary kp)
        (C:=Q-c.D) (fun j hj => I.cert j (by omega)) (by linarith only [dp]) line
        (by rwa [sr]) left right
      simpa only [sr] using both
    · have hard : Q*H < roll p s m+p (s+m) := fin ▸ lt_of_not_ge fits
      by_cases low : Q≤c.cutoff
      · have price := (div_le_iff₀ hp).mp (old_room p e s m hp I.cert (before m le_rfl))
        exact cheap I np low dq le_rfl I.cert (attainedHard I.pos (fun j => (I.energy j).le)
          I.radiusFour hp (by linarith only [c.tariffLarge] : 16≤c.D) (c.diameter I.state.under) prev price hard)
      have start : e s ≤ H*p s := by simpa [roll] using before 1 (by omega)
      have base := I.rawRange s le_rfl (by omega)
      have hmin : 1/4 ≤ H := by
        apply le_of_mul_le_mul_right (a:=p s) _ (I.pos _)
        nlinarith only [start,I.radiusTwo s,mul_le_mul_of_nonneg_right base (I.pos s).le]
      exact largeMarker I mp hp (le_of_not_ge low) prev hard hmin (fun w src => ih m (by omega) mp src)


end
end LogisticRenewal.PilotStage

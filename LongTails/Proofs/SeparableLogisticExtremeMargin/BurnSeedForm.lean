import LongTails.Proofs.SeparableLogisticClockConstruction
import LongTails.Proofs.SeparableLogisticExtremeMargin.BurnAxes
import LongTails.Proofs.SeparableLogisticExtremeMargin.SeedEnvelope
import LongTails.Proofs.SeparableLogisticExtremeMargin.UltraLeak

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
open LongTails.Proofs.SeparableLogisticSecants

noncomputable def update (a b x : ℝ) := x+a*Real.sigmoid (-(b+x))

lemma cold (z X : ℝ) (h : X ≤ z) : Real.sigmoid (-z) ≤ Real.exp (-X) := by
  rw [Real.sigmoid_def,neg_neg,Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_le_exp.mpr h])

lemma monotone {a b x y X : ℝ} (ha : 0 ≤ a) (hX : a*Real.exp (-X) ≤ 1)
    (hx : X ≤ b+x) (hxy : x ≤ y) : update a b x ≤ update a b y := by
  obtain ⟨z,_,hz,he⟩ := secant (-(b+x)) (-(b+y))
  have hz' : z ≤ -X := hz.trans (max_le (by linarith) (by linarith))
  have hs : slope z ≤ Real.exp (-X) :=
    (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith [Real.sigmoid_nonneg z])).trans
      ((Real.sigmoid_strictMono.monotone hz').trans (cold X X le_rfl))
  have H := (mul_le_mul_of_nonneg_left hs ha).trans hX
  unfold update
  nlinarith only [mul_le_mul_of_nonneg_right H (sub_nonneg.mpr hxy),
    congrArg (fun w : ℝ => a*w) he]

lemma shift {x L r:ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) (hL : 2*r-1 ≤ Real.exp L) :
    r*Real.sigmoid (-(x+L)) ≤ Real.sigmoid (-x) := by
  rw [Real.sigmoid_def,Real.sigmoid_def,neg_neg,neg_neg,Real.exp_add]
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hr' : 0 ≤ r-1 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hL (Real.exp_pos x).le,
    mul_le_mul_of_nonneg_right he hr']

lemma comparison {a a' b b' x x' X L r B : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hX : a*Real.exp (-X) ≤ 1) (hx : X ≤ b+x) (hx' : 0 ≤ b'+x')
    (hab : a ≤ r*a') (hr : 1 ≤ r) (hL : 2*r-1 ≤ Real.exp L)
    (hb : b' ≤ b+B) (hp : x ≤ x'+(B+L)) :
    update a b x ≤ update a' b' x'+(B+L) := by
  apply (monotone ha hX hx hp).trans
  have h := Real.sigmoid_strictMono.monotone (show -(b+(x'+(B+L))) ≤ -((b'+x')+L) by linarith)
  have h₁ := mul_le_mul_of_nonneg_left h ha
  have h₂ := mul_le_mul_of_nonneg_right hab (Real.sigmoid_nonneg (-((b'+x')+L)))
  have h₃ := mul_le_mul_of_nonneg_left (shift hx' hr hL) ha'
  unfold update
  linarith only [h₁,h₂,show r*a'*Real.sigmoid (-((b'+x')+L))=a'*(r*Real.sigmoid (-((b'+x')+L))) by ring,h₃]

lemma run {a a' X L r B : ℝ} (b b' x x' : ℕ → ℝ) (T : ℕ)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hX : a*Real.exp (-X) ≤ 1)
    (hx : ∀ t<T,X ≤ b t+x t) (hx' : ∀ t<T,0 ≤ b' t+x' t)
    (hab : a ≤ r*a') (hr : 1 ≤ r) (hL : 2*r-1 ≤ Real.exp L)
    (hb : ∀ t<T,b' t ≤ b t+B) (hzero : x 0 ≤ x' 0+(B+L))
    (hstep : ∀ t<T,x (t+1)=update a (b t) (x t))
    (hstep' : ∀ t<T,x' (t+1)=update a' (b' t) (x' t)) :
    ∀ j≤T,x j ≤ x' j+(B+L) := by
  intro j
  induction j with
  | zero => exact fun _ => hzero
  | succ j ih =>
    intro hj
    have ht : j<T := by omega
    rw [hstep j ht,hstep' j ht]
    exact comparison ha ha' hX (hx j ht) (hx' j ht) hab hr hL (hb j ht) (ih (by omega))

end LongTails.Proofs.SeparableLogisticExtremeMargin.Seed

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
open LongTails.Proofs.SeparableLogisticSecants

lemma tail_lip {u v X : ℝ} (hu : X ≤ u) (hv : X ≤ v) :
    |Real.sigmoid (-u)-Real.sigmoid (-v)| ≤ Real.exp (-X)*|u-v| := by
  obtain ⟨z,_,h₂,he⟩ := secant (-u) (-v)
  have h₃ : z ≤ -X := h₂.trans (max_le (by linarith) (by linarith))
  have h₄ : slope z ≤ Real.exp (-X) :=
    (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith [Real.sigmoid_nonneg z])).trans
      ((Real.sigmoid_strictMono.monotone h₃).trans (cold X X le_rfl))
  rw [he,abs_mul,abs_of_pos (positive z),show -u- -v= -(u-v) by ring,abs_neg]
  exact mul_le_mul_of_nonneg_right h₄ (abs_nonneg _)

lemma weighted_decay {M b : ℝ} (hM : 0 ≤ M) (hb : M ≤ b) :
    (1+b)*Real.exp (-b) ≤ (1+M)*Real.exp (-M) := by
  have he := Real.add_one_le_exp (b-M)
  have h₁ : 1+b ≤ (1+M)*Real.exp (b-M) := by
    nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 1+M by linarith),mul_nonneg hM (sub_nonneg.mpr hb)]
  apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-b)).le).trans
  simp only [mul_assoc,← Real.exp_add,show b-M+-b= -M by ring,le_refl]

lemma relative_step {a a' b b' x x' X L r D M e : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (he : 0 ≤ e)
    (hX : a*Real.exp (-X) ≤ 1) (hx : X ≤ b+x) (hbase : 0 ≤ b') (hxp : 0 ≤ x')
    (hab : a ≤ r*a') (hr : 1 ≤ r) (hL : 0 ≤ L) (hshift : 2*r-1 ≤ Real.exp L)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hrel : b'-b ≤ D*(1+b))
    (hclose : x ≤ x'+(D*(1+M)+L+e)) :
    update a b x ≤ update a' b' x'+(D*(1+M)+L+e)+a*D*((1+M)*Real.exp (-M)) := by
  have hb' : 0 ≤ b'+x' := add_nonneg hbase hxp
  have haM : 0 ≤ a*D*((1+M)*Real.exp (-M)) := by positivity
  let B := D*(1+M)+e
  have hclose' : x ≤ x'+(B+L) := by dsimp only [B]; linarith
  by_cases hs : b' ≤ b+B
  · have H := comparison ha ha' hX hx hb' hab hr hshift hs hclose'
    dsimp only [B] at H; linarith
  have bM : M < b := by
    by_contra! h
    have h₂ := mul_le_mul_of_nonneg_left (by linarith only [h] : 1+b ≤ 1+M) hD
    dsimp only [B] at hs; linarith
  have bb : b ≤ b' := by
    have : 0 ≤ B := by dsimp only [B]; positivity
    linarith
  apply (monotone ha hX hx hclose').trans
  have hcomp : Real.sigmoid (-(b+(x'+(B+L)))) ≤ Real.sigmoid (-(b+x'+L)) := by
    apply Real.sigmoid_strictMono.monotone
    have : 0 ≤ B := by dsimp only [B]; positivity
    linarith
  have hh := tail_lip (X:=b) (u:=b+x'+L) (v:=b'+x'+L) (by linarith) (by linarith)
  rw [show b+x'+L-(b'+x'+L)= -(b'-b) by ring,abs_neg,abs_of_nonneg (sub_nonneg.mpr bb)] at hh
  have coef := (le_abs_self _).trans hh
  have hs₁ := mul_le_mul_of_nonneg_left hcomp ha
  have hs₂ := mul_le_mul_of_nonneg_left coef ha
  have hs₃ : a*Real.sigmoid (-(b'+x'+L)) ≤ a'*Real.sigmoid (-(b'+x')) := by
    calc _ ≤ r*a'*Real.sigmoid (-(b'+x'+L)) := mul_le_mul_of_nonneg_right hab (Real.sigmoid_nonneg _)
         _ = a'*(r*Real.sigmoid (-(b'+x'+L))) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (shift hb' hr hshift) ha'
  have hc : a*(Real.exp (-b)*(b'-b)) ≤ a*D*((1+M)*Real.exp (-M)) := by
    calc _ ≤ a*(Real.exp (-b)*(D*(1+b))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrel (Real.exp_pos _).le) ha
         _ = a*D*((1+b)*Real.exp (-b)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_decay hM bM.le) (mul_nonneg ha hD)
  unfold update
  dsimp only [B] at *
  linarith only [hs₁,hs₂,hs₃,hc]

lemma relative_run {a a' X r D : ℝ} (b b' x x' : ℕ → ℝ) (T : ℕ)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hX : a*Real.exp (-X) ≤ 1)
    (hx : ∀ t<T,X ≤ b t+x t) (hb' : ∀ t<T,0 ≤ b' t) (hx' : ∀ t<T,0 ≤ x' t)
    (hab : a ≤ r*a') (hr : 1 ≤ r) (hD : 0 ≤ D)
    (hrel : ∀ t<T,b' t-b t ≤ D*(1+b t)) (hzero : x 0 ≤ x' 0)
    (hstep : ∀ t<T,x (t+1)=update a (b t) (x t))
    (hstep' : ∀ t<T,x' (t+1)=update a' (b' t) (x' t)) :
    x T ≤ x' T+2*D*(1+Real.log (1+a*T))+2*Real.log r := by
  let M := Real.log (1+a*T)
  let L := 2*Real.log r
  let E := a*D*((1+M)*Real.exp (-M))
  have hAT : 0 ≤ a*(T:ℝ) := mul_nonneg ha (Nat.cast_nonneg _)
  have hM : 0 ≤ M := Real.log_nonneg (by linarith)
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (Real.log_nonneg hr)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hshift : 2*r-1 ≤ Real.exp L := by
    rw [show L=Real.log r+Real.log r by dsimp only [L]; ring,Real.exp_add,Real.exp_log (by linarith : 0<r)]
    nlinarith only [sq_nonneg (r-1)]
  have step (t : ℕ) (ht : t ≤ T) : x t ≤ x' t+(D*(1+M)+L+(t:ℝ)*E) := by
    induction t with
    | zero => simp only [Nat.cast_zero,zero_mul,add_zero]; nlinarith only [hzero,hL,mul_nonneg hD (show 0 ≤ 1+M by linarith)]
    | succ t ih =>
      have hlt : t<T := by omega
      have he : 0 ≤ (t:ℝ)*E := mul_nonneg (Nat.cast_nonneg _) hE
      have H := relative_step ha ha' he hX (hx t hlt) (hb' t hlt) (hx' t hlt)
        hab hr hL hshift hM hD (hrel t hlt) (ih (by omega))
      rw [hstep t hlt,hstep' t hlt,Nat.cast_succ]
      change update a (b t) (x t) ≤ update a' (b' t) (x' t)+(D*(1+M)+L+((t:ℝ)+1)*E)
      change update a (b t) (x t) ≤ update a' (b' t) (x' t)+(D*(1+M)+L+(t:ℝ)*E)+E at H
      linarith only [H]
  have hc : (T:ℝ)*a*Real.exp (-M) ≤ 1 := by
    rw [Real.exp_neg,Real.exp_log (by linarith : 0<1+a*T),← div_eq_mul_inv,div_le_one (by linarith : 0<1+a*T)]
    linarith
  have hec : (T:ℝ)*E ≤ D*(1+M) := by
    dsimp only [E]
    nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hD (show 0 ≤ 1+M by linarith))]
  change x T ≤ x' T+2*D*(1+M)+L
  linarith only [step T le_rfl,hec]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Seed

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
noncomputable def state (a : ℝ) (b : ℕ→ℝ) : ℕ→ℝ := Nat.rec (0:ℝ) (fun t x => update a (b t) x)
lemma state_positive (b : ℕ→ℝ) {a : ℝ} (ha : 0≤a) (t : ℕ) : 0≤state a b t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact add_nonneg ih (mul_nonneg ha (Real.sigmoid_nonneg _))

lemma relative_both (b b' : ℕ→ℝ) (T : ℕ) {a a' h X D : ℝ} (ha : a∈Set.Icc (0:ℝ) h) (ha' : a'∈Set.Icc (0:ℝ) h)
    (hX : h*Real.exp (-X)≤1) (hP : 0≤X) (hD : 0≤D) (ar : a≤(1+D)*a') (ar' : a'≤(1+D)*a)
    (hb : ∀ t<T,X≤b t ∧ X≤b' t)
    (rel : ∀ t<T,b' t-b t≤D*(1+b t) ∧ b t-b' t≤D*(1+b' t)) :
    |state a b T-state a' b' T|≤4*D*(1+Real.log (1+h*(T:ℝ))) := by
  have hh := ha.1.trans ha.2
  have logH := Real.log_nonneg (show 1≤1+h*(T:ℝ) by linarith only [mul_nonneg hh (Nat.cast_nonneg T)])
  have ln : Real.log (1+D)≤D := by linarith only [Real.log_le_sub_one_of_pos (show 0<1+D by linarith)]
  have one (c c' : ℝ) (m m' : ℕ→ℝ) (hc : c∈Set.Icc (0:ℝ) h) (hc' : c'∈Set.Icc (0:ℝ) h) (rc : c≤(1+D)*c')
      (hm : ∀ t<T,X≤m t ∧ X≤m' t) (rr : ∀ t<T,m' t-m t≤D*(1+m t)) :
      state c m T≤state c' m' T+4*D*(1+Real.log (1+h*(T:ℝ))) := by
    have L := relative_run m m' (state c m) (state c' m') T hc.1 hc'.1
      ((mul_le_mul_of_nonneg_right hc.2 (Real.exp_pos _).le).trans hX)
      (fun t ht => (hm t ht).1.trans (le_add_of_nonneg_right (state_positive m hc.1 t))) (fun t ht => hP.trans (hm t ht).2)
      (fun t _ => state_positive m' hc'.1 t) rc (by linarith only [hD]) hD rr le_rfl (fun _ _ => rfl) (fun _ _ => rfl)
    have l := Real.log_le_log (show 0<1+c*(T:ℝ) by positivity [hc.1])
      (add_le_add_right (mul_le_mul_of_nonneg_right hc.2 (Nat.cast_nonneg T)) 1)
    nlinarith only [L,ln,mul_le_mul_of_nonneg_left l hD,mul_nonneg hD logH]
  exact abs_le.mpr ⟨by linarith only [one a' a b' b ha' ha ar' (fun t ht => (hb t ht).symm) (fun t ht => (rel t ht).2)],
    by linarith only [one a a' b b' ha ha' ar hb (fun t ht => (rel t ht).1)]⟩

lemma instantaneous (b b' : ℕ→ℝ) (t : ℕ) {a a' h X Y B D : ℝ} (ha : a∈Set.Icc (0:ℝ) h) (ha' : a'∈Set.Icc (0:ℝ) h)
    (hX : h*Real.exp (-X)≤1) (hP : 0≤X) (hD : 0≤D) (hB : 0≤B) (ar : a≤(1+D)*a') (ar' : a'≤(1+D)*a)
    (hb : ∀ s≤t,X≤b s ∧ X≤b' s) (last : Y≤b t ∧ Y≤b' t) (gap : ∀ s≤t,|b s-b' s|≤B) :
    |Real.sigmoid (-(b t+state a b t))-Real.sigmoid (-(b' t+state a' b' t))|≤Real.exp (-Y)*(2*B+2*D) := by
  have shift : 2*(1+D)-1≤Real.exp (2*D) := by linarith only [Real.add_one_le_exp (2*D)]
  have one (c c' : ℝ) (m m' : ℕ→ℝ) (hc : c∈Set.Icc (0:ℝ) h) (hc' : c'∈Set.Icc (0:ℝ) h)
      (rc : c≤(1+D)*c') (hm : ∀ s≤t,X≤m s ∧ X≤m' s) (dist : ∀ s≤t,m' s≤m s+B) :
      state c m t≤state c' m' t+(B+2*D) :=
    run m m' (state c m) (state c' m') t hc.1 hc'.1 ((mul_le_mul_of_nonneg_right hc.2 (Real.exp_pos _).le).trans hX)
      (fun s hs => (hm s hs.le).1.trans (le_add_of_nonneg_right (state_positive m hc.1 s)))
      (fun s hs => (hP.trans (hm s hs.le).2).trans (le_add_of_nonneg_right (state_positive m' hc'.1 s)))
      rc (by linarith only [hD]) shift (fun s hs => dist s hs.le) (by change (0:ℝ)≤0+(B+2*D);linarith only [hB,hD])
      (fun _ _ => rfl) (fun _ _ => rfl) t le_rfl
  have L := one a a' b b' ha ha' ar hb (fun s hs => by linarith only [(abs_le.mp (gap s hs)).1])
  have R := one a' a b' b ha' ha ar' (fun s hs => (hb s hs).symm) (fun s hs => by linarith only [(abs_le.mp (gap s hs)).2])
  have D' := abs_le.mpr ⟨show -(B+2*D)≤state a b t-state a' b' t by linarith only [R],by linarith only [L]⟩
  have base := tail_lip (last.1.trans (le_add_of_nonneg_right (state_positive b ha.1 t)))
    (last.2.trans (le_add_of_nonneg_right (state_positive b' ha'.1 t)))
  apply base.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [show (b t+state a b t)-(b' t+state a' b' t)=(b t-b' t)+(state a b t-state a' b' t) by ring]
  exact (abs_add_le ..).trans (by linarith only [gap t le_rfl,D'])

end LongTails.Proofs.SeparableLogisticExtremeMargin.Seed

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Seed

noncomputable def collected (h ν d : ℝ) (b : ℕ→ℝ) (t : ℕ) := state (h*ν*d) b t/d
noncomputable def answer (h ν d : ℝ) (b : ℕ→ℝ) (t : ℕ) := Real.sigmoid (-(b t+state (h*ν*d) b t))

lemma gain {h ν d e K : ℝ} (hh : 0≤h) (hn : ν∈Set.Icc (0:ℝ) 1)
    (hd : d∈Set.Icc (1/4:ℝ) 1) (he : e∈Set.Icc (1/4:ℝ) 1) (dist : |d-e|≤K) :
    h*ν*d∈Set.Icc (0:ℝ) h ∧ h*ν*d≤(1+4*K)*(h*ν*e) := by
  have p := mul_nonneg hh hn.1
  have k := (abs_nonneg (d-e)).trans dist
  have hi := mul_le_mul_of_nonneg_left hn.2 hh
  have hde : d≤(1+4*K)*e := by nlinarith only [(abs_le.mp dist).2,mul_le_mul_of_nonneg_left he.1 k]
  exact ⟨⟨mul_nonneg p (by linarith only [hd.1]),(mul_le_mul_of_nonneg_left hd.2 p).trans (by linarith only [hi])⟩,
    by nlinarith only [mul_le_mul_of_nonneg_left hde p]⟩

lemma sensitivity {h ν d e g K X : ℝ} (b v : ℕ→ℝ) (t : ℕ)
    (hh : (2:ℝ)^16384≤h) (hn : ν∈Set.Icc (0:ℝ) 1) (hg : 0<g) (gmax : g≤1)
    (hd : d∈Set.Icc (1/4:ℝ) 1) (he : e∈Set.Icc (1/4:ℝ) 1)
    (cutoff : h≤2^130*Real.log (1/g^2)) (timecap : (t:ℝ)*g^2≤2*h)
    (dist : |d-e|≤K) (hX : h*Real.exp (-X)≤1/3) (hP : 0≤X)
    (floor : ∀ j<t,X≤b j ∧ X≤v j)
    (bias : ∀ j<t,v j-b j≤4*K*(1+b j) ∧ b j-v j≤4*K*(1+v j)) :
    g*|collected h ν d b t-collected h ν e v t|≤80*K/h^4096 := by
  have hp : 0<h := lt_of_lt_of_le (by positivity) hh
  have k := (abs_nonneg (d-e)).trans dist
  obtain ⟨ha,ar⟩ := gain hp.le hn hd he dist
  obtain ⟨ha',ar'⟩ := gain hp.le hn he hd (abs_sub_comm d e ▸ dist)
  have rel := relative_both b v t ha ha' (by linarith only [hX]) hP (show 0≤4*K by positivity) ar ar' floor bias
  have cold := (mul_le_mul_of_nonneg_right ha'.2 (Real.exp_pos (-X)).le).trans hX
  have cap := (LongTails.Proofs.SeparableLogisticExtremeMargin.SeedEnvelope.bound ha'.1 (by linarith only [cold]) (state (h*ν*e) v) v t rfl (fun j hj => (floor j hj).2) (fun _ _ => rfl) t le_rfl).2
  let L := 1+Real.log (1+h*(t:ℝ))
  have lpos : 0≤L := by dsimp only [L]; linarith only [Real.log_nonneg (show 1≤1+h*(t:ℝ) by linarith only [mul_nonneg hp.le (Nat.cast_nonneg t)])]
  have cap' : state (h*ν*e) v t≤L := by
    have m : 3*(h*ν*e)*Real.exp (-X)≤h := by
      have h₁ : 1≤h := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans hh
      nlinarith only [cold,h₁]
    exact cap.trans ((Real.log_le_log (by positivity [ha'.1]) (show 1+3*(h*ν*e)*Real.exp (-X)*(t:ℝ)≤1+h*(t:ℝ) by
      linarith only [mul_le_mul_of_nonneg_right m (Nat.cast_nonneg t)])).trans (by dsimp only [L];linarith))
  have dp : 0<d := by linarith only [hd.1]
  have ep : 0<e := by linarith only [he.1]
  have d4 : d⁻¹≤4 := (inv_le_comm₀ dp (by norm_num : (0:ℝ)<4)).mpr (by norm_num at hd ⊢;linarith only [hd.1])
  have d16 : |d⁻¹-e⁻¹|≤16*K := by
    rw [show d⁻¹-e⁻¹=(e-d)/(d*e) by field_simp ,abs_div,abs_of_pos (mul_pos dp ep),div_le_iff₀ (mul_pos dp ep),abs_sub_comm e d]
    have lo := mul_le_mul hd.1 he.1 (by norm_num) dp.le
    nlinarith only [dist,mul_le_mul_of_nonneg_left lo k]
  have ID : collected h ν d b t-collected h ν e v t=(state (h*ν*d) b t-state (h*ν*e) v t)*d⁻¹+state (h*ν*e) v t*(d⁻¹-e⁻¹) := by unfold collected;ring
  have H := abs_add_le ((state (h*ν*d) b t-state (h*ν*e) v t)*d⁻¹) (state (h*ν*e) v t*(d⁻¹-e⁻¹))
  rw [←ID,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr dp),abs_of_nonneg (state_positive v ha'.1 t)] at H
  have up : |collected h ν d b t-collected h ν e v t|≤80*K*L := by
    nlinarith only [H,mul_le_mul rel d4 (inv_pos.mpr dp).le (by dsimp only [L] at lpos; positivity : 0≤4*(4*K)*(1+Real.log (1+h*(t:ℝ)))),
      mul_le_mul cap' d16 (abs_nonneg _) lpos]
  have leak := LongTails.Proofs.SeparableLogisticExtremeMargin.SeedAxes.leak_budget t hh hg gmax cutoff ⟨hp.le,le_rfl⟩ timecap
  change g*L≤1/h^4096 at leak
  rw [show 80*K/h^4096=(80*K)*(1/h^4096) by ring]
  exact (mul_le_mul_of_nonneg_left up hg.le).trans ((by ring_nf : g*(80*K*L)=80*K*(g*L)) ▸ mul_le_mul_of_nonneg_left leak (show 0≤80*K by positivity))

lemma instantaneous_small {h ν d e K Y : ℝ} (b v : ℕ→ℝ) (t : ℕ)
    (hh : (2:ℝ)^16384≤h) (hn : ν∈Set.Icc (0:ℝ) 1)
    (hd : d∈Set.Icc (1/4:ℝ) 1) (he : e∈Set.Icc (1/4:ℝ) 1) (dist : |d-e|≤K)
    (Ylow : h/4096≤Y) (floor : ∀ j≤t,h/4096≤b j ∧ h/4096≤v j)
    (last : Y≤b t ∧ Y≤v t) (bias : ∀ j≤t,|b j-v j|≤2^20*(1+Y)*K) :
    |answer h ν d b t-answer h ν e v t|≤K/h^4000 := by
  have hp : 0<h := lt_of_lt_of_le (by positivity) hh
  have k := (abs_nonneg (d-e)).trans dist
  have yp : 0≤Y := (div_nonneg hp.le (by norm_num)).trans Ylow
  obtain ⟨ha,ar⟩ := gain hp.le hn hd he dist
  obtain ⟨ha',ar'⟩ := gain hp.le hn he hd (abs_sub_comm d e ▸ dist)
  have room := LongTails.Proofs.SeparableLogisticExtremeMargin.SeedAxes.log_room hh
  have room' : (4001:ℝ)*Real.log h≤h/8192 := by linarith only [room,Real.log_nonneg ((one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans hh)]
  have expBound (X : ℝ) (hX : h/8192≤X) : Real.exp (-X)≤1/h^4001 := by
    rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (pow_pos hp _)
    have m := Real.exp_le_exp.mpr (room'.trans hX)
    rw [show (4001:ℝ)=(4001:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hp] at m
    exact m
  have large : (2:ℝ)^22≤h := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by norm_num : 22≤16384)).trans hh
  have hp₁ : 1≤h := by linarith only [large]
  have small : h*Real.exp (-(h/4096))≤1 := by
    apply (mul_le_mul_of_nonneg_left (expBound _ (by linarith only [hp])) hp.le).trans
    rw [show h^4001=h*h^4000 by ring];field_simp
    exact one_le_pow₀ hp₁
  have inst := instantaneous b v t ha ha' small (by positivity) (show 0≤4*K by positivity)
    (show 0≤2^20*(1+Y)*K by positivity) ar ar' floor last bias
  have peak : Real.exp (-Y)*(1+Y)≤2*Real.exp (-(Y/2)) := by
    have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Y/2)) (Real.exp_pos (-Y)).le
    rw [←Real.exp_add,show -Y+Y/2= -(Y/2) by ring] at a
    nlinarith only [a,Real.exp_pos (-Y)]
  have e0 : Real.exp (-Y)≤Real.exp (-(Y/2)) := Real.exp_le_exp.mpr (by linarith only [yp])
  have absorb : (2:ℝ)^22+8≤h := (show (2:ℝ)^22+8≤2^23 by norm_num).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by norm_num : 23≤16384)).trans hh)
  have upper : ((2:ℝ)^22+8)*Real.exp (-(Y/2))≤1/h^4000 := by
    apply (mul_le_mul absorb (expBound _ (by linarith only [Ylow])) (Real.exp_pos _).le hp.le).trans
    rw [show h^4001=h*h^4000 by ring];field_simp; norm_num
  change |Real.sigmoid _-Real.sigmoid _|≤_
  rw [show K/h^4000=(1/h^4000)*K by ring]
  apply LE.le.trans _ (mul_le_mul_of_nonneg_right upper k)
  nlinarith only [inst,mul_le_mul_of_nonneg_right peak k,mul_le_mul_of_nonneg_right e0 k]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Seed

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration

abbrev Features := Bool×Bool→ℝ
noncomputable def slowUnit (h g : ℝ) (t : ℕ) := h*(1+(t:ℝ)*g)
noncomputable def seedBase (h ν g g₀ : ℝ) (A : ℝ) (U : Bool→ℝ) (X v : Features) :=
  h*ν/8+A/(8*g₀)+(∑ j,U j)/(128*g)+∑ i,(8*g+2*v i)*X i
noncomputable def seedSlope (g : ℝ) (v : Features) := 1/4+3/64-4*g*(∑ i,v i)

lemma slowUnit_mul (h g : ℝ) (t : ℕ) : slowUnit h g t*g=axisScale h g t := by unfold slowUnit axisScale;ring
lemma slowUnit_le {h g : ℝ} (hp : 0≤h) (gp : 0≤g) {t t' : ℕ} (ht : t≤t') : slowUnit h g t≤slowUnit h g t' := by unfold slowUnit;gcongr
lemma slowUnit_lower {h g : ℝ} (hp : 0≤h) (gp : 0≤g) (t : ℕ) : h≤slowUnit h g t := by
  unfold slowUnit
  nlinarith only [mul_nonneg hp (mul_nonneg (Nat.cast_nonneg t) gp)]

lemma sum4bound (v : Features) {a : ℝ} (hv : ∀ i,|v i|≤a) : |∑ i,v i|≤4*a := by
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (s:=Finset.univ) fun i _ => hv i).trans_eq (by simp ))

lemma slotbox {g q : ℝ} (gp : g∈Set.Icc (0:ℝ) (1/128)) (hq : |q|≤1/6) : |8*g+2*q|≤1 :=
  abs_le.mpr ⟨by linarith only [gp.1,(abs_le.mp hq).1],by linarith only [gp.2,(abs_le.mp hq).2]⟩

lemma floor_base (t : ℕ) {h ν g g₀ A : ℝ} (U : Bool→ℝ) (X v : Features)
    (hp : 0≤h) (hg : 0<g) (gs : g≤1/128) (frame : g₀∈Set.Icc g (2*g))
    (nu : 1/3≤ν) (ax : axisScale h g t/256≤A) (u : ∀ j,0≤U j)
    (x : ∀ i,|X i|≤h/256) (f : ∀ i,|v i|≤1/6) :
    slowUnit h g t/4096≤seedBase h ν g g₀ A U X v := by
  have gs₀ : 0<g₀ := hg.trans_le frame.1
  have sg := slowUnit_mul h g t
  have mp := hp.trans (slowUnit_lower hp hg.le t)
  have core : slowUnit h g t/4096≤A/(8*g₀) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [ax,sg,mul_le_mul_of_nonneg_left frame.2 mp]
  have fast := (abs_le.mp (sum4bound (fun i => (8*g+2*v i)*X i) (a:=h/256) (fun i => by
    rw [abs_mul];exact ((mul_le_mul_of_nonneg_right (slotbox ⟨hg.le,gs⟩ (f i)) (abs_nonneg _)).trans (by simpa only [one_mul] using x i))))).1
  have up := div_nonneg (Finset.sum_nonneg (s:=Finset.univ) (fun j _ => u j)) (show 0≤128*g by positivity)
  unfold seedBase
  nlinarith only [core,fast,up,mul_le_mul_of_nonneg_left nu hp,hp]

lemma slope_box {g : ℝ} (v : Features) (hg : g∈Set.Icc (0:ℝ) (1/128)) (f : ∀ i,|v i|≤1/6) :
    seedSlope g v∈Set.Icc (1/4:ℝ) 1 := by
  have h := sum4bound v f
  have HH := mul_le_mul hg.2 h (abs_nonneg _) (by norm_num : (0:ℝ)≤1/128)
  rw [←abs_of_nonneg hg.1,←abs_mul] at HH
  unfold seedSlope
  constructor <;> linarith only [(abs_le.mp HH).1,(abs_le.mp HH).2]

lemma slope_lip {g K : ℝ} (v v' : Features) (hg : g∈Set.Icc (0:ℝ) (1/128)) (dk : 0≤K) (f : ∀ i,|v i-v' i|≤K) :
    |seedSlope g v-seedSlope g v'|≤K := by
  have h := sum4bound (fun i => v i-v' i) f
  rw [Finset.sum_sub_distrib] at h
  rw [show seedSlope g v-seedSlope g v'= -(4*g*((∑ i,v i)-(∑ i,v' i))) by unfold seedSlope;ring,abs_neg,abs_mul,abs_of_nonneg (by positivity [hg.1] : 0≤4*g)]
  exact (mul_le_mul_of_nonneg_left h (show 0≤4*g by positivity [hg.1])).trans (by nlinarith only [dk,mul_le_mul_of_nonneg_right hg.2 dk])

lemma bias_lip (t : ℕ) {h ν g g₀ A A' K : ℝ} (U U' : Bool→ℝ) (X X' v v' : Features)
    (hp : 1024≤h) (hg : 0<g) (gs : g≤1/128) (frame : g₀∈Set.Icc g (2*g)) (dK : 0≤K)
    (ax : |A-A'|≤K*axisScale h g t) (u : ∀ j,|U j-U' j|≤K*axisScale h g t)
    (x : ∀ i,|X i-X' i|≤K) (xb : ∀ i,|X' i|≤h/256) (f : ∀ i,|v i|≤1/6) (dv : ∀ i,|v i-v' i|≤K) :
    |seedBase h ν g g₀ A U X v-seedBase h ν g g₀ A' U' X' v'|≤slowUnit h g t*K := by
  let m := slowUnit h g t
  have hh : 0≤h := by linarith only [hp]
  have hm : h≤m := slowUnit_lower hh hg.le t
  have pos := hh.trans hm
  have ml := mul_nonneg pos dK
  have sg : m*g=axisScale h g t := slowUnit_mul h g t
  have gp := hg.trans_le frame.1
  have A₁ : |(A-A')/(8*g₀)|≤m*K/8 := by
    rw [abs_div,abs_of_pos (by positivity : 0<8*g₀),div_le_iff₀ (by positivity)]
    nlinarith only [ax,congrArg (fun x : ℝ => K*x) sg,mul_le_mul_of_nonneg_left frame.1 ml]
  have b₁ : |(∑ j,(U j-U' j))/(128*g)|≤m*K/64 := by
    have h₀ := Finset.abs_sum_le_sum_abs (fun j => U j-U' j) (Finset.univ)
    have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => u j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at h₁
    rw [abs_div,abs_of_pos (by positivity : 0<128*g),div_le_iff₀ (by positivity)]
    nlinarith only [h₀,h₁,congrArg (fun x : ℝ => K*x) sg]
  have c₁ := sum4bound (fun i => (8*g+2*v i)*X i-(8*g+2*v' i)*X' i) (a:=K+2*K*(h/256)) (fun i => by
    rw [show (8*g+2*v i)*X i-(8*g+2*v' i)*X' i=(8*g+2*v i)*(X i-X' i)+2*(v i-v' i)*X' i by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul (slotbox ⟨hg.le,gs⟩ (f i)) (x i) (abs_nonneg _) (by norm_num),
      mul_le_mul (dv i) (xb i) (abs_nonneg _) dK])
  have eq : seedBase h ν g g₀ A U X v-seedBase h ν g g₀ A' U' X' v'=
      (A-A')/(8*g₀)+(∑ j,(U j-U' j))/(128*g)+∑ i,((8*g+2*v i)*X i-(8*g+2*v' i)*X' i) := by
    unfold seedBase;rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib];ring
  rw [eq]
  apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))).trans
  change _≤m*K
  nlinarith only [dK,ml,A₁,b₁,c₁,mul_le_mul_of_nonneg_right hm dK,mul_le_mul_of_nonneg_right hp dK]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Seed

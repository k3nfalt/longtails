import LongTails.Proofs.SeparableLogisticRelayGeometry
import LongTails.Proofs.SeparableLogisticCenteredInverse
import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticRelayCuts

namespace LongTails.Proofs.SeparableLogisticMacroCharge

lemma inside {P Q b r : ℝ} (hQ : 0 ≤ Q) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hdec : Q+b*r ≤ P) (hamp : r ≤ 4*P) : Q^2+b*r^2/4 ≤ P^2 := by
  have hPQ : Q ≤ P := by linarith [mul_nonneg hb hr]
  have hP := hQ.trans hPQ
  have h₁ := mul_le_mul_of_nonneg_right hdec hP
  have h₂ := mul_le_mul_of_nonneg_right hamp (mul_nonneg hb hr)
  have h₃ := mul_le_mul_of_nonneg_right hPQ hQ
  nlinarith only [h₁,h₂,h₃]

lemma before_cut (P : ℕ → ℕ → ℝ) (r : ℕ → ℝ) {j m : ℕ} {C d : ℝ}
    (hC : 1 ≤ C) (hd : 0 ≤ d) (hr : ∀ t,0 ≤ r t) (hroot : ∀ i, j < i → P i 0 ≤ C)
    (hup : ∀ t < m,∀ i, j+t < i → P i (t+1) ≤ P i t+d*(1+r t))
    (hcap : ∀ t < m,r t ≤ 4*P (j+t) t) :
    ∀ t ≤ m,0<t → ∀ i,j+t ≤ i →
      P i t ≤ (C+d*(1+r 0))*(1+5*d)^(t-1) := by
  let bound (n : ℕ) := (C+d*(1+r 0))*(1+5*d)^n
  have hbase : 1 ≤ C+d*(1+r 0) := by
    linarith only [hC,mul_nonneg hd (by linarith [hr 0] : 0 ≤ 1+r 0)]
  have reach (n : ℕ) : n+1 ≤ m → ∀ i, j+(n+1) ≤ i → P i (n+1) ≤ bound n := by
    induction n with
    | zero =>
      intro hm i hi
      simpa [bound] using (hup 0 (by omega) i (by omega)).trans
        (add_le_add (hroot i (by omega)) le_rfl)
    | succ n ih =>
      intro hm i hi
      have hfront := ih (by omega) (j+(n+1)) le_rfl
      have hr' := (hcap (n+1) (by omega)).trans (mul_le_mul_of_nonneg_left hfront (by norm_num))
      have hB : 1 ≤ bound n := one_le_mul_of_one_le_of_one_le hbase (one_le_pow₀ (by linarith))
      calc
        P i (n+1+1) ≤ P i (n+1)+d*(1+r (n+1)) := hup _ (by omega) i (by omega)
        _ ≤ bound n+d*(bound n+4*bound n) :=
          add_le_add (ih (by omega) i (by omega)) (mul_le_mul_of_nonneg_left (add_le_add hB hr') hd)
        _ = bound (n+1) := by simp only [bound,pow_succ]; ring
  rintro (_|n) hm ht i hi
  · omega
  · exact reach n hm i hi

structure Moment where
  value : ℝ → ℝ
  nonneg : ∀ {x}, 0 ≤ x → 0 ≤ value x
  mono : ∀ {x y}, 0 ≤ x → x ≤ y → value x ≤ value y
  spend : ∀ {P Q b r}, 0 ≤ Q → 0 ≤ b → 0 ≤ r → Q+b*r ≤ P → r ≤ 4*P →
    value Q+b*value r/4 ≤ value P

noncomputable def square : Moment where
  value x := x^2
  nonneg _ := sq_nonneg _
  mono hx hxy := pow_le_pow_left₀ hx hxy 2
  spend := inside

lemma Moment.account (φ : Moment) (P : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (j m i : ℕ) {C d b : ℝ}
    (hC : 1 ≤ C) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hr : ∀ t,0 ≤ r t) (hp : ∀ t,0 ≤ P i t)
    (hroot : ∀ i, j < i → P i 0 ≤ C)
    (hup : ∀ t < m,∀ i, j+t < i → P i (t+1) ≤ P i t+d*(1+r t))
    (hcap : ∀ t < m,r t ≤ 4*P (j+t) t)
    (hdec : ∀ t < m,i ≤ j+t → P i (t+1)+(if i=j+t then b*r t else 0) ≤ P i t) :
    φ.value (P i m)+(∑ t ∈ Finset.range m,if i=j+t then b*φ.value (r t)/4 else 0) ≤ φ.value (P i 0)+
      (if j < i then φ.value ((C+d*(1+r 0))*(1+5*d)^(i-j)) else 0) := by
  let h := min m (i-j)
  have hhm : h ≤ m := Nat.min_le_left _ _
  let q := fun t : ℕ => if i=j+t then b*φ.value (r t)/4 else 0
  have he (t : ℕ) (ht : h ≤ t) (hm : t < m) : φ.value (P i (t+1))+q t ≤ φ.value (P i t) := by
    have hi : i ≤ j+t := by dsimp only [h] at ht; omega
    have hh := hdec t hm hi
    by_cases hit : i=j+t
    · rw [ite_eq_left hit] at hh; rw [show q t=b*φ.value (r t)/4 by simp [q,hit]]
      exact φ.spend (hp _) hb (hr t) hh (by simpa only [hit] using hcap t hm)
    · simp only [ite_eq_right hit,add_zero] at hh
      simpa [q,hit] using φ.mono (hp _) hh
  have zeroes : (∑ t ∈ Finset.range h,q t)=0 := Finset.sum_eq_zero (fun t ht => by
    have hlt := Finset.mem_range.mp ht
    have hhi : h ≤ i-j := Nat.min_le_right _ _
    exact ite_eq_right (by omega))
  have hseg : φ.value (P i m)+(∑ t ∈ Finset.range m,q t) ≤ φ.value (P i h) := by
    rw [← Finset.sum_range_add_sum_Ico q hhm,zeroes,zero_add]
    apply (le_sub_iff_add_le').mp
    calc
      ∑ t ∈ Finset.Ico h m,q t ≤ ∑ t ∈ Finset.Ico h m, (-(φ.value (P i (t+1))) - (-(φ.value (P i t)))) :=
        Finset.sum_le_sum fun t ht => by
          linarith only [he t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2]
      _ = _ := by rw [Finset.sum_Ico_sub (fun t => -(φ.value (P i t))) hhm]; ring
  change _+(∑ t ∈ Finset.range m,q t) ≤ _
  apply hseg.trans
  split
  next hij =>
    by_cases H : h=0
    · rw [H]; linarith only [φ.nonneg (show 0 ≤ (C+d*(1+r 0))*(1+5*d)^(i-j) by positivity [hr 0,hC])]
    · have hh := before_cut P r hC hd hr hroot hup hcap h hhm (by omega) i (by dsimp only [h]; omega)
      have hbase : 0 ≤ C+d*(1+r 0) := by linarith [mul_nonneg hd (by linarith [hr 0] : 0 ≤ 1+r 0)]
      have hpow := pow_le_pow_right₀ (show 1 ≤ 1+5*d by linarith) (show h-1 ≤ i-j by dsimp only [h]; omega)
      have hx := φ.mono (hp h) (hh.trans (mul_le_mul_of_nonneg_left hpow hbase))
      linarith only [hx,φ.nonneg (hp 0)]
  next hij => simp [h,Nat.sub_eq_zero_of_le (le_of_not_gt hij)]

lemma account (P : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (j m i : ℕ) {C d b : ℝ}
    (hC : 1 ≤ C) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hr : ∀ t,0 ≤ r t) (hp : ∀ t,0 ≤ P i t)
    (hroot : ∀ i, j < i → P i 0 ≤ C)
    (hup : ∀ t < m,∀ i, j+t < i → P i (t+1) ≤ P i t+d*(1+r t))
    (hcap : ∀ t < m,r t ≤ 4*P (j+t) t)
    (hdec : ∀ t < m,i ≤ j+t → P i (t+1)+(if i=j+t then b*r t else 0) ≤ P i t) :
    (P i m)^2+(∑ t ∈ Finset.range m,if i=j+t then b*(r t)^2/4 else 0) ≤ (P i 0)^2+
      (if j < i then ((C+d*(1+r 0))*(1+5*d)^(i-j))^2 else 0) :=
  square.account P r j m i hC hd hb hr hp hroot hup hcap hdec

end LongTails.Proofs.SeparableLogisticMacroCharge

namespace LongTails.Proofs.SeparableLogisticCutEnvelope

open LongTails.Proofs.SeparableLogisticPriority

variable {k : ℕ}

noncomputable def ceiling (B A : ℝ) (p l : Fin (k+1)) : ℝ := B*A^min l.val (p.val+1)

lemma propagate (C B d : ℝ) (w : Fin (k+1) → ℝ) (Y : Site k → ℝ)
    (P P' : Fin (k+1) → ℝ) (p a : Site k) (q : ℝ)
    (hC : 1 ≤ C) (hB : C ≤ B) (hd : 0 ≤ d)
    (hp : Pick w Y p a) (hP : ∀ l,P l ≤ ceiling B (1+5*d) p.1 l)
    (hreg : regular w Y a → ∀ l,a.1 < l → P l ≤ C)
    (hr : q ≤ 4*P a.1) (hup : ∀ l,a.1 < l → P' l ≤ P l+d*(1+q))
    (hdec : ∀ l,l ≤ a.1 → P' l ≤ P l) :
    ∀ l,P' l ≤ ceiling B (1+5*d) a.1 l := by
  have hBp : 0 ≤ B := by linarith
  have hA : 1 ≤ 1+5*d := by linarith
  have bound (l : Fin (k+1)) : P l ≤ B*(1+5*d)^l.val := (hP l).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (Nat.min_le_left _ _)) hBp)
  intro l
  by_cases h : l ≤ a.1
  · have hl : min l.val (a.1.val+1)=l.val := Nat.min_eq_left (by change l.val ≤ a.1.val at h; omega)
    simpa only [ceiling,hl] using (hdec l h).trans (bound l)
  · have ha := lt_of_not_ge h
    have hl : min l.val (a.1.val+1)=a.1.val+1 := Nat.min_eq_right ha
    let U := B*(1+5*d)^a.1.val
    have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le (hC.trans hB) (one_le_pow₀ hA)
    have hPbound : P l ≤ U := by
      cases hp with
      | ready hh _ =>
        have h₁ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := a.1.val) hA) hBp
        dsimp only [U]; linarith only [hreg hh l ha,hB,h₁]
      | relay hi _ =>
        have h₁ : min l.val (p.1.val+1)=a.1.val := by change a.1.val < l.val at ha; omega
        simpa only [ceiling,h₁,U] using hP l
    have hq : q ≤ 4*U := hr.trans (mul_le_mul_of_nonneg_left (bound _) (by norm_num))
    rw [ceiling,hl,pow_succ,← mul_assoc]
    change P' l ≤ U*(1+5*d)
    nlinarith only [hPbound,hup l ha,mul_le_mul_of_nonneg_left hq hd,mul_le_mul_of_nonneg_left hu hd]

lemma capacity {M τ h B d : ℝ} (j : ℕ) (hh : 0 < h) (ht : 0 ≤ τ)
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hd' : 1+5*d ≤ 2)
    (hsmall : 256*B*τ ≤ M) :
    4*(B*(1+5*d)^j)*(h*τ*(1/8:ℝ)^j) ≤ (h*M/(j+1:ℝ)^2)/2 := by
  have ha : 0 ≤ 1+5*d := by linarith
  have hn : (j:ℝ)+1 ≤ (2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ,pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := j)]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+1) hn 2
  have z : (1+5*d)^j*(1/8:ℝ)^j*((j:ℝ)+1)^2 ≤ 1 := calc
    _ ≤ (2:ℝ)^j*(1/8:ℝ)^j*(2^j)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hd' j) (by positivity)) hsq (by positivity) (by positivity)
    _ = 1 := by rw [← pow_mul,show j*2=2*j by omega,pow_mul,← mul_pow,← mul_pow]; norm_num
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left z (mul_nonneg (mul_nonneg hh.le ht) hB),
    mul_le_mul_of_nonneg_left hsmall hh.le,mul_nonneg (mul_nonneg hh.le ht) hB]

end LongTails.Proofs.SeparableLogisticCutEnvelope

namespace LongTails.Proofs.SeparableLogisticFiniteTrace

lemma stopping {X : Type*} (active : X → Prop) (step : X → X → Prop) (E : X → ℝ)
    (d : ℝ) (hd : 0 < d) (hn : ∀ x,0 ≤ E x)
    (advance : ∀ x,active x → ∃ y,step x y ∧ E y+d ≤ E x) (x : X) :
    ∃ T : ℕ,∃ path : ℕ → X,path 0=x ∧ ¬active (path T) ∧
      (∀ t < T,active (path t) ∧ step (path t) (path (t+1))) ∧ (T:ℝ)*d ≤ E x := by
  classical
  let next (x : X) := if h : active x then (advance x h).choose else x
  let path (n : ℕ) := next^[n] x
  have hz : path 0=x := rfl
  have hnext (t : ℕ) : path (t+1)=next (path t) := Function.iterate_succ_apply' ..
  have he (t : ℕ) (ha : active (path t)) :
      step (path t) (path (t+1)) ∧ E (path (t+1))+d ≤ E (path t) := by
    rw [hnext,show next (path t)=(advance _ ha).choose by simp [next,ha]]
    exact (advance _ ha).choose_spec
  have bound (N : ℕ) (ha : ∀ t < N,active (path t)) : E (path N)+(N:ℝ)*d ≤ E x := by
    induction N with
    | zero => simp [hz]
    | succ n ih =>
      have h₁ := ih fun t ht => ha t (by omega)
      have h₂ := (he n (ha n (by omega))).2
      rw [Nat.cast_succ]; linarith only [h₁,h₂]
  have ex : ∃ T,¬active (path T) := by
    by_contra! h
    obtain ⟨n,hn'⟩ := exists_nat_gt (E x/d)
    have hh := (div_lt_iff₀ hd).mp hn'
    linarith only [hh,bound n (fun t _ => h t),hn (path n)]
  let T := Nat.find ex
  have hpre (t : ℕ) (ht : t < T) : active (path t) := by simpa using Nat.find_min ex ht
  exact ⟨T,path,hz,Nat.find_spec ex,fun t ht => ⟨hpre t ht,(he t (hpre t ht)).1⟩,
    by linarith only [bound T hpre,hn (path T)]⟩

lemma telescope {ι : Type*} [Fintype ι] (E : ℕ → ℝ) (q : ℕ → ι → ℝ) (s : ℝ) (T : ℕ)
    (h : ∀ t < T,E (t+1)=E t-s*∑ i,q t i) :
    E 0-E T=s*∑ i,∑ t ∈ Finset.range T,q t i := by
  rw [Finset.sum_comm,Finset.mul_sum]
  have hh := Finset.sum_congr (s₁ := Finset.range T) rfl
    (fun t ht => show s*∑ i,q t i=E t-E (t+1) by linarith only [h t (Finset.mem_range.mp ht)])
  rw [hh,Finset.sum_range_sub']

end LongTails.Proofs.SeparableLogisticFiniteTrace

namespace LongTails.Proofs.SeparableLogisticControlledTrace

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticWarmTransition
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticCutEnvelope
open LongTails.Proofs.SeparableLogisticCenteredStep
open LongTails.Proofs.SeparableLogisticGeometricSites

variable {k : ℕ}

structure Model (k : ℕ) extends Frame k where
  m : Site k → ℝ
  positive : ∀ i,0 < m i
  B : ℝ
  sizeBound : 96 ≤ B
  capacity : ∀ l : Fin (k+1),4*(B*(1+5*(96*b))^l.val)*size M l ≤ m (l,false)/2
  pairs : ∀ l : Fin (k+1),m (l,true)=m (l,false)

noncomputable abbrev Model.env (F : Model k) : Environment k :=
  environment F.π F.m F.hb F.small (by linarith [F.hM]) F.floor F.scale F.hs.le F.positive F.hp F.ratio F.intrinsic

structure Node (F : Model k) where
  Y : Site k → ℝ
  p : Site k
  r : ℝ
  state : State F.env Y p r
  control : ∀ l,potential F.π F.w Y l ≤ ceiling F.B (1+5*(96*F.b)) p.1 l

noncomputable def mass (F : Model k) (x : Node F) (i : Site k) :=
  F.m i*Real.sigmoid (-(offset (F.m i) (F.w i.1)+x.Y i))

noncomputable def energy (F : Model k) (x : Node F) := ∑ i : Site k,F.π i.1*x.Y i

structure Move (F : Model k) (x y : Node F) : Prop where
  chosen : Pick F.w x.Y x.p y.p
  lower : x.Y y.p/2 ≤ mass F y y.p
  upper : mass F y y.p ≤ 2*x.Y y.p
  cold : ∀ i ≠ y.p,mass F y i ≤ 1/(F.w i.1)^8
  update : y.Y=reverseStep F.K x.Y (mass F y)
  drift : ∀ i,i ≠ y.p → i ≠ x.p → x.Y i+SeparableLogisticWarmTransition.drift F.env i ≤ y.Y i

lemma amplitude_cap (F : Model k) (x : Node F) (a : Site k) : 2*x.Y a ≤ F.m a/2 := by
  let P := potential F.π F.w x.Y
  have hscale : 1 ≤ 1+5*(96*F.b) := by linarith [F.hb]
  have hBp : 0 ≤ F.B := by linarith [F.sizeBound]
  have hpeak := terminal_cap F.env x.state F.π (fun i => (F.hp i).le) a
  have hpoint : x.Y a ≤ 2*P a.1*F.w a.1 := by
    dsimp only [P,potential]
    rw [show 2*((∑ i ∈ tail a.1,F.π i.1*x.Y i)/(F.π a.1*F.w a.1))*F.w a.1=
      (2*∑ i ∈ tail a.1,F.π i.1*x.Y i)/F.π a.1 by field_simp [(F.wp _).ne',(F.hp _).ne']]
    rw [le_div_iff₀ (F.hp a.1)]
    simpa only [mul_comm (x.Y a)] using hpeak.1
  have hbig : P a.1 ≤ F.B*(1+5*(96*F.b))^a.1.val := (x.control a.1).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hscale (Nat.min_le_left _ _)) hBp)
  have hc := F.capacity a.1
  have hma : F.m (a.1,false)=F.m a := by obtain ⟨l,z⟩ := a; cases z <;> simp [F.pairs]
  rw [hma] at hc
  nlinarith only [hpoint,hc,mul_le_mul_of_nonneg_right hbig (F.wp a.1).le]

lemma enabled (F : Model k) (x : Node F) (busy : ∃ i,eligible F.w x.Y i) :
    ∃ y : Node F,Move F x y ∧ energy F y+F.s*(F.b*F.M/8) ≤ energy F x := by
  obtain ⟨a,h⟩ := select F.w x.Y x.p busy
  let P := potential F.π F.w x.Y
  have hpeak := terminal_cap F.env x.state F.π (fun i => (F.hp i).le) a
  have hpoint : x.Y a ≤ 2*P a.1*F.w a.1 := by
    dsimp only [P,potential]
    rw [show 2*((∑ i ∈ tail a.1,F.π i.1*x.Y i)/(F.π a.1*F.w a.1))*F.w a.1=
      (2*∑ i ∈ tail a.1,F.π i.1*x.Y i)/F.π a.1 by field_simp [(F.wp _).ne',(F.hp _).ne']]
    rw [le_div_iff₀ (F.hp a.1)]
    simpa only [mul_comm (x.Y a)] using hpeak.1
  have hcap := amplitude_cap F x a
  obtain ⟨q,hl,hu,hn,hq,hs,hd⟩ := advance_state F.env x.state h hcap
  change ∀ i,q i=F.m i*Real.sigmoid (-(offset (F.m i) (F.w i.1)+reverseStep F.K x.Y q i)) at hq
  have hq' (i : Site k) : 0 ≤ q i := by rw [hq i]; exact mul_nonneg (F.positive i).le (Real.sigmoid_pos _).le
  have hqn (i : Site k) (hi : i ≠ a) : q i ≤ 1/(F.w i.1)^8 := (hn i hi).2
  have hmin : F.b*F.w a.1/8 ≤ q a := by
    have hh : F.b*F.w a.1/4 ≤ x.Y a := amplitude F.env x.state h
    linarith only [hh,hl]
  have hctrl := propagate 96 F.B (96*F.b) F.w x.Y P (potential F.π F.w (reverseStep F.K x.Y q))
    x.p a (q a/F.w a.1) (by norm_num) F.sizeBound (by linarith [F.hb]) h x.control (by
      intro hr l hall
      have hh := (regular_cap l F.π F.w x.Y a hr hall (fun i => (F.hp i).le)).trans
        (weight_total l (by linarith [F.hM]) F.π (fun i => (F.hp i).le) F.ratio)
      change _/(F.π l*F.w l) ≤ 96
      rw [div_le_iff₀ (mul_pos (F.hp _) (F.wp _))]
      simpa only [mul_assoc] using hh) (by
      rw [div_le_iff₀ (F.wp _)]; linarith only [hu,hpoint])
    (fun l hlt => export_outside F.toFrame q x.Y a l hlt hq' hqn)
    (fun l hle => nonincrease F.toFrame q x.Y a l hle hq' hqn hmin)
  let y : Node F := ⟨reverseStep F.K x.Y q,a,q a,hs,hctrl⟩
  have hmass : mass F y=q := funext fun i => (hq i).symm
  refine ⟨y,⟨h,by rwa [hmass],by rwa [hmass],?_,by rw [hmass],hd⟩,?_⟩
  · rw [hmass]; exact hqn
  · have hsum := Finset.single_le_sum (s := Finset.univ) (fun i _ => hq' i) (Finset.mem_univ a)
    have hM := mul_le_mul_of_nonneg_left (minimum_size (M := F.M) (by linarith [F.hM]) a.1) F.hb.le
    have hgood : F.b*F.M/8 ≤ ∑ i,q i := by linarith only [hM,hmin,hsum]
    change (∑ i : Site k,F.π i.1*(x.Y i-q i+SeparableLogisticGramInverse.off F.K q i))+_ ≤ _
    rw [SeparableLogisticTailFlux.full F.K (fun i => F.π i.1) q x.Y (SeparableLogisticLevelGram.diagonal F.π F.s F.b) F.bal]
    dsimp only [energy]; linarith only [mul_le_mul_of_nonneg_left hgood F.hs.le]

lemma run (F : Model k) (x : Node F) :
    ∃ T : ℕ,∃ path : ℕ → Node F,path 0=x ∧ ¬(∃ i,eligible F.w (path T).Y i) ∧
      (∀ t < T,(∃ i,eligible F.w (path t).Y i) ∧ Move F (path t) (path (t+1))) ∧
      (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ energy F x := by
  apply SeparableLogisticFiniteTrace.stopping _ (Move F) (energy F) _ (by positivity [F.hs,F.hb,F.hM]) _ (enabled F) x
  intro v
  have hh := (terminal_cap F.env v.state F.π (fun i => (F.hp i).le) (0,false)).2
  simpa only [zero_tail,energy] using hh

end LongTails.Proofs.SeparableLogisticControlledTrace

namespace LongTails.Proofs.SeparableLogisticInitialCharge

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticCutEnvelope
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticGeometricSites

variable {k : ℕ}

abbrev root (k : ℕ) : Site k := (0,true)
abbrev previous (k : ℕ) : Site k := (0,false)

noncomputable def start (F : Model k) (D : ℝ) (i : Site k) :=
  F.b*F.w i.1/2+if i=root k then D else 0

lemma smallKernel (F : Model k) (i j : Site k) : F.K i j ≤ 3 := by
  by_cases hij : j=i
  · subst j; rw [Frame.K,SeparableLogisticLevelGram.diagonal]; norm_num
  · apply le_trans _ (F.env.sum i)
    exact Finset.single_le_sum (s := Finset.univ.erase i) (f := F.K i) (fun l _ => F.nonneg i l)
      (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ j⟩)

lemma tail_value (F : Model k) (D : ℝ) (l : Fin (k+1)) :
    (∑ i ∈ tail l,F.π i.1*start F D i)=
      (F.b/2)*(∑ i ∈ tail l,F.π i.1*F.w i.1)+(if l=0 then F.π 0*D else 0) := by
  simp only [start,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
  rw [Finset.mul_sum,Finset.sum_ite_eq']
  have h : root k ∈ tail l ↔ l=0 := by rw [mem]; exact ⟨fun hh => le_antisymm hh (Fin.zero_le _),fun hh => hh ▸ le_rfl⟩
  simp only [h]
  congr 1
  apply Finset.sum_congr rfl; intro i _; ring

noncomputable def initial (F : Model k) (D : ℝ) (hD : 0 ≤ D) (hB : 96+D/F.w 0 ≤ F.B) : Node F := by
  have hwp (i : Site k) : 0 < F.w i.1 := F.wp _
  have hwarm (i : Site k) : F.b*F.w i.1/2 ≤ start F D i := by
    unfold start; split <;> linarith
  have hsize (i : Site k) : 2^20 ≤ F.b^2*F.w i.1 := F.env.room _
  have hb (i : Site k) : F.b^2*F.w i.1 ≤ F.b*F.w i.1 := by
    have h₁ := mul_le_mul_of_nonneg_right (show F.b ≤ 1 by linarith [F.small]) (mul_nonneg F.hb.le (hwp i).le)
    nlinarith only [h₁]
  refine ⟨start F D,previous k,16,⟨by norm_num,?_,?_,?_,?_,?_⟩,?_⟩
  · change -(16/(8*F.w 0))-1 ≤ start F D (previous k)
    linarith only [hwarm (previous k),mul_nonneg F.hb.le (F.wp 0).le,div_nonneg (by norm_num : (0:ℝ) ≤ 16) (by linarith [F.wp 0] : 0 ≤ 8*F.w 0)]
  · change start F D (previous k) < F.w 0
    simp only [start,previous,root,Prod.mk.injEq,Bool.false_eq_true,and_false,ite_false,add_zero]
    nlinarith only [F.wp 0,mul_le_mul_of_nonneg_right (show F.b ≤ 1 by linarith [F.small]) (F.wp 0).le]
  · intro i _
    change F.b^2/4096*F.w i.1 ≤ start F D i
    nlinarith only [hwarm i,hb i,hsize i]
  · intro i _
    change F.K i (previous k)*16/2 ≤ start F D i
    nlinarith only [smallKernel F i (previous k),hwarm i,hb i,hsize i]
  · intro i _
    change F.b*F.w i.1/4 ≤ start F D i
    linarith only [hwarm i,mul_nonneg F.hb.le (F.wp i.1).le]
  · intro l
    have hwt := weight_total (M := F.M) l (by linarith [F.hM]) F.π (fun j => (F.hp j).le) F.ratio
    change (∑ i ∈ tail l,F.π i.1*F.w i.1) ≤ 96*F.π l*F.w l at hwt
    have hP : potential F.π F.w (start F D) l ≤ F.B := by
      rw [potential,tail_value,div_le_iff₀ (mul_pos (F.hp l) (F.wp l))]
      have hh := mul_le_mul_of_nonneg_left hwt (show 0 ≤ F.b/2 by linarith [F.hb])
      have h₁ := mul_le_mul_of_nonneg_right (show F.b/2 ≤ 1 by linarith [F.small]) (mul_nonneg (F.hp l).le (F.wp l).le)
      by_cases hl : l=0
      · subst l; rw [ite_eq_left rfl]
        have h₂ := (div_le_iff₀ (F.wp 0)).mp (show D/F.w 0 ≤ F.B-96 by linarith)
        nlinarith only [hh,h₁,mul_le_mul_of_nonneg_left h₂ (F.hp 0).le]
      · rw [ite_eq_right hl,add_zero]
        nlinarith only [hh,h₁,mul_le_mul_of_nonneg_right F.sizeBound (mul_nonneg (F.hp l).le (F.wp l).le)]
    apply hP.trans
    exact le_mul_of_one_le_right (by linarith [F.sizeBound]) (one_le_pow₀ (by linarith [F.hb]))

lemma first_regular (F : Model k) (D : ℝ) (a : Site k) (h : Pick F.w (start F D) (previous k) a) :
    regular F.w (start F D) a := by
  cases h with
  | ready hr _ => exact hr
  | relay hdepth hh =>
    obtain ⟨i,hi,hi'⟩ := hh
    have hne : i ≠ root k := fun he => by subst i; change a.1.val < 0 at hi'; omega
    change F.w i.1 ≤ start F D i at hi
    rw [start,ite_eq_right hne,add_zero] at hi
    nlinarith only [hi,F.wp i.1,mul_le_mul_of_nonneg_right (show F.b ≤ 1 by linarith [F.small]) (F.wp i.1).le]

end LongTails.Proofs.SeparableLogisticInitialCharge

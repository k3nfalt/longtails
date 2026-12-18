import LongTails.Proofs.SeparableLogisticAttenuatedDuration

namespace LongTails.Proofs.SeparableLogisticFractionalPower

noncomputable def mom (x : ℝ) := x*Real.sqrt x

lemma nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mom x := mul_nonneg hx (Real.sqrt_nonneg x)
lemma mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : mom x ≤ mom y :=
  mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x) (hx.trans h)
lemma weighted {x : ℝ} (y : ℝ) (hx : 0 ≤ x) : mom (x*y)=mom x*mom y := by
  dsimp only [mom]; rw [Real.sqrt_mul hx]; ring
lemma nth {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : mom (x^k)=(mom x)^k := by
  induction k with
  | zero => simp [mom]
  | succ k ih => rw [pow_succ,weighted x (pow_nonneg hx k),ih,pow_succ]
lemma add_one {x : ℝ} (hx : 0 ≤ x) : mom (1+x) ≤ 2*(1+mom x) := by
  have hs := Real.sqrt_nonneg x
  have hq := Real.sq_sqrt hx
  have hr : Real.sqrt (1+x) ≤ 1+Real.sqrt x :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hs,hq])
  have hu := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 1+x)
  dsimp only [mom]
  nlinarith only [hu,hq,mul_nonneg (sq_nonneg (Real.sqrt x-1)) (by linarith : 0 ≤ Real.sqrt x+1)]

lemma inside {P Q b r : ℝ} (hQ : 0 ≤ Q) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hdec : Q+b*r ≤ P) (hamp : r ≤ 4*P) : mom Q+b*mom r/4 ≤ mom P := by
  have hbr := mul_nonneg hb hr
  have hPQ : Q ≤ P := by linarith only [hdec,hbr]
  have h₁ := mul_le_mul_of_nonneg_right hdec (Real.sqrt_nonneg P)
  have h₂ : Real.sqrt r ≤ 2*Real.sqrt P := (Real.sqrt_le_left (by positivity)).mpr (by
    rw [mul_pow,Real.sq_sqrt (hQ.trans hPQ)]; linarith only [hamp])
  have h₃ := mul_le_mul_of_nonneg_left h₂ hbr
  have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPQ) hQ
  dsimp only [mom]
  nlinarith only [h₁,h₃,h₄,mul_nonneg hbr (Real.sqrt_nonneg r)]

lemma truncate {r θ K : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hK : 0 < K) (big : K ≤ Real.sqrt θ) :
    r ≤ θ+mom r/K := by
  by_cases h : r ≤ θ
  · linarith only [h,div_nonneg (nonneg hr) hK.le]
  · have z := mul_le_mul_of_nonneg_left (big.trans (Real.sqrt_le_sqrt (le_of_not_ge h))) hr
    have : r ≤ mom r/K := (le_div_iff₀ hK).mpr z
    linarith only [this,hθ]

end LongTails.Proofs.SeparableLogisticFractionalPower

namespace LongTails.Proofs.SeparableLogisticFractionalMacro

open LongTails.Proofs.SeparableLogisticFractionalPower
open LongTails.Proofs.SeparableLogisticMacroCharge (Moment)

private noncomputable def fractional : Moment where
  value := mom
  nonneg := SeparableLogisticFractionalPower.nonneg
  mono := SeparableLogisticFractionalPower.mono
  spend := SeparableLogisticFractionalPower.inside

lemma charge (P : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (level : ℕ → ℕ) (root : ℕ → Prop)
    [DecidablePred root] (T i : ℕ) (C d b : ℝ) (hC : 1 ≤ C) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hstart : 0 < T → root 0) (hrelay : ∀ t,t+1 < T → ¬root (t+1) → level (t+1)=level t+1)
    (hr : ∀ t,0 ≤ r t) (hp : ∀ t,0 ≤ P i t)
    (hroot : ∀ t < T,root t → ∀ l,level t < l → P l t ≤ C)
    (hup : ∀ t < T,∀ l, level t < l → P l (t+1) ≤ P l t+d*(1+r t))
    (hcap : ∀ t < T,r t ≤ 4*P (level t) t)
    (hdec : ∀ t < T,i ≤ level t → P i (t+1)+(if i=level t then b*r t else 0) ≤ P i t) :
    mom (P i T)+(∑ t ∈ Finset.range T,if i=level t then b*mom (r t)/4 else 0) ≤
      mom (P i 0)+∑ t ∈ Finset.range T,if root t ∧ level t < i then
        mom ((C+d*(1+r t))*(1+5*d)^(i-level t)) else 0 :=
  SeparableLogisticMacroPartition.charge_moment fractional P r level root T i C d b hC hd hb
    hstart hrelay hr hp hroot hup hcap hdec

end LongTails.Proofs.SeparableLogisticFractionalMacro

namespace LongTails.Proofs.SeparableLogisticFractionalTrace

open LongTails.Proofs.SeparableLogisticFractionalPower
open LongTails.Proofs.SeparableLogisticTraceMoments

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticGeometricSites

variable {k : ℕ}

lemma charge (F : Model k) (x : ℕ → Node F) (T : ℕ) (l : Fin (k+1)) (hl : 0 < l.val)
    (hstart : 0 < T → root F x 0) (hm : ∀ t < T,Move F (x t) (x (t+1))) :
    letI : DecidablePred (root F x) := Classical.decPred _
    (∑ t ∈ Finset.range T,if l=(active x t).1 then F.b/128*mom (load F x t)/4 else 0) ≤
      mom (potential F.π F.w (x 0).Y l)+∑ t ∈ Finset.range T,if root F x t ∧ (active x t).1 < l then
        mom ((96+96*F.b*(1+load F x t))*(1+5*(96*F.b))^(l.val-(active x t).1.val)) else 0 := by
  classical
  let L := fun t => (active x t).1.val
  let P := extended F x
  have hP (j : Fin (k+1)) (t : ℕ) : P j.val t=potential F.π F.w (x t).Y j := by simp [P,extended,j.isLt]
  have hpos (t : ℕ) : 0 ≤ P l.val t := by
    rw [hP,potential]
    exact div_nonneg (terminal_cap F.env (x t).state F.π (fun i => (F.hp i).le) (l,false)).2
      (mul_nonneg (F.hp l).le (F.wp l).le)
  have hload (t : ℕ) : 0 ≤ load F x t := div_nonneg (mass_pos F _ _).le (F.wp _).le
  have hs := SeparableLogisticFractionalMacro.charge P (load F x) L (root F x) T l.val 96 (96*F.b)
    (F.b/128) (by norm_num) (by linarith [F.hb]) (by linarith [F.hb]) hstart (by
      intro t ht hn
      cases (hm (t+1) ht).chosen with
      | ready hr _ => exact False.elim (hn hr)
      | relay hh _ => exact hh) hload hpos (by
      intro t ht hr j hj
      by_cases hj' : j < k+1
      · let u : Fin (k+1) := ⟨j,hj'⟩
        change P u.val t ≤ _; rw [hP,potential,div_le_iff₀ (mul_pos (F.hp u) (F.wp u))]
        have hh := (regular_cap u F.π F.w (x t).Y (active x t) hr hj (fun i => (F.hp i).le)).trans
          (weight_total u (by linarith [F.hM]) F.π (fun i => (F.hp i).le) F.ratio)
        simpa only [mul_assoc] using hh
      · simp [P,extended,hj']) (by
      intro t ht j hlt
      by_cases hj : j < k+1
      · let u : Fin (k+1) := ⟨j,hj⟩
        change P u.val (t+1) ≤ P u.val t+_
        rw [hP,hP,(hm t ht).update]
        exact export_outside F.toFrame _ _ (active x t) u hlt (fun i => (mass_pos F _ i).le) (hm t ht).cold
      · simp only [P,extended,dite_eq_right hj,zero_add]
        exact mul_nonneg (by linarith [F.hb]) (by linarith [hload t])) (by
      intro t ht
      let a := active x t
      change mass F _ a/F.w a.1 ≤ 4*P a.1.val t
      rw [hP,potential,mul_div_assoc',div_le_div_iff₀ (F.wp a.1) (mul_pos (F.hp a.1) (F.wp a.1))]
      have hh := (terminal_cap F.env (x t).state F.π (fun i => (F.hp i).le) a).1
      have ha : mass F _ a ≤ 2*(x t).Y a := (hm t ht).upper
      have hn := mul_le_mul_of_nonneg_left ha (F.hp a.1).le
      nlinarith only [mul_le_mul_of_nonneg_right hh (F.wp a.1).le,mul_le_mul_of_nonneg_right hn (F.wp a.1).le]) (by
      intro t ht hlt
      let a := active x t
      have m := hm t ht
      have hmin : F.b*F.w a.1/8 ≤ mass F (x (t+1)) a := by
        have hh : F.b*F.w a.1/4 ≤ (x t).Y a := amplitude F.env (x t).state m.chosen
        linarith only [hh,m.lower]
      rw [hP,hP,m.update]
      have hd := export_inside F.toFrame (mass F (x (t+1))) (x t).Y a l hlt hl
        (fun i => (mass_pos F _ i).le) m.cold hmin
      simpa only [load,Fin.val_inj,L,a] using hd)
  have hsum : (∑ t ∈ Finset.range T,if l=(active x t).1 then F.b/128*mom (load F x t)/4 else 0)=
      ∑ t ∈ Finset.range T,if l.val=L t then F.b/128*mom (load F x t)/4 else 0 := by
    dsimp only [L]; simp only [Fin.val_inj]
  rw [hsum]
  have hle := (le_add_of_nonneg_left (nonneg (hpos T))).trans hs
  simpa only [hP,L,Fin.lt_def] using hle

end LongTails.Proofs.SeparableLogisticFractionalTrace

namespace LongTails.Proofs.SeparableLogisticLevelSum

open SeparableLogisticPriority SeparableLogisticControlledTrace SeparableLogisticCutEvolution
open SeparableLogisticWarmState SeparableLogisticLevelCut
open SeparableLogisticTraceMoments SeparableLogisticLevelOccupancy SeparableLogisticChainMass
open SeparableLogisticGeometricSites SeparableLogisticInitialCharge SeparableLogisticFractionalPower

variable {k : ℕ}

lemma tail_sum (l n : ℕ) :
    (∑ i ∈ Finset.range n,if l < i then (2/3:ℝ)^(i-l) else 0)=
      if l < n then 2-2*(2/3:ℝ)^(n-1-l) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    rcases lt_trichotomy l n with h|h|h
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (by omega),show n+1-1-l=n-1-l+1 by omega,
        show n-l=n-1-l+1 by omega,pow_succ]
      ring
    · subst h; simp
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),add_zero]

lemma half_sum (n : ℕ) : (∑ i ∈ Finset.range n,(1/2:ℝ)^i) ≤ 2 := by
  have h := geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1) n
  rw [h,div_le_iff_of_neg (by norm_num)]
  linarith only [show 0 ≤ (1/2:ℝ)^n by positivity]

lemma charge {b r : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hr : 1/2 ≤ r) :
    mom (96+96*b*(1+r)) ≤ 2^13*(2*r+mom b*mom r) := by
  have hr₀ : 0 ≤ r := by linarith
  have hh : 96+96*b*(1+r) ≤ 192*(1+b*r) := by nlinarith only [hb',mul_nonneg hb.le hr₀]
  have h₁ := mono (by positivity) hh
  rw [weighted _ (by norm_num)] at h₁
  have h₂ := add_one (mul_nonneg hb.le hr₀)
  rw [weighted _ hb.le] at h₂
  have c : mom 192 ≤ 2^12 := by
    have : Real.sqrt 192 ≤ 14 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    dsimp only [mom]; linarith only [this]
  have h₃ := mul_le_mul c h₂ (nonneg (by positivity)) (by positivity)
  linarith only [h₁,h₃,hr]

lemma leaf (F : Model k) (x : ℕ → Node F) (T : ℕ) {N : ℝ} (total_eq : (∑ i,total F x T i)=N)
    (hN : F.w 0 ≤ N) (hb : F.b ≤ 1/2^48) (hB : Real.sqrt F.B ≤ 2^11*4^k)
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (hstart : 0 < T → root F x 0)
    (hinit : ∀ j : Fin (k+1),0 < j.val → potential F.π F.w (x 0).Y j ≤ 96) :
    (∑ t ∈ hits x T (Fin.last k),mom (load F x t)) ≤ 2^26/F.b*(N/F.M) := by
  classical
  let l := fun t => (active x t).1.val
  let r := load F x
  let v := fun t => (1/2:ℝ)^l t
  let c := F.b/512
  let A := 1+5*(96*F.b)
  let U := (1/2:ℝ)^k*(N/F.M)
  let S := ∑ t ∈ Finset.range T,v t*mom (r t)
  have hM : 0 < F.M := by linarith [F.hM]
  have hb₀ := F.hb
  have hc : 0 < c := by positivity
  have hN₀ : 0 ≤ N := (F.wp 0).le.trans hN
  have hv (t) : 0 < v t := by positivity
  have hr (t) : 0 ≤ r t := div_nonneg (mass_pos F _ _).le (F.wp _).le
  have hl (t) : l t ≤ k := Nat.le_of_lt_succ (active x t).1.isLt
  have hA : 1 ≤ A := by dsimp only [A]; linarith
  have momA : mom A ≤ 4/3 := by
    have h : A ≤ 101/100 := by dsimp only [A]; norm_num at hb ⊢; linarith
    have hs : Real.sqrt A ≤ A := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith only [hA])
    dsimp only [mom]; nlinarith only [h,hs,hA]
  have big : 1 ≤ U := by
    have h : F.M*8^k ≤ N := by simpa [Frame.w,size] using hN
    have p : (1/2:ℝ)^k*8^k=4^k := by rw [← mul_pow]; norm_num
    have q : (8:ℝ)^k ≤ N/F.M := by rw [le_div_iff₀ hM]; linarith only [h]
    calc
      _ ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
      _ = (1/2:ℝ)^k*8^k := p.symm
      _ ≤ U := mul_le_mul_of_nonneg_left q (by positivity)
  have mass_sum : (∑ t ∈ Finset.range T,mass F (x (t+1)) (active x t)) ≤ N := by
    rw [← total_eq]
    unfold SeparableLogisticChainMass.total
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun t _ => Finset.single_le_sum
      (fun i _ => (mass_pos F (x (t+1)) i).le) (Finset.mem_univ (active x t))
  have hw (t) : F.w (active x t).1=F.M*8^(k-l t) := rfl
  have first : (∑ t ∈ Finset.range T,v t*r t) ≤ U := by
    have point (t) : v t*r t ≤ (1/2:ℝ)^k/F.M*mass F (x (t+1)) (active x t) := by
      have hp := mass_pos F (x (t+1)) (active x t)
      have e : v t=(1/2:ℝ)^k*2^(k-l t) := by
        dsimp only [v]
        have : (1/2:ℝ)^k=(1/2:ℝ)^l t*(1/2:ℝ)^(k-l t) := by rw [← pow_add,Nat.add_sub_of_le (hl t)]
        rw [this,mul_assoc,← mul_pow]; norm_num
      have q : (2:ℝ)^(k-l t) ≤ 8^(k-l t) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      change v t*(mass F (x (t+1)) (active x t)/F.w (active x t).1) ≤ _
      rw [hw,e,mul_div_assoc',div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hM]
      nlinarith only [mul_le_mul_of_nonneg_left q
        (show 0 ≤ (1/2:ℝ)^k*mass F (x (t+1)) (active x t)*F.M by positivity)]
    have h := Finset.sum_le_sum (s := Finset.range T) fun t _ => point t
    rw [← Finset.mul_sum] at h
    apply h.trans
    calc
      _ ≤ (1/2:ℝ)^k/F.M*N := mul_le_mul_of_nonneg_left mass_sum (by positivity)
      _ = U := by dsimp only [U]; ring
  have top : (∑ t ∈ Finset.range T,if l t=0 then mom (r t) else 0) ≤ 2^12*U := by
    have hB₀ : 0 ≤ F.B := by linarith [F.sizeBound]
    have point (t) (ht : t ∈ Finset.range T) : (if l t=0 then mom (r t) else 0) ≤
        2*Real.sqrt F.B/(F.M*8^k)*mass F (x (t+1)) (active x t) := by
      have hp := mass_pos F (x (t+1)) (active x t)
      split_ifs with h
      · have active_zero : (active x t).1=0 := Fin.ext h
        have cap := (x t).control 0
        change potential F.π F.w (x t).Y 0 ≤ F.B*(1+5*(96*F.b))^min 0 ((x t).p.1.val+1) at cap
        simp only [Nat.zero_min,pow_zero,mul_one] at cap
        have hs := SeparableLogisticLeafMoment.root_score F x t 0 active_zero (hm t (Finset.mem_range.mp ht))
        have root : Real.sqrt (r t) ≤ 2*Real.sqrt F.B := (Real.sqrt_le_left (by positivity)).mpr (by
          rw [mul_pow,Real.sq_sqrt hB₀]; change r t ≤ _ at hs; linarith only [hs,cap])
        apply (mul_le_mul_of_nonneg_left root (hr t)).trans_eq
        change mass F (x (t+1)) (active x t)/F.w (active x t).1*_=_
        rw [hw,h,Nat.sub_zero]; ring
      · positivity
    have h := Finset.sum_le_sum point
    rw [← Finset.mul_sum] at h
    apply h.trans
    calc
      _ ≤ 2*(2^11*4^k)/(F.M*8^k)*N := mul_le_mul (by gcongr) mass_sum
        (Finset.sum_nonneg fun t _ => (mass_pos F _ _).le) (by positivity)
      _ = 2^12*U := by
        have e : (4:ℝ)^k=(1/2:ℝ)^k*8^k := by rw [← mul_pow]; norm_num
        dsimp only [U]; rw [e]; field_simp
  let fee := fun (t i : ℕ) => if root F x t ∧ l t < i then mom ((96+96*F.b*(1+r t))*A^(i-l t)) else 0
  have level (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      (1/2:ℝ)^i*(∑ t ∈ Finset.range T,if i=l t ∧ 0 < i then c*mom (r t) else 0) ≤
        (1/2:ℝ)^i*(2^10+∑ t ∈ Finset.range T,fee t i) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have fee_nonneg : 0 ≤ ∑ t ∈ Finset.range T,fee t i := Finset.sum_nonneg fun t _ => by
      dsimp only [fee]; split
      · exact nonneg (by have := hr t; positivity)
      · exact le_rfl
    by_cases hp : 0 < i
    · let j : Fin (k+1) := ⟨i,Finset.mem_range.mp hi⟩
      have h := SeparableLogisticFractionalTrace.charge F x T j hp hstart hm
      have hpot : 0 ≤ potential F.π F.w (x 0).Y j := div_nonneg
        (terminal_cap F.env (x 0).state F.π (fun i => (F.hp i).le) (j,false)).2
        (mul_nonneg (F.hp _).le (F.wp _).le)
      have start : mom (potential F.π F.w (x 0).Y j) ≤ 2^10 := by
        have s : Real.sqrt 96 ≤ 10 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        apply (mono hpot (hinit j hp)).trans
        dsimp only [mom]; linarith only [s]
      refine le_trans (le_of_eq ?_) (h.trans (add_le_add start (le_of_eq ?_)))
      · apply Finset.sum_congr rfl; intro t _
        have e : (j=(active x t).1) ↔ i=l t := Fin.ext_iff
        simp only [e,hp,and_true]
        split <;> [(dsimp only [c,r]; ring); rfl]
      · apply Finset.sum_congr rfl; intro t _
        have e : ((active x t).1 < j) ↔ l t < i := Fin.lt_def
        simp only [e,fee]
        rfl
    · have zero : (∑ t ∈ Finset.range T,if i=l t ∧ 0 < i then c*mom (r t) else 0)=0 :=
        Finset.sum_eq_zero fun t _ => ite_eq_right (fun h => hp h.2)
      rw [zero]; linarith only [fee_nonneg]
  have all := Finset.sum_le_sum level
  have left : c*(S-∑ t ∈ Finset.range T,if l t=0 then mom (r t) else 0) ≤
      ∑ i ∈ Finset.range (k+1),(1/2:ℝ)^i*
        (∑ t ∈ Finset.range T,if i=l t ∧ 0 < i then c*mom (r t) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum; intro t _
    have mem : l t ∈ Finset.range (k+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hl t))
    by_cases h : l t=0
    · rw [ite_eq_left h]
      have e : v t=1 := by dsimp only [v]; rw [h,pow_zero]
      rw [e,one_mul,sub_self,mul_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (by
        split
        · exact mul_nonneg hc.le (nonneg (hr t))
        · exact le_rfl)
    · rw [ite_eq_right h,sub_zero]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (1/2:ℝ)^i*
        if i=l t ∧ 0 < i then c*mom (r t) else 0) (fun i _ => mul_nonneg (by positivity) (by
          split
          · exact mul_nonneg hc.le (nonneg (hr t))
          · exact le_rfl)) mem)
      simp only [true_and,Nat.pos_of_ne_zero h,ite_true]
      dsimp only [v]; ring
  have right : (∑ i ∈ Finset.range (k+1),(1/2:ℝ)^i*(2^10+∑ t ∈ Finset.range T,fee t i)) ≤
      2^11+(2^15*∑ t ∈ Finset.range T,v t*r t)+2^14*mom F.b*S := by
    rw [show 2^11+(2^15*∑ t ∈ Finset.range T,v t*r t)+2^14*mom F.b*S=
      2^11+∑ t ∈ Finset.range T,(2^15*(v t*r t)+2^14*mom F.b*(v t*mom (r t))) by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,add_assoc]]
    have swap : (∑ i ∈ Finset.range (k+1),(1/2:ℝ)^i*(2^10+∑ t ∈ Finset.range T,fee t i))=
        (∑ i ∈ Finset.range (k+1),(1/2:ℝ)^i)*2^10+
          ∑ t ∈ Finset.range T,∑ i ∈ Finset.range (k+1),(1/2:ℝ)^i*fee t i := by
      simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [swap]
    apply add_le_add (by linarith only [half_sum (k+1)])
    apply Finset.sum_le_sum; intro t ht
    have hr' := hr t
    have nn : 0 ≤ mom F.b*mom (r t) := mul_nonneg (nonneg hb₀.le) (nonneg hr')
    by_cases hroot : root F x t
    · have hV := charge hb₀ (by norm_num at hb; linarith) (root_load F x t (hm t (Finset.mem_range.mp ht)) hroot)
      change mom (96+96*F.b*(1+r t)) ≤ 2^13*(2*r t+mom F.b*mom (r t)) at hV
      have hV₀ : 0 ≤ mom (96+96*F.b*(1+r t)) := nonneg (by positivity)
      have point (i : ℕ) : (1/2:ℝ)^i*fee t i ≤
          v t*mom (96+96*F.b*(1+r t))*(if l t < i then (2/3:ℝ)^(i-l t) else 0) := by
        dsimp only [fee]
        by_cases h : l t < i
        · rw [ite_eq_left ⟨hroot,h⟩,ite_eq_left h,weighted _ (by positivity),nth (by linarith)]
          have e : (1/2:ℝ)^i=v t*(1/2:ℝ)^(i-l t) := by
            dsimp only [v]; rw [← pow_add,Nat.add_sub_of_le h.le]
          have p : (1/2:ℝ)^(i-l t)*(mom A)^(i-l t) ≤ (2/3:ℝ)^(i-l t) := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (nonneg (by linarith))) (by linarith only [momA]) _
          rw [e]
          linarith only [mul_le_mul_of_nonneg_left p (mul_nonneg (hv t).le hV₀)]
        · simp [h]
      have s := Finset.sum_le_sum (s := Finset.range (k+1)) fun i _ => point i
      rw [← Finset.mul_sum,tail_sum,ite_eq_left (Nat.lt_succ_of_le (hl t))] at s
      apply s.trans
      have q : 2-2*(2/3:ℝ)^(k+1-1-l t) ≤ 2 := by linarith only [show 0 ≤ (2/3:ℝ)^(k+1-1-l t) by positivity]
      have a := mul_le_mul_of_nonneg_left q (mul_nonneg (hv t).le hV₀)
      have b := mul_le_mul_of_nonneg_left hV (hv t).le
      linarith only [a,b]
    · have z : (∑ i ∈ Finset.range (k+1),(1/2:ℝ)^i*fee t i)=0 :=
        Finset.sum_eq_zero fun i _ => by simp [fee,hroot]
      rw [z]
      have := hv t
      have := nonneg hb₀.le
      have := nonneg hr'
      positivity
  have small : 2^14*mom F.b ≤ c/2 := by
    have s : Real.sqrt F.b ≤ 1/2^24 := (Real.sqrt_le_left (by norm_num)).mpr (hb.trans (by norm_num))
    dsimp only [mom,c]
    nlinarith only [mul_le_mul_of_nonneg_left s hb₀.le]
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun t _ => mul_nonneg (hv t).le (nonneg (hr t))
  have chain := left.trans (all.trans right)
  have bound : c/2*S ≤ 2^16*U := by
    have c₁ : c ≤ 1 := by dsimp only [c]; norm_num at hb; linarith
    nlinarith only [chain,mul_le_mul_of_nonneg_right small S₀,mul_le_mul_of_nonneg_left top hc.le,
      mul_le_mul_of_nonneg_right c₁ (show 0 ≤ 2^12*U by linarith),first,big]
  have last : (1/2:ℝ)^k*(∑ t ∈ hits x T (Fin.last k),mom (load F x t)) ≤ S := by
    rw [Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (show hits x T (Fin.last k) ⊆ Finset.range T from Finset.filter_subset _ _)
      fun t _ _ => mul_nonneg (hv t).le (nonneg (hr t)))
    apply Finset.sum_congr rfl; intro t ht
    have e : l t=k := (Finset.mem_filter.mp ht).2
    dsimp only [v]; rw [e]
  have h := mul_le_mul_of_nonneg_left last (by positivity : 0 ≤ c/2)
  have fin := h.trans bound
  have half : 0 < (1/2:ℝ)^k := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hb₀]
  apply le_of_mul_le_mul_left _ half
  dsimp only [c,U] at fin
  linarith only [fin]

end LongTails.Proofs.SeparableLogisticLevelSum

namespace LongTails.Proofs.SeparableLogisticFractionalDuration

open SeparableLogisticPriority SeparableLogisticControlledTrace SeparableLogisticCutEvolution
open SeparableLogisticTraceMoments SeparableLogisticLevelOccupancy SeparableLogisticChainMass
open SeparableLogisticGeometricSites SeparableLogisticInitialCharge SeparableLogisticFractionalPower

variable {k : ℕ}

lemma count {ι : Type*} (S : Finset ι) (f : ι → ℝ) {N T W E : ℝ}
    (hT : 0 ≤ T) (hW : 1 ≤ W) (hE : 1 ≤ E) (hf : ∀ i ∈ S,0 ≤ f i)
    (hc : (S.card:ℝ) ≤ T) (hload : N/(40*E) ≤ (∑ i ∈ S,f i)*W+T)
    (hmom : (∑ i ∈ S,mom (f i)) ≤ 2^74*(N/W)) :
    N ≤ 2^168*E^3*W*T := by
  have hpW : 0 < W := zero_lt_one.trans_le hW
  have hpE : 0 < E := zero_lt_one.trans_le hE
  have point := Finset.sum_le_sum fun i hi => truncate (θ := 2^162*E^2) (K := 2^81*E)
    (hf i hi) (by positivity) (by positivity) (by
      rw [show (2:ℝ)^162*E^2=(2^81*E)^2 by ring,Real.sqrt_sq (by positivity)])
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div] at point
  have mass : (∑ i ∈ S,f i)*W ≤ T*(2^162*E^2)*W+N/(128*E) := by
    calc
      _ ≤ (T*(2^162*E^2)+2^74*(N/W)/(2^81*E))*W := by
        apply mul_le_mul_of_nonneg_right _ hpW.le
        exact point.trans (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
          (div_le_div_of_nonneg_right hmom (by positivity)))
      _ = _ := by field_simp; ring
  have one : 1 ≤ E^2*W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) hW
  have total : N/(40*E) ≤ T*(2^162*E^2)*W+N/(128*E)+T := by linarith only [hload,mass]
  have scaled := mul_le_mul_of_nonneg_right total hpE.le
  have e₁ : N/(40*E)*E=N/40 := by field_simp
  have e₂ : (T*(2^162*E^2)*W+N/(128*E)+T)*E=2^162*(E^3*W*T)+N/128+T*E := by field_simp
  rw [e₁,e₂] at scaled
  have tail : T*E ≤ E^3*W*T := by
    have h := mul_le_mul_of_nonneg_right one (mul_nonneg hT hpE.le)
    linarith only [h,show E^2*W*(T*E)=E^3*W*T by ring]
  have pos : 0 ≤ E^3*W*T := by positivity
  linarith only [scaled,tail,pos]

lemma duration (F : Model k) (D z X : ℝ) (hD : 0 ≤ D) (hB : 96+D/F.w 0 ≤ F.B)
    (wh : 384*F.w 0 ≤ D) (hz : 0 < z) (hπ : ∀ l,z ≤ F.π l) (hnorm : (∑ i : Site k,F.π i.1)=1)
    (hX : 0 ≤ X) (hR : 2*F.s*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8)) ≤ X^2)
    (hshift : 4*Real.exp X*F.w 0 ≤ F.π 0*D)
    (hb : F.b=1/2^48) (hdecay : Real.sqrt F.B ≤ 2^11*4^k)
    (hunits : ∀ l : Fin (k+1),2*F.s*F.w l ≤ F.π l*(F.π 0*D))
    (hleaf : 1/20 ≤ F.π (Fin.last k)) :
    ∃ T : ℕ,∃ x : ℕ → Node F,
      x 0=initial F D hD hB ∧ (¬∃ i,eligible F.w (x T).Y i) ∧ (∀ t < T,Move F (x t) (x (t+1))) ∧
      (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ energy F (x 0) ∧
      F.π 0*D ≤ 2^169*F.s*F.w (Fin.last k)*(Real.exp X)^3*T := by
  obtain ⟨T,x,hx,halt,ht,hup⟩ := run F (initial F D hD hB)
  have hm (t : ℕ) (h : t < T) := (ht t h).2
  have hY : (x 0).Y=start F D := by rw [hx]; rfl
  let E := Real.exp X
  have hp : 0 < E := Real.exp_pos _
  have he : 1 ≤ E := Real.one_le_exp hX
  let N := ∑ i,total F x T i
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => (mass_pos F _ i).le
  have hstart (hh : 0 < T) : root F x 0 := by
    have h := (hm 0 hh).chosen
    rw [hx] at h
    change regular F.w (x 0).Y (active x 0); rw [hY]
    exact first_regular F D _ h
  obtain ⟨hlo,hocc⟩ := SeparableLogisticAttenuatedDuration.distribution F x T D z X hD hY wh hm halt
    hz hπ hnorm hX hR hshift
  change F.π 0*D/2 ≤ F.s*N at hlo
  let leaf : Fin (k+1) := Fin.last k
  let W := F.w leaf
  have hW : 1 ≤ W := by have hh := SeparableLogisticWarmState.weight F.env leaf; change 8 ≤ W at hh; linarith
  have hWM : W=F.M := by simp [W,leaf,size]
  have hwN : F.w 0 ≤ N := by
    have one : F.π 0 ≤ 1 := hnorm ▸ Finset.single_le_sum (f := fun i : Site k => F.π i.1)
      (fun i _ => (F.hp i.1).le) (Finset.mem_univ (0,true))
    apply le_of_mul_le_mul_left _ F.hs
    linarith only [hlo,(hunits 0).trans (mul_le_of_le_one_left (mul_nonneg (F.hp 0).le hD) one)]
  have hmom : (∑ t ∈ hits x T leaf,mom (load F x t)) ≤ 2^74*(N/W) := by
    have h := SeparableLogisticLevelSum.leaf F x T (N := N) rfl hwN hb.le hdecay hm hstart
      (fun j hj => hY ▸ SeparableLogisticNominalHorizon.initial_tail F D j hj)
    rw [hb,← hWM] at h
    exact h.trans_eq (by norm_num)
  have hc : ((hits x T leaf).card:ℝ) ≤ T := by
    exact_mod_cast (Finset.card_le_card (show hits x T leaf ⊆ Finset.range T from Finset.filter_subset _ _)).trans_eq (Finset.card_range T)
  have hl : N/(40*E) ≤ (∑ i ∈ hits x T leaf,load F x i)*W+T := by
    apply le_trans _ ((hocc (leaf,true)).1.trans (gross F x T leaf hm))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hleaf (mul_nonneg hp.le hN)]
  have hcount := count (hits x T leaf) (load F x) (Nat.cast_nonneg T) hW he
    (fun t _ => div_nonneg (mass_pos F _ _).le (F.wp _).le) hc hl hmom
  refine ⟨T,x,hx,halt,hm,by rwa [hx],?_⟩
  have h := mul_le_mul_of_nonneg_left hcount F.hs.le
  change F.π 0*D ≤ 2^169*F.s*W*E^3*T
  linarith only [h,hlo,show F.s*(2^168*E^3*W*T)=2^168*F.s*W*E^3*T by ring]

end LongTails.Proofs.SeparableLogisticFractionalDuration

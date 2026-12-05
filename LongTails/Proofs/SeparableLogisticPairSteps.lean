import LongTails.Proofs.SeparableLogisticPairLeak

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPairSteps

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticPairLeak

lemma back_core {δ τ lam m₀ s0 s1 s2 a b c d l0 l1 : ℝ}
    (h0 : |s1-s0-c+(1-δ)*d|≤l0) (h1 : |s2-s1-b+(1-δ)*a|≤l1) (q0 : l0≤lam) (q1 : l1≤lam)
    (cold : s0≤τ) (pos : 0≤s2) (bl : b≤lam) (b0 : 0≤b) (d0 : 0≤d) (δ0 : 0≤δ) (δ1 : δ≤1)
    (floor : m₀≤a) (small : 4*(τ+4*lam)≤δ*m₀) : (1-5*δ/4)*(a+b)≤d+c := by
  have u0 := (abs_le.mp h0).2
  have u1 := (abs_le.mp h1).2
  have p1 := mul_le_mul_of_nonneg_left floor δ0
  have p2 := mul_nonneg δ0 b0
  have p3 := mul_nonneg (sub_nonneg.mpr δ1) d0
  nlinarith only [u0,u1,q0,q1,cold,pos,bl,b0,d0,p1,p2,p3,small]

lemma fwd_core {δ τ lam m₀ s0 s1 s2 a b c d l0 l1 : ℝ}
    (h0 : |s1-s0-c+(1-δ)*d|≤l0) (h1 : |s2-s1-b+(1-δ)*a|≤l1) (q0 : l0≤lam) (q1 : l1≤lam)
    (pos : 0≤s0) (cold : s2≤τ) (dl : d≤lam) (d0 : 0≤d) (b0 : 0≤b) (a0 : 0≤a) (δ0 : 0<δ)
    (δ2 : δ≤2) (m0 : 0<m₀) (floor : m₀≤c) (τ0 : 0≤τ) (l00 : 0≤lam)
    (small : 8*(τ+5*lam)≤δ*m₀) : (1+δ/4)*(d+c)≤a+b := by
  have _ := τ0
  have u0 := (abs_le.mp h0).1
  have u1 := (abs_le.mp h1).1
  have p0 := mul_nonneg δ0.le d0
  have key : c-τ-3*lam≤(1-δ)*a := by linarith only [u0,u1,q0,q1,pos,cold,dl,p0,b0]
  have dm := mul_le_mul_of_nonneg_left floor δ0.le
  rcases le_or_gt δ 1 with le|gt
  · by_contra! no
    have big : a<(1+δ/4)*c+2*lam := by
      nlinarith only [no,b0,dl,d0,mul_le_mul_of_nonneg_left dl δ0.le,mul_le_mul_of_nonneg_right le l00]
    have c0 : 0≤c := m0.le.trans floor
    have t := mul_le_mul_of_nonneg_left big.le (sub_nonneg.mpr le)
    nlinarith only [t,key,dm,small,mul_nonneg δ0.le c0,mul_nonneg (mul_nonneg δ0.le δ0.le) c0,
      mul_nonneg δ0.le l00,mul_pos δ0 m0,τ0,l00]
  · have neg : (1-δ)*a≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [gt]) a0
    nlinarith only [neg,key,dm,small,mul_pos δ0 m0,mul_le_mul_of_nonneg_right δ2 m0.le,floor,τ0,l00]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {x : ι→E} {g : ℝ}

omit [DecidableEq ι] in
lemma gap_comm (z : Rows x g) (i j : ι) : gap z j i=gap z i j := by
  dsimp only [gap];rw [real_inner_comm]

lemma leak_comm (z : Rows x g) (i j : ι) (B : ℝ) (s t : ℕ) : leak z j i B s t=leak z i j B s t := by
  dsimp only [leak];rw [Finset.erase_right_comm]

lemma pair_step (z : Rows x g) (i j : ι) (ij : i≠j) (hg : 0≤g) (B : ℝ) {s t : ℕ} (st : s≤t) :
    |z.score B t i-z.score B s i-mass z B s t i+(1-gap z i j)*mass z B s t j|≤leak z i j B s t := by
  have h := score_change z B s t i
  rw [split i j ij] at h
  simp only [real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at h
  rw [← real_inner_comm (z.e j) (z.e i)] at h
  have e : z.score B t i-z.score B s i-mass z B s t i+(1-gap z i j)*mass z B s t j=
      ∑ k ∈ (Finset.univ.erase i).erase j,mass z B s t k*⟪z.e k,z.e i⟫ := by
    dsimp only [gap];linarith only [h]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_of_nonneg (mass_nonneg z hg B st k)]
  exact mul_le_of_le_one_right (mass_nonneg z hg B st k) (corr z k i)

omit [DecidableEq ι] in
lemma step_mass (z : Rows x g) (B : ℝ) (t : ℕ) (i : ι) :
    mass z B t (t+1) i=weight x B t i*z.l i := by
  simp [mass,coeff,Finset.sum_range_succ]

omit [DecidableEq ι] in
lemma cold_mass (z : Rows x g) (B : ℝ) {θ : ℝ} (t : ℕ) (i : ι)
    (cold : weight x B t i<θ) : mass z B t (t+1) i≤θ := by
  rw [step_mass]
  have w0 : 0≤weight x B t i := Real.sigmoid_nonneg _
  exact (mul_le_of_le_one_right w0 (z.len i).2).trans cold.le

lemma back (z : Rows x g) (i j : ι) (ij : i≠j) (hg : 0≤g) (B : ℝ) {τ lam m₀ : ℝ} (u : ℕ)
    (δ0 : 0≤gap z i j) (δ1 : gap z i j≤1) (cold : z.score B u j≤τ) (pos : 0≤z.score B (u+2) j)
    (quiet : mass z B (u+1) (u+2) j≤lam) (l0 : leak z i j B u (u+1)≤lam)
    (l1 : leak z i j B (u+1) (u+2)≤lam) (floor : m₀≤mass z B (u+1) (u+2) i)
    (small : 4*(τ+4*lam)≤gap z i j*m₀) :
    (1-5*gap z i j/4)*(mass z B (u+1) (u+2) i+mass z B (u+1) (u+2) j)≤
      mass z B u (u+1) i+mass z B u (u+1) j := by
  have h0 := pair_step z j i ij.symm hg B (Nat.le_succ u)
  have h1 := pair_step z j i ij.symm hg B (Nat.le_succ (u+1))
  rw [gap_comm,leak_comm] at h0 h1
  exact back_core h0 h1 l0 l1 cold pos quiet (mass_nonneg z hg B (Nat.le_succ _) j)
    (mass_nonneg z hg B (Nat.le_succ _) i) δ0 δ1 floor small

lemma fwd (z : Rows x g) (i j : ι) (ij : i≠j) (hg : 0≤g) (B : ℝ) {τ lam m₀ : ℝ} (u : ℕ)
    (δ0 : 0<gap z i j) (δ2 : gap z i j≤2) (pos : 0≤z.score B u j) (cold : z.score B (u+2) j≤τ)
    (quiet : mass z B u (u+1) i≤lam) (l0 : leak z i j B u (u+1)≤lam)
    (l1 : leak z i j B (u+1) (u+2)≤lam) (m0 : 0<m₀) (floor : m₀≤mass z B u (u+1) j)
    (τ0 : 0≤τ) (l00 : 0≤lam) (small : 8*(τ+5*lam)≤gap z i j*m₀) :
    (1+gap z i j/4)*(mass z B u (u+1) i+mass z B u (u+1) j)≤
      mass z B (u+1) (u+2) i+mass z B (u+1) (u+2) j := by
  have h0 := pair_step z j i ij.symm hg B (Nat.le_succ u)
  have h1 := pair_step z j i ij.symm hg B (Nat.le_succ (u+1))
  rw [gap_comm,leak_comm] at h0 h1
  exact fwd_core h0 h1 l0 l1 pos cold quiet (mass_nonneg z hg B (Nat.le_succ _) i)
    (mass_nonneg z hg B (Nat.le_succ _) j) (mass_nonneg z hg B (Nat.le_succ _) i) δ0 δ2 m0 floor
    τ0 l00 small

structure Run (z : Rows x g) (B θ τ lam m₀ : ℝ) (p q : ι) (e f : ℕ) : Prop where
  pos : ∀ t,e≤t → t≤f → 0≤z.score B t p ∧ 0≤z.score B t q
  quiet : ∀ t,e≤t → t<f → leak z p q B t (t+1)≤lam
  floor : ∀ t,e≤t → t<f → 2*m₀≤mass z B t (t+1) p+mass z B t (t+1) q
  warm : ∀ t i,θ≤weight x B t i → z.score B t i≤τ
  distinct : p≠q
  margin : 0≤g
  heat : θ≤lam
  base : 0<m₀
  level : 0≤τ
  noise : 0≤lam
  open_ : 0<gap z p q
  small : 8*(τ+5*lam)≤gap z p q*m₀

variable {z : Rows x g} {B θ τ lam m₀ : ℝ} {p q : ι} {e f : ℕ}

lemma Run.symm (R : Run z B θ τ lam m₀ p q e f) : Run z B θ τ lam m₀ q p e f :=
  ⟨fun t a b => (R.pos t a b).symm,fun t a b => by rw [leak_comm];exact R.quiet t a b,
    fun t a b => by rw [add_comm];exact R.floor t a b,R.warm,R.distinct.symm,R.margin,R.heat,R.base,
    R.level,R.noise,by rw [gap_comm];exact R.open_,by rw [gap_comm];exact R.small⟩

omit [DecidableEq ι] in
lemma gap_le_two (z : Rows x g) (p q : ι) : gap z p q≤2 := by
  have := (abs_le.mp (corr z p q)).2
  dsimp only [gap];linarith only [this]

lemma Run.tiny (R : Run z B θ τ lam m₀ p q e f) : 20*lam≤m₀ ∧ 4*τ≤m₀ := by
  have a := mul_le_mul_of_nonneg_right (gap_le_two z p q) R.base.le
  exact ⟨by linarith only [a,R.small,R.level],by linarith only [a,R.small,R.noise]⟩

lemma Run.some (R : Run z B θ τ lam m₀ p q e f) {t : ℕ} (lo : e≤t) (hi : t<f) :
    θ≤weight x B t p ∨ θ≤weight x B t q := by
  by_contra! no
  have a := cold_mass z B t p no.1
  have b := cold_mass z B t q no.2
  linarith only [a,b,R.floor t lo hi,R.heat,R.tiny.1,R.base]

lemma Run.single (R : Run z B θ τ lam m₀ p q e f) {t : ℕ} (lo : e≤t) (hi : t+1<f) :
    ¬(θ≤weight x B (t+1) p ∧ θ≤weight x B (t+1) q) := by
  rintro ⟨a,b⟩
  have ha := R.warm _ _ a
  have hb := R.warm _ _ b
  have s1 := (abs_le.mp (pair_step z p q R.distinct R.margin B (Nat.le_succ t))).1
  have s2 := (abs_le.mp (pair_step z q p R.distinct.symm R.margin B (Nat.le_succ t))).1
  rw [gap_comm,leak_comm] at s2
  have l := R.quiet t lo (by omega)
  have fl := mul_le_mul_of_nonneg_left (R.floor t lo (by omega)) R.open_.le
  have P := R.pos t lo (by omega)
  nlinarith only [ha,hb,s1,s2,l,fl,P.1,P.2,R.small,R.noise,R.level,mul_pos R.open_ R.base]

lemma Run.leave (R : Run z B θ τ lam m₀ p q e f) {t : ℕ} (lo : e≤t) (hi : t<f)
    (cold : weight x B t q<θ) : weight x B (t+1) p<θ := by
  by_contra! hot
  have hs := R.warm _ _ hot
  have s := (abs_le.mp (pair_step z p q R.distinct R.margin B (Nat.le_succ t))).1
  have c := (cold_mass z B t q cold).trans R.heat
  have m := mass_nonneg z R.margin B (Nat.le_succ t) q
  have T := R.tiny
  nlinarith only [hs,s,c,m,R.quiet t lo hi,R.floor t lo hi,(R.pos t lo hi.le).1,T.1,T.2,R.base,
    mul_nonneg R.open_.le m]

lemma Run.before (R : Run z B θ τ lam m₀ p q e f) {u : ℕ} (lo : e≤u) (hi : u+1<f)
    (cold : weight x B (u+1) q<θ) : θ≤weight x B u q ∧ (e+1≤u → weight x B u p<θ) := by
  have hot : θ≤weight x B u q := by
    by_contra! no
    have a := R.leave lo (by omega) no
    rcases R.some (t:=u+1) (by omega) hi with h|h
    · exact absurd h (not_le.mpr a)
    · exact absurd h (not_le.mpr cold)
  refine ⟨hot,fun late => ?_⟩
  obtain ⟨v,rfl⟩ : ∃ v,u=v+1 := ⟨u-1,by omega⟩
  by_contra! both
  exact R.single (t:=v) (by omega) (by omega) ⟨both,hot⟩

lemma Run.back_of (R : Run z B θ τ lam m₀ p q e f) {u : ℕ} (lo : e≤u) (hi : u+1<f)
    (δ1 : gap z p q≤1) (cold : weight x B (u+1) q<θ) :
    (1-5*gap z p q/4)*(mass z B (u+1) (u+2) p+mass z B (u+1) (u+2) q)≤
      mass z B u (u+1) p+mass z B u (u+1) q := by
  have c := (cold_mass z B (u+1) q cold).trans R.heat
  have fl := R.floor (u+1) (by omega) hi
  apply back z p q R.distinct R.margin B u R.open_.le δ1 (R.warm _ _ (R.before lo hi cold).1)
    (R.pos (u+2) (by omega) (by omega)).2 c (R.quiet u lo (by omega)) (R.quiet (u+1) (by omega) hi)
    (m₀:=m₀) (by linarith only [c,fl,R.tiny.1,R.base])
  linarith only [R.small,R.level,R.noise]

lemma Run.back (R : Run z B θ τ lam m₀ p q e f) {u : ℕ} (lo : e≤u) (hi : u+1<f)
    (δ1 : gap z p q≤1) :
    (1-5*gap z p q/4)*(mass z B (u+1) (u+2) p+mass z B (u+1) (u+2) q)≤
      mass z B u (u+1) p+mass z B u (u+1) q := by
  by_cases cold : weight x B (u+1) q<θ
  · exact R.back_of lo hi δ1 cold
  · have hot := not_lt.mp cold
    have other : weight x B (u+1) p<θ := by
      by_contra! both
      exact R.single lo hi ⟨both,hot⟩
    have h := R.symm.back_of lo hi (by rw [gap_comm];exact δ1) other
    rw [gap_comm] at h
    linarith only [h]

lemma Run.fwd_of (R : Run z B θ τ lam m₀ p q e f) {u : ℕ} (lo : e+1≤u) (hi : u+2<f)
    (cold : weight x B (u+1) q<θ) :
    (1+gap z p q/4)*(mass z B u (u+1) p+mass z B u (u+1) q)≤
      mass z B (u+1) (u+2) p+mass z B (u+1) (u+2) q := by
  obtain ⟨hot,cp⟩ := R.before (by omega) (by omega) cold
  have c := (cold_mass z B u p (cp lo)).trans R.heat
  have fl := R.floor u (by omega) (by omega)
  have next : θ≤weight x B (u+2) q := by
    have a := R.leave (t:=u+1) (by omega) (by omega) cold
    rcases R.some (t:=u+2) (by omega) hi with h|h
    · exact absurd h (not_le.mpr a)
    · exact h
  exact fwd z p q R.distinct R.margin B u R.open_ (gap_le_two z p q) (R.pos u (by omega) (by omega)).2
    (R.warm _ _ next) c (R.quiet u (by omega) (by omega)) (R.quiet (u+1) (by omega) (by omega))
    R.base (by linarith only [c,fl,R.tiny.1,R.base]) R.level R.noise R.small

lemma Run.fwd (R : Run z B θ τ lam m₀ p q e f) {u : ℕ} (lo : e+1≤u) (hi : u+2<f) :
    (1+gap z p q/4)*(mass z B u (u+1) p+mass z B u (u+1) q)≤
      mass z B (u+1) (u+2) p+mass z B (u+1) (u+2) q := by
  by_cases cold : weight x B (u+1) q<θ
  · exact R.fwd_of lo hi cold
  · have hot := not_lt.mp cold
    have other : weight x B (u+1) p<θ := by
      by_contra! both
      exact R.single (t:=u) (by omega) (by omega) ⟨both,hot⟩
    have h := R.symm.fwd_of lo hi other
    rw [gap_comm] at h
    linarith only [h]

end LongTails.Proofs.SeparableLogisticPairSteps

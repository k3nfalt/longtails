import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdOrbit

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

lemma readout_lip (p : AuxData) (x x' : CoreRead) (z z' : ColdState) {K : ℝ} (hK : 0≤K)
    (hA : |x.1-x'.1|≤K) (hb : ∀ j,|x.2 j-x'.2 j|≤K)
    (hs : ∀ j,|z.1 j-z'.1 j|≤K) (hd : ∀ j,|z.2.1 j-z'.2.1 j|≤K) (hξ : |z.2.2-z'.2.2|≤K) :
    (∀ j,|moverBias x z j-moverBias x' z' j|≤33*K) ∧
      |scoreSeed p x z-scoreSeed p x' z'|≤64*K/p.g := by
  have gp := p.gpos
  have gp' := gp.trans_le p.gframe.1
  have scaled {a b : ℝ} (h : |a|≤b) (j : ℝ) : |j*a|≤|j| *b := by
    rw [abs_mul];exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  constructor
  · intro j;unfold moverBias
    rw [show -(z.1 j+32*x.2 j)- -(z'.1 j+32*x'.2 j)= -((z.1 j-z'.1 j)+32*(x.2 j-x'.2 j)) by ring,abs_neg]
    have H := (abs_add_le (z.1 j-z'.1 j) (32*(x.2 j-x'.2 j))).trans
      (add_le_add (hs j) (scaled (hb j) 32))
    simpa only [abs_of_pos (by norm_num : (0:ℝ)<32),show K+32*K=33*K by ring] using H
  · have pair (j : Bool) : |seedPair p x z j-seedPair p x' z' j|≤K/(128*p.g)+22*K := by
      let a := 64*(p.θ j true+p.θ j false)
      let b := p.θ j true-p.θ j false
      have A : |a|≤64/3 := by
        unfold a;rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]
        linarith only [(θsum p j).1]
      have B : |b|≤1/3 := (θsum p j).2
      have E : seedPair p x z j-seedPair p x' z' j=
          (z.1 j-z'.1 j)/(128*p.g)+a*(x.2 j-x'.2 j)+b*(z.2.1 j-z'.2.1 j) := by
        unfold seedPair a b;ring
      have C : |(z.1 j-z'.1 j)/(128*p.g)|≤K/(128*p.g) := by
        rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<128*p.g)]
        exact div_le_div_of_nonneg_right (hs j) (by positivity)
      rw [E]
      exact (abs_add_le ..).trans <| (add_le_add ((abs_add_le ..).trans (add_le_add C (scaled (hb j) a)))
        (scaled (hd j) b)).trans (by linarith only [mul_le_mul_of_nonneg_right A hK,mul_le_mul_of_nonneg_right B hK,hK])
    let A := (x.1-x'.1)/(8*p.g₀)
    have HA : |A|≤K/(8*p.g) := by
      dsimp only [A];rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<8*p.g₀)]
      apply (div_le_div_of_nonneg_right hA (by positivity)).trans
      exact div_le_div_of_nonneg_left hK (by positivity) (by linarith only [p.gframe.1])
    let B := seedPair p x z true-seedPair p x' z' true
    let C := seedPair p x z false-seedPair p x' z' false
    let D := z.2.2-z'.2.2
    have E : scoreSeed p x z-scoreSeed p x' z'=A+B+C+D := by unfold scoreSeed A B C D;ring
    rw [E]
    have t := (abs_add_le (A+B+C) D).trans <| add_le_add
      ((abs_add_le (A+B) C).trans <| add_le_add ((abs_add_le A B).trans <| add_le_add HA (pair true)) (pair false)) hξ
    apply t.trans
    field_simp
    have H := mul_le_mul_of_nonneg_right p.gmax hK
    nlinarith only [H,hK]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

abbrev WeakSite := (Bool×Bool)⊕((Bool×Bool)⊕Unit)

noncomputable def moverLogit (x : CoreRead) (z : ColdState) (j b : Bool) :=
  moverBias x z j+(if b then (1:ℝ) else -1)*z.2.1 j/2

noncomputable def charge (p : AuxData) (x : CoreRead) (z : ColdState) (G : Bool→Bool→ℝ) : WeakSite→ℝ :=
  Sum.elim (fun j => Real.sigmoid (moverLogit x z j.1 j.2))
    (Sum.elim (fun j => Real.sigmoid (-(G j.1 j.2))) (fun _ => Real.sigmoid (-scoreSeed p x z)/p.g))

lemma moverCold (x : CoreRead) (z : ColdState) {Q : ℝ} (hp : ∀ j,moverBias x z j+1≤ -Q)
    (hd : ∀ j,|z.2.1 j|≤1) (j b : Bool) : moverLogit x z j b≤ -Q := by
  cases b <;> simp only [moverLogit,ite_false,ite_true,Bool.false_eq_true,one_mul,neg_one_mul] <;>
    linarith only [hp j,(abs_le.mp (hd j)).1,(abs_le.mp (hd j)).2]

lemma charge_size (p : AuxData) (x : CoreRead) (z : ColdState) (G : Bool→Bool→ℝ) {Q : ℝ}
    (hr : 2000*Real.log p.h≤Q) (hp : ∀ j,moverBias x z j+1≤ -Q) (hd : ∀ j,|z.2.1 j|≤1)
    (hy : Q/p.g≤scoreSeed p x z) (hG : ∀ j b,Q≤G j b) (i : WeakSite) :
    |charge p x z G i|≤1/p.h^2000 := by
  have q := scales p.hpos p.gpos p.gmax hr
  rcases i with (⟨j,b⟩|⟨j,b⟩|⟨⟩)
  · change |Real.sigmoid _|≤_
    rw [abs_of_nonneg (Real.sigmoid_nonneg _)]
    exact (risk_cap (moverCold x z hp hd j b)).trans q.1
  · change |Real.sigmoid _|≤_
    rw [abs_of_nonneg (Real.sigmoid_nonneg _)]
    exact (risk_cap (neg_le_neg (hG j b))).trans q.1
  · change |Real.sigmoid _/p.g|≤_
    rw [abs_of_nonneg (div_nonneg (Real.sigmoid_nonneg _) p.gpos.le)]
    apply (div_le_iff₀ p.gpos).mpr
    have G8 : p.g^8≤p.g := by simpa using (pow_le_pow_of_le_one p.gpos.le p.gmax (by norm_num:1≤8))
    apply ((risk_cap (neg_le_neg hy)).trans q.2.2).trans
    simpa only [one_div,mul_comm,div_eq_mul_inv,mul_one,one_mul] using div_le_div_of_nonneg_right G8 (pow_nonneg (by linarith only [p.hpos]) 2000)

lemma charge_lip (p : AuxData) (x x' : CoreRead) (z z' : ColdState) (G G' : Bool→Bool→ℝ) {Q K : ℝ}
    (hr : 2000*Real.log p.h≤Q) (hK : 0≤K) (hG : ∀ j b,Q≤G j b) (hG' : ∀ j b,Q≤G' j b)
    (hGlip : ∀ j b,|G j b-G' j b|≤64*K)
    (hp : ∀ j,moverBias x z j+1≤ -Q) (hp' : ∀ j,moverBias x' z' j+1≤ -Q)
    (hd : ∀ j,|z.2.1 j|≤1) (hd' : ∀ j,|z'.2.1 j|≤1)
    (hy : Q/p.g≤scoreSeed p x z) (hy' : Q/p.g≤scoreSeed p x' z')
    (hA : |x.1-x'.1|≤K) (hb : ∀ j,|x.2 j-x'.2 j|≤K)
    (hs : ∀ j,|z.1 j-z'.1 j|≤K) (hD : ∀ j,|z.2.1 j-z'.2.1 j|≤K) (hξ : |z.2.2-z'.2.2|≤K)
    (i : WeakSite) : |charge p x z G i-charge p x' z' G' i|≤(64/p.h^2000)*K := by
  obtain ⟨L,S⟩ := readout_lip p x x' z z' hK hA hb hs hD hξ
  have qq := scales p.hpos p.gpos p.gmax hr
  have hh : 0<p.h := by linarith only [p.hpos]
  have gp := p.gpos
  rcases i with (⟨j,b⟩|⟨j,b⟩|⟨⟩)
  · have bias : |moverLogit x z j b-moverLogit x' z' j b|≤64*K := by
      let a := if b then (1:ℝ) else -1
      have m : |a|=1 := by cases b <;> norm_num [a]
      have eq : moverLogit x z j b-moverLogit x' z' j b=moverBias x z j-moverBias x' z' j
          +a*(z.2.1 j-z'.2.1 j)/2 := by unfold moverLogit a;ring
      have H := abs_add_le (moverBias x z j-moverBias x' z' j) (a*(z.2.1 j-z'.2.1 j)/2)
      rw [abs_div,abs_mul,m,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
      rw [eq];linarith only [H,L j,hD j,hK]
    have C := cold_secant (moverCold x z hp hd j b) (moverCold x' z' hp' hd' j b)
    exact C.trans ((mul_le_mul qq.1 bias (abs_nonneg _) (by positivity)).trans_eq (by ring))
  · have C := cold_secant (neg_le_neg (hG j b)) (neg_le_neg (hG' j b))
    rw [neg_sub_neg,abs_sub_comm (G' j b) (G j b)] at C
    exact C.trans ((mul_le_mul qq.1 (hGlip j b) (abs_nonneg _) (by positivity)).trans_eq (by ring))
  · have C := cold_secant (neg_le_neg hy) (neg_le_neg hy')
    have B : |(-scoreSeed p x z)-(-scoreSeed p x' z')| ≤64*K/p.g := by
      simpa only [neg_sub_neg,abs_sub_comm] using S
    have D := C.trans (mul_le_mul qq.2.2 B (abs_nonneg _) (by positivity))
    change |Real.sigmoid _/p.g-Real.sigmoid _/p.g|≤_
    rw [←sub_div,abs_div,abs_of_pos gp]
    apply (div_le_iff₀ gp).mpr
    apply D.trans
    have G8 : p.g^8≤p.g^2 := pow_le_pow_of_le_one gp.le p.gmax (by norm_num)
    field_simp
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ gp.le p.gmax (n:=6)) hK)

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

lemma step_lip (p : AuxData) (x x' : CoreRead) (z z' : ColdState) {Q K Z : ℝ}
    (hr : 2000*Real.log p.h≤Q) (hK : 0≤K) (hZ : 0≤Z)
    (hrL : ∀ j,moverBias x z j+1≤ -Q) (hrL' : ∀ j,moverBias x' z' j+1≤ -Q)
    (hd : ∀ j,|z.2.1 j|≤1) (hd' : ∀ j,|z'.2.1 j|≤p.g^2)
    (hy : Q/p.g≤scoreSeed p x z) (hy' : Q/p.g≤scoreSeed p x' z')
    (hx : ‖x-x'‖≤K) (hz : ‖z-z'‖≤Z) :
    ‖advance p x z-advance p x' z'‖≤Z+(p.g^2/p.h^1970)*(K+Z) := by
  have hs := norm_prod_le_iff.mp hz
  have hs' := norm_prod_le_iff.mp hs.2
  have hx' := norm_prod_le_iff.mp hx
  let V := K+Z
  have hv : 0≤V := add_nonneg hK hZ
  have cK : K≤V := le_add_of_nonneg_right hZ
  have cZ : Z≤V := le_add_of_nonneg_left hK
  have U (j) : |z.1 j-z'.1 j|≤Z := (norm_le_pi_norm ((z-z').1) j).trans hs.1
  have D (j) : |z.2.1 j-z'.2.1 j|≤Z := (norm_le_pi_norm ((z-z').2.1) j).trans hs'.1
  have Ξ : |z.2.2-z'.2.2|≤Z := hs'.2
  obtain ⟨L,S⟩ := readout_lip p x x' z z' hv (hx'.1.trans cK)
    (fun j => ((norm_le_pi_norm ((x-x').2) j).trans hx'.2).trans cK) (fun j => (U j).trans cZ)
    (fun j => (D j).trans cZ) (Ξ.trans cZ)
  have hh : 0<p.h := by linarith only [p.hpos]
  have gp := p.gpos
  have g2 : p.g^2≤1 := pow_le_one₀ gp.le p.gmax
  have qq := scales p.hpos p.gpos p.gmax hr
  let q := Real.exp (-Q)
  let w := Real.exp (-(Q/p.g))
  have qpos : 0≤q := (Real.exp_pos _).le
  have wpos : 0≤w := (Real.exp_pos _).le
  obtain ⟨rate₁,rate₂,rate₃⟩ := local_rate p.hpos gp p.gmax qq.1 qq.2.2
  have sl : Real.exp (1-Q)≤3*q := by
    unfold q;rw [sub_eq_add_neg,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (le_of_lt Real.exp_one_lt_three) (Real.exp_pos _).le
  have muH : p.h*p.μ/4≤p.h := by nlinarith only [mul_le_mul_of_nonneg_left p.μbox.2 hh.le,hh.le]
  have mov : p.h*p.μ/4*q≤1 := by
    have R := weighted_room p.hpos gp p.gmax
    have S := mul_le_mul (show p.h*p.μ/4≤1024*p.h by linarith only [muH,hh.le])
      qq.1 qpos (by positivity : 0≤1024*p.h)
    have HH : 1≤p.h^1980 := one_le_pow₀ (by linarith only [p.hpos])
    exact S.trans (R.1.trans ((div_le_one (pow_pos hh _)).mpr HH))
  have ES : |(-scoreSeed p x z)-(-scoreSeed p x' z')|≤64*V/p.g := by simpa only [neg_sub_neg,abs_sub_comm] using S
  have Ls (j) : 2*|moverBias x z j-moverBias x' z' j|+|z.2.1 j-z'.2.1 j|≤67*V := by
    linarith only [L j,(D j).trans cZ]
  have coeff (j) : |p.h*p.ν*(p.θ j true-p.θ j false)/2|≤p.h := by
    rw [abs_div,abs_mul,abs_of_nonneg (mul_nonneg hh.le p.νbox.1),abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul_of_nonneg_left (θsum p j).2 (mul_nonneg hh.le p.νbox.1),
      mul_le_mul_of_nonneg_left p.νbox.2 hh.le,hh.le]
  have β : 0≤Z+(p.g^2/p.h^1970)*V := by positivity
  apply norm_prod_le_iff.mpr
  constructor
  · apply (pi_norm_le_iff_of_nonneg β).mpr
    intro j
    have A := slow_diff (by positivity [p.μbox.1] : 0≤256*p.h*p.g^2*p.μ) (by positivity [p.νbox.1] : 0≤2*p.h*p.g*p.ν)
      (U:=z.1 j) (U':=z'.1 j) (hrL j) (hrL' j) (hd j) ((hd' j).trans g2) (neg_le_neg hy) (neg_le_neg hy')
    have B := mul_le_mul (mul_le_of_le_one_right (by positivity : 0≤256*p.h*p.g^2) p.μbox.2)
      (mul_le_mul_of_nonneg_left (Ls j) qpos) (mul_nonneg qpos (by positivity)) (by positivity)
    have C := mul_le_mul (mul_le_of_le_one_right (by positivity : 0≤2*p.h*p.g) p.νbox.2)
      (mul_le_mul_of_nonneg_left ES wpos) (mul_nonneg wpos (abs_nonneg _)) (by positivity)
    change |slowStep _ _ _ _ _ _-slowStep _ _ _ _ _ _|≤_
    dsimp only [q,w] at B C
    apply A.trans
    apply (add_le_add (add_le_add (U j) B) C).trans
    convert add_le_add (le_refl Z) (mul_le_mul_of_nonneg_right rate₁ hv) using 1; dsimp only [V]; ring
  · apply norm_prod_le_iff.mpr
    constructor
    · apply (pi_norm_le_iff_of_nonneg β).mpr
      intro j
      have A := odd_diff (j:=p.h*p.ν*(p.θ j true-p.θ j false)/2) (by positivity [p.μbox.1] : 0≤p.h*p.μ/4)
        mov (hrL j) (hrL' j) (hd j) ((hd' j).trans g2) (neg_le_neg hy) (neg_le_neg hy')
      have B := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left muH (by norm_num : (0:ℝ)≤2)) sl
        (Real.exp_pos _).le (by positivity)) (hd' j) (abs_nonneg _) (by positivity)
      have C := mul_le_mul B (L j) (abs_nonneg _) (by positivity)
      have E := mul_le_mul (coeff j) (mul_le_mul_of_nonneg_left ES wpos)
        (mul_nonneg wpos (abs_nonneg _)) hh.le
      change |oddStep _ _ _ _ _-oddStep _ _ _ _ _|≤_
      dsimp only [q,w] at C E
      apply A.trans
      apply (add_le_add (add_le_add (D j) C) E).trans
      convert add_le_add (le_refl Z) (mul_le_mul_of_nonneg_right rate₂ hv) using 1; dsimp only [V]; ring
    · have A := seed_diff (j:=p.h*p.ν/4) (ξ:=z.2.2) (ξ':=z'.2.2) (neg_le_neg hy) (neg_le_neg hy')
      have C : |p.h*p.ν/4|≤p.h := by
        rw [abs_of_nonneg (by positivity [p.νbox.1])]
        nlinarith only [mul_le_mul_of_nonneg_left p.νbox.2 hh.le,hh.le]
      have E := mul_le_mul C (mul_le_mul_of_nonneg_left ES wpos) (mul_nonneg wpos (abs_nonneg _)) hh.le
      change |seedStep _ _ _-seedStep _ _ _|≤_
      dsimp only [w] at E
      apply A.trans
      apply (add_le_add Ξ E).trans
      convert add_le_add (le_refl Z) (mul_le_mul_of_nonneg_right rate₃ hv) using 1; dsimp only [V]; ring

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

lemma orbit_variation (p : AuxData) (x y : ℕ→CoreRead) (z : ColdState) (T : ℕ) {Q K : ℝ}
    (hr : 2000*Real.log p.h≤Q) (hT : (T:ℝ)*p.g^2≤p.h) (hK : 0≤K)
    (zs : ∀ j,Q+33≤z.1 j) (zD : ∀ j,z.2.1 j=0) (zξ : 0≤z.2.2)
    (XA : ∀ t<T,16*(Q+64)≤(x t).1) (XB : ∀ t<T,∀ j,|(x t).2 j|≤1)
    (YA : ∀ t<T,16*(Q+64)≤(y t).1) (YB : ∀ t<T,∀ j,|(y t).2 j|≤1)
    (xy : ∀ t<T,‖x t-y t‖≤K) :
    ∀ t≤T,‖trajectory p x z t-trajectory p y z t‖≤K := by
  have X := orbit_cold p x z T hr hT zs zD zξ XA XB
  have Y := orbit_cold p y z T hr hT zs zD zξ YA YB
  have hC := tail_cost T p.hpos p.gpos hT
  have hh : 0<p.h := by linarith only [p.hpos]
  have g2 : p.g^2≤1 := pow_le_one₀ p.gpos.le p.gmax
  have Q0 : 0≤Q := (mul_nonneg (by norm_num : 0≤(2000:ℝ))
    (Real.log_nonneg (by linarith only [p.hpos] : 1≤p.h))).trans hr
  let W := fun t => ‖trajectory p x z t-trajectory p y z t‖
  let d := p.g^2/p.h^1970
  have pd : 0≤d := by dsimp only [d];positivity
  have start : W 0≤0 := by simp [W,trajectory]
  have step (t) (ht : t<T) : W (t+1)≤W t+d*(K+W t) := by
    obtain ⟨XU,XS,XD⟩ := X t ht.le
    obtain ⟨YU,YS,YD⟩ := Y t ht.le
    have xl := readout p (x t) _ Q0 (XA t ht) XU (XB t ht) (fun j => (XD j).2.trans g2) XS
    have yl := readout p (y t) _ Q0 (YA t ht) YU (YB t ht) (fun j => (YD j).2.trans g2) YS
    exact step_lip p _ _ _ _ hr hK (norm_nonneg _) xl.1 yl.1 (fun j => (XD j).2.trans g2)
      (fun j => (YD j).2) xl.2 yl.2 (xy t ht) le_rfl
  have S := envelope W pd hK (show (0:ℝ)≤0 from le_rfl) start (by dsimp only [d]; linarith only [hC.2]) step
  intro t ht
  have Cl : 2*d*(t:ℝ)≤1 := (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (mul_nonneg (by norm_num) pd)).trans hC.2
  have Z := mul_le_mul_of_nonneg_right Cl hK
  exact (S t ht).trans (by linarith only [Z])

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

noncomputable def translate (z : ColdState) (U : Bool→ℝ) (ξ : ℝ) : ColdState :=
  (fun j => z.1 j+U j,z.2.1,z.2.2+ξ)

noncomputable def rawShift (p : AuxData) (x : CoreRead) (U : Bool→ℝ) (ξ : ℝ) : CoreRead :=
  let B := fun j => U j/(128*p.g)-2*(p.θ j true+p.θ j false)*U j
  (x.1+8*p.g₀*(ξ+B true+B false),fun j => x.2 j+U j/32)

lemma offset_logits (p : AuxData) (x : CoreRead) (z : ColdState) (U : Bool→ℝ) (ξ : ℝ) :
    (∀ j,moverBias x (translate z U ξ) j=moverBias (rawShift p x U ξ) z j) ∧
      scoreSeed p x (translate z U ξ)=scoreSeed p (rawShift p x U ξ) z := by
  have gp := p.gpos
  have gp₀ := p.gpos.trans_le p.gframe.1
  constructor
  · intro j;unfold moverBias rawShift translate;ring
  · unfold scoreSeed seedPair translate rawShift
    dsimp only
    field_simp
    ring

lemma offset_state (p : AuxData) (x : CoreRead) (z : ColdState) (U : Bool→ℝ) (ξ : ℝ) :
    advance p x (translate z U ξ)=translate (advance p (rawShift p x U ξ) z) U ξ := by
  obtain ⟨b,y⟩ := offset_logits p x z U ξ
  unfold advance
  dsimp only
  simp_rw [b,y]
  apply Prod.ext
  · funext j;change slowStep _ _ (z.1 j+U j) _ _ _=_+U j
    unfold slowStep
    change (z.1 j+U j)+_*mass _ (z.2.1 j)+_=(z.1 j+_*mass _ (z.2.1 j)+_)+U j
    ring
  · apply Prod.ext
    · rfl
    · change seedStep _ (z.2.2+ξ) _=_+ξ
      unfold seedStep;ring

lemma offset_orbit (p : AuxData) (x : ℕ→CoreRead) (z : ColdState) (U : Bool→ℝ) (ξ : ℝ) (t : ℕ) :
    trajectory p x (translate z U ξ) t =
      translate (trajectory p (fun s => rawShift p (x s) U ξ) z t) U ξ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [trajectory,ih,offset_state]

lemma offset_charge (p : AuxData) (x : ℕ→CoreRead) (z : ColdState) (G : Bool→Bool→ℝ) (U : Bool→ℝ) (ξ : ℝ)
    (t : ℕ) : charge p (x t) (trajectory p x (translate z U ξ) t) G =
      charge p (rawShift p (x t) U ξ) (trajectory p (fun s => rawShift p (x s) U ξ) z t) G := by
  rw [offset_orbit]
  obtain ⟨B,S⟩ := offset_logits p (x t) (trajectory p (fun s => rawShift p (x s) U ξ) z t) U ξ
  funext i
  rcases i with (⟨j,b⟩|⟨j,b⟩|⟨⟩)
  · change Real.sigmoid (moverBias (x t) (translate _ U ξ) j+_) = Real.sigmoid (moverBias _ _ j+_)
    rw [B j]
    rfl
  · rfl
  · simp only [charge,Sum.elim_inr,S]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

structure SeedShape where
  value : Bool→Bool→ℝ
  box : ∀ j b,|value j b|≤1/6

noncomputable def shape (p : AuxData) (v : SeedShape) : AuxData := {p with θ := v.value, θbox := v.box}

lemma shapebias (p : AuxData) (v w : SeedShape) (x : CoreRead) (z : ColdState) {K : ℝ} (hK : 0≤K)
    (main : ∀ j,|x.2 j|≤1) (od : ∀ j,|z.2.1 j|≤1) (diff : ∀ j b,|v.value j b-w.value j b|≤K) :
    |scoreSeed (shape p v) x z-scoreSeed (shape p w) x z|≤260*K := by
  let a (j b : Bool) := v.value j b-w.value j b
  have A j : |a j true+a j false|≤2*K := (abs_add_le ..).trans (by linarith only [diff j true,diff j false])
  have B j : |a j true-a j false|≤2*K := (abs_sub ..).trans (by linarith only [diff j true,diff j false])
  have q j : |seedPair (shape p v) x z j-seedPair (shape p w) x z j|≤130*K := by
    rw [show seedPair (shape p v) x z j-seedPair (shape p w) x z j=
        64*((a j true+a j false)*x.2 j)+(a j true-a j false)*z.2.1 j by unfold seedPair shape a;dsimp only;ring]
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_of_pos (by norm_num : 0<(64:ℝ))]
    have u := mul_le_mul (A j) (main j) (abs_nonneg _) (by positivity)
    have s := mul_le_mul (B j) (od j) (abs_nonneg _) (by positivity)
    linarith only [u,s]
  have e : scoreSeed (shape p v) x z-scoreSeed (shape p w) x z=
    (seedPair (shape p v) x z true-seedPair (shape p w) x z true)+(seedPair (shape p v) x z false-seedPair (shape p w) x z false) := by
    unfold scoreSeed;  dsimp only [shape]; ring
  rw [e];exact (abs_add_le ..).trans (by linarith only [q true,q false])

lemma logistic_shape (p : AuxData) (v w : SeedShape) (x : CoreRead) (z : ColdState) {K Q : ℝ} (hk : 0≤K)
    (main : ∀ j,|x.2 j|≤1) (od : ∀ j,|z.2.1 j|≤1) (diff : ∀ j b,|v.value j b-w.value j b|≤K)
    (hv : Q/p.g≤scoreSeed (shape p v) x z) (hw : Q/p.g≤scoreSeed (shape p w) x z) :
    |Real.sigmoid (-scoreSeed (shape p v) x z)-Real.sigmoid (-scoreSeed (shape p w) x z)|≤260*Real.exp (-(Q/p.g))*K := by
  have H := cold_secant (neg_le_neg hv) (neg_le_neg hw)
  rw [neg_sub_neg,abs_sub_comm (scoreSeed (shape p w) x z) (scoreSeed (shape p v) x z)] at H
  exact (H.trans (mul_le_mul_of_nonneg_left (shapebias p v w x z hk main od diff) (Real.exp_pos _).le)).trans_eq (by ring)

lemma shape_delta (h A B C D E K : ℝ) (hh : 0≤h) (hK : 0≤K) (_hE : 0≤E)
    (ha : |A|≤2*h) (hb : |A-B|≤h*K) (hc : |C-D|≤260*E*K) (hd : |D|≤E) :
    |A*C-B*D|≤521*h*E*K := by
  rw [show A*C-B*D=A*(C-D)+(A-B)*D by ring]
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  have p := mul_le_mul ha hc (abs_nonneg _) (by positivity)
  have q := mul_le_mul hb hd (abs_nonneg _) (by positivity)
  nlinarith only [p,q]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

lemma shape_step (p : AuxData) (v w : SeedShape) (x : CoreRead) (z : ColdState) {K Q : ℝ} (hk : 0≤K)
    (main : ∀ j,|x.2 j|≤1) (od : ∀ j,|z.2.1 j|≤1) (diff : ∀ j b,|v.value j b-w.value j b|≤K)
    (hv : Q/p.g≤scoreSeed (shape p v) x z) (hw : Q/p.g≤scoreSeed (shape p w) x z)
    (hr : 2000*Real.log p.h≤Q) :
    ‖advance (shape p v) x z-advance (shape p w) x z‖≤(p.g^2/p.h^1970)*K := by
  have hp : 0<p.h := by linarith only [p.hpos]
  have gpos := p.gpos
  let C (v : SeedShape) := Real.sigmoid (-scoreSeed (shape p v) x z)
  let E := Real.exp (-(Q/p.g))
  have ep : 0≤E := (Real.exp_pos _).le
  have cd : |C v-C w|≤260*E*K := logistic_shape p v w x z hk main od diff hv hw
  have dpos : |C w|≤E := by
    rw [abs_of_nonneg (Real.sigmoid_nonneg _)]
    exact risk_cap (neg_le_neg hw)
  have δ {a b : ℝ} (ha : |a|≤2*p.h) (hab : |a-b|≤p.h*K) : |a*C v-b*C w|≤(p.g^2/p.h^1970)*K := by
    have R := shape_delta p.h a b (C v) (C w) E K hp.le hk ep ha hab cd dpos
    apply R.trans
    apply mul_le_mul_of_nonneg_right _ hk
    have E8 := (scales p.hpos gpos p.gmax hr).2.2
    apply (mul_le_mul_of_nonneg_left E8 (show 0≤521*p.h by positivity)).trans
    have G : p.g^8≤p.g^2 := pow_le_pow_of_le_one gpos.le p.gmax (by norm_num)
    have H : 521≤p.h^29 := (show 521≤p.h by linarith only [p.hpos]).trans <| by
      simpa using pow_le_pow_right₀ (by linarith only [p.hpos] : 1≤p.h) (by norm_num : 1≤29)
    rw [show p.h^2000=p.h*p.h^1970*p.h^29 by ring]
    field_simp
    nlinarith only [H,pow_le_one₀ gpos.le p.gmax (n:=6)]
  have α : p.h*p.ν≤p.h := by simpa using mul_le_mul_of_nonneg_left p.νbox.2 hp.le
  have sf : |2*p.h*p.g*p.ν|≤2*p.h := by
    rw [abs_of_nonneg (by positivity [p.νbox.1,p.gpos])]
    have J := mul_le_mul p.gmax p.νbox.2 p.νbox.1 (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left J hp.le]
  have pf : |p.h*p.ν/4|≤2*p.h := by rw [abs_of_nonneg (by positivity [p.νbox.1])];linarith only [α,hp]
  have zz (a : ℝ) : |a-a|≤p.h*K := by simp;positivity
  have nonneg : 0≤(p.g^2/p.h^1970)*K := by positivity
  apply norm_prod_le_iff.mpr
  constructor
  · apply (pi_norm_le_iff_of_nonneg nonneg).mpr
    intro j
    change |(_+_+(2*p.h*p.g*p.ν)*(C v))-(_+_+(2*p.h*p.g*p.ν)*(C w))|≤_
    dsimp only [shape]
    rw [add_sub_add_left_eq_sub];exact δ sf (zz _)
  · apply norm_prod_le_iff.mpr
    constructor
    · apply (pi_norm_le_iff_of_nonneg nonneg).mpr
      intro j
      let a (v : SeedShape) := p.h*p.ν*(v.value j true-v.value j false)/2
      have A : |a v|≤2*p.h := by
        unfold a
        rw [abs_div,abs_mul,abs_of_nonneg (mul_nonneg hp.le p.νbox.1),abs_of_pos (by norm_num : (0:ℝ)<2)]
        have dv : |v.value j true-v.value j false|≤1/3 := (θsum (shape p v) j).2
        have B := mul_le_mul α dv (abs_nonneg _) hp.le
        linarith only [B,hp]
      have d : |a v-a w|≤p.h*K := by
        rw [show a v-a w=p.h*p.ν*((v.value j true-w.value j true)-(v.value j false-w.value j false))/2 by dsimp only [a];ring]
        rw [abs_div,abs_mul,abs_of_nonneg (mul_nonneg hp.le p.νbox.1),abs_of_pos (by norm_num : (0:ℝ)<2)]
        have B := (abs_sub ..).trans (add_le_add (diff j true) (diff j false))
        have M := mul_le_mul α B (abs_nonneg _) hp.le
        linarith only [M]
      change |(_+(a v)*(C v))-(_+(a w)*(C w))|≤_
      dsimp only [shape]
      rw [add_sub_add_left_eq_sub];exact δ A d
    · change |(_+(p.h*p.ν/4)*(C v))-(_+(p.h*p.ν/4)*(C w))|≤_
      rw [add_sub_add_left_eq_sub];exact δ pf (zz _)

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

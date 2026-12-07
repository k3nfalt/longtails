import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdShapeStep

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

lemma two_orbits (p : AuxData) (v w : SeedShape) (x y : ℕ→CoreRead) (z : ColdState) (T : ℕ) {Q K : ℝ}
    (hr : 2000*Real.log p.h≤Q) (hT : (T:ℝ)*p.g^2≤p.h) (hK : 0≤K)
    (zs : ∀ j,Q+33≤z.1 j) (zD : ∀ j,z.2.1 j=0) (zξ : 0≤z.2.2)
    (XA : ∀ t<T,16*(Q+64)≤(x t).1) (XB : ∀ t<T,∀ j,|(x t).2 j|≤1)
    (YA : ∀ t<T,16*(Q+64)≤(y t).1) (YB : ∀ t<T,∀ j,|(y t).2 j|≤1)
    (xy : ∀ t<T,‖x t-y t‖≤K) (param : ∀ j b,|v.value j b-w.value j b|≤K) :
    ∀ t≤T,‖trajectory (shape p v) x z t-trajectory (shape p w) y z t‖≤2*K := by
  let pv := shape p v
  let pw := shape p w
  let d := p.g^2/p.h^1970
  have hh : 0<p.h := by linarith only [p.hpos]
  have pd : 0≤d := by dsimp only [d];positivity
  have Q0 : 0≤Q := (mul_nonneg (by norm_num : 0≤(2000:ℝ)) (Real.log_nonneg (by linarith only [p.hpos] : 1≤p.h))).trans hr
  let runX := trajectory pv x z
  let runY := trajectory pw y z
  let W := fun t => ‖runX t-runY t‖
  have X := orbit_cold pv x z T hr hT zs zD zξ XA XB
  have Y := orbit_cold pw y z T hr hT zs zD zξ YA YB
  have g2 : p.g^2≤1 := pow_le_one₀ p.gpos.le p.gmax
  have step (t) (ht : t<T) : W (t+1)≤W t+d*(2*K+W t) := by
    obtain ⟨XU,XS,XD⟩ := X t ht.le
    obtain ⟨YU,YS,YD⟩ := Y t ht.le
    have xn (j) : |(runX t).2.1 j|≤1 := (XD j).2.trans g2
    have yn (j) : |(runY t).2.1 j|≤1 := (YD j).2.trans g2
    have xr := readout pv (x t) (runX t) Q0 (XA t ht) XU (XB t ht) xn XS
    have yr := readout pv (y t) (runY t) Q0 (YA t ht) YU (YB t ht) yn YS
    have yr' := readout pw (y t) (runY t) Q0 (YA t ht) YU (YB t ht) yn YS
    have a := step_lip pv (x t) (y t) (runX t) (runY t) hr hK (norm_nonneg _) xr.1 yr.1 xn (fun j => (YD j).2)
      xr.2 yr.2 (xy t ht) le_rfl
    have b := shape_step p v w (y t) (runY t) hK (YB t ht) yn param yr.2 yr'.2 hr
    have H := norm_sub_le_norm_sub_add_norm_sub (advance pv (x t) (runX t)) (advance pv (y t) (runY t)) (advance pw (y t) (runY t))
    change W (t+1)≤_ at H
    change _≤W t+d*(K+W t) at a
    change _≤d*K at b
    exact H.trans ((add_le_add a b).trans_eq (by ring))
  have hW : W 0≤0 := by simp only [W,runX,runY,trajectory,sub_self,norm_zero,le_refl]
  have hc := tail_cost T p.hpos p.gpos hT
  have S := envelope W pd (show 0≤2*K by linarith only [hK]) (show (0:ℝ)≤0 from le_rfl) hW (by dsimp only [d];linarith only [hc.2]) step
  intro t ht
  have C := (mul_le_mul_of_nonneg_left (show (t:ℝ)≤T by exact_mod_cast ht) (show 0≤2*d by positivity)).trans hc.2
  apply (S t ht).trans
  nlinarith only [mul_le_mul_of_nonneg_right C hK]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

lemma charge_shape (p : AuxData) (v w : SeedShape) (x : CoreRead) (z : ColdState) (G : Bool→Bool→ℝ) {K Q : ℝ}
    (hr : 2000*Real.log p.h≤Q) (hk : 0≤K) (main : ∀ j,|x.2 j|≤1) (od : ∀ j,|z.2.1 j|≤1)
    (diff : ∀ j b,|v.value j b-w.value j b|≤K) (hv : Q/p.g≤scoreSeed (shape p v) x z) (hw : Q/p.g≤scoreSeed (shape p w) x z)
    (i : WeakSite) : |charge (shape p v) x z G i-charge (shape p w) x z G i|≤(260/p.h^2000)*K := by
  have hh : 0<p.h := by linarith only [p.hpos]
  rcases i with (⟨j,b⟩|⟨j,b⟩|⟨⟩)
  · change |((moverLogit x z j b).sigmoid)-(moverLogit x z j b).sigmoid|≤_;simp;positivity
  · change |(-(G j b)).sigmoid-(-(G j b)).sigmoid|≤_;simp;positivity
  · change |_/p.g-_/p.g|≤_
    rw [←sub_div,abs_div,abs_of_pos p.gpos,div_le_iff₀ p.gpos]
    have H := logistic_shape p v w x z hk main od diff hv hw
    have E := (scales p.hpos p.gpos p.gmax hr).2.2
    have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left E (show 0≤(260:ℝ) by norm_num)) hk
    apply (H.trans m).trans
    have G8 : p.g^8≤p.g := by simpa using pow_le_pow_of_le_one p.gpos.le p.gmax (by norm_num : 1≤8)
    have m' := mul_le_mul_of_nonneg_right G8 (show 0≤(260/p.h^2000)*K by positivity)
    convert m' using 1 <;> ring

lemma coupled_charge (p : AuxData) (v w : SeedShape) (x y : ℕ→CoreRead) (z : ColdState)
    (G H : ℕ→Bool→Bool→ℝ) (T : ℕ) {Q K : ℝ}
    (hr : 2000*Real.log p.h≤Q) (hT : (T:ℝ)*p.g^2≤p.h) (hK : 0≤K)
    (zs : ∀ j,Q+33≤z.1 j) (zD : ∀ j,z.2.1 j=0) (zξ : 0≤z.2.2)
    (XA : ∀ t<T,16*(Q+64)≤(x t).1) (XB : ∀ t<T,∀ j,|(x t).2 j|≤1)
    (YA : ∀ t<T,16*(Q+64)≤(y t).1) (YB : ∀ t<T,∀ j,|(y t).2 j|≤1)
    (xy : ∀ t<T,‖x t-y t‖≤K) (param : ∀ j b,|v.value j b-w.value j b|≤K)
    (Gpos : ∀ t<T,∀ j b,Q≤G t j b) (Hpos : ∀ t<T,∀ j b,Q≤H t j b)
    (GH : ∀ t<T,∀ j b,|G t j b-H t j b|≤64*K) :
    ∀ t<T,∀ i,|charge (shape p v) (x t) (trajectory (shape p v) x z t) (G t) i-
      charge (shape p w) (y t) (trajectory (shape p w) y z t) (H t) i|≤(400/p.h^2000)*K := by
  have Z := two_orbits p v w x y z T hr hT hK zs zD zξ XA XB YA YB xy param
  have X := orbit_cold (shape p v) x z T hr hT zs zD zξ XA XB
  have Y := orbit_cold (shape p w) y z T hr hT zs zD zξ YA YB
  have hh : 0<p.h := by linarith only [p.hpos]
  have Q0 := (mul_nonneg (by norm_num : 0≤(2000:ℝ)) (Real.log_nonneg (by linarith only [p.hpos] : 1≤p.h))).trans hr
  have g2 : p.g^2≤1 := pow_le_one₀ p.gpos.le p.gmax
  intro t ht i
  let zx := trajectory (shape p v) x z t
  let zy := trajectory (shape p w) y z t
  obtain ⟨UX,SX,DX⟩ := X t ht.le
  obtain ⟨UY,SY,DY⟩ := Y t ht.le
  have xx (j) : |zx.2.1 j|≤1 := (DX j).2.trans g2
  have yy (j) : |zy.2.1 j|≤1 := (DY j).2.trans g2
  have rx := readout (shape p v) (x t) zx Q0 (XA t ht) UX (XB t ht) xx SX
  have ry := readout (shape p v) (y t) zy Q0 (YA t ht) UY (YB t ht) yy SY
  have ry' := readout (shape p w) (y t) zy Q0 (YA t ht) UY (YB t ht) yy SY
  have zz : ‖zx-zy‖≤2*K := Z t ht.le
  have z' := norm_prod_le_iff.mp zz
  have w' := norm_prod_le_iff.mp z'.2
  have xx' := norm_prod_le_iff.mp (xy t ht)
  have K' : K≤2*K := by linarith
  have c := charge_lip (shape p v) (x t) (y t) zx zy (G t) (H t) hr (show 0≤2*K by linarith)
    (Gpos t ht) (Hpos t ht) (fun j b => (GH t ht j b).trans (by linarith)) rx.1 ry.1 xx yy rx.2 ry.2
    (xx'.1.trans K') (fun j => ((norm_le_pi_norm _ j).trans xx'.2).trans K')
    (fun j => (norm_le_pi_norm _ j).trans z'.1) (fun j => (norm_le_pi_norm _ j).trans w'.1) w'.2 i
  have d := charge_shape p v w (y t) zy (H t) hr hK (YB t ht) yy param ry.2 ry'.2 i
  have J := abs_sub_le (charge (shape p v) (x t) zx (G t) i) (charge (shape p v) (y t) zy (H t) i) (charge (shape p w) (y t) zy (H t) i)
  change _≤(64/p.h^2000)*(2*K) at c
  apply J.trans ((add_le_add c d).trans _)
  have nn : 0≤K/p.h^2000 := by positivity
  simp only [div_eq_mul_inv] at nn ⊢
  nlinarith only [nn]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

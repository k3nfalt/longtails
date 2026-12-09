import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdShapeCharge
import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdShapeStep
import LongTails.Proofs.SeparableLogisticExtremeMargin.PostFeedback

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def aggregate (β : WeakSite→Channel E) (w : WeakSite→ℝ) : Channel E := ∑ i,w i • β i

lemma count_weak : Fintype.card WeakSite=9 := by decide

lemma aggregate_bound (β : WeakSite→Channel E) (w : WeakSite→ℝ) {h K : ℝ}
    (_hh : 0≤h) (hK : 0≤K) (hb : ∀ i,‖β i‖≤1024*h) (hw : ∀ i,|w i|≤K) :
    ‖aggregate β w‖≤9*1024*h*K := by
  have S := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul (hw i) (hb i) (norm_nonneg _) hK
  simp only [Finset.sum_const,Finset.card_univ,count_weak,nsmul_eq_mul,Nat.cast_ofNat] at S
  have N := norm_sum_le (Finset.univ : Finset WeakSite) (fun i => w i • β i)
  simp only [norm_smul,Real.norm_eq_abs] at N
  exact N.trans (S.trans_eq (by ring))

lemma aggregate_diff (β : WeakSite→Channel E) (w v : WeakSite→ℝ) :
    aggregate β w-aggregate β v=aggregate β (w-v) := by
  unfold aggregate
  rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (sub_smul (w i) (v i) (β i)).symm

lemma budget_small {h : ℝ} (hh : 1024≤h) :
    9*1024*h*(1/h^2000)≤1/h^130 ∧ 9*1024*h*(64/h^2000)≤1/h^30 := by
  have hp : 0<h := by linarith only [hh]
  have h1 : 1≤h := by linarith only [hh]
  have n : (589824:ℝ)≤h^2 := by nlinarith only [mul_le_mul hh hh (by norm_num) hp.le]
  constructor
  · rw [show h^2000=h^130*(h*h^1869) by ring]
    field_simp
    nlinarith only [pow_le_pow_right₀ h1 (by norm_num : 2≤1869),n]
  · rw [show h^2000=h^30*(h*h^1969) by ring]
    field_simp
    nlinarith only [pow_le_pow_right₀ h1 (by norm_num : 2≤1969),n]

noncomputable def sign (b : Bool) : ℝ := if b then 1 else -1
noncomputable def slot (j : Bool) (a : ℝ) : Bool→ℝ := fun i => if i=j then a else 0

noncomputable def physicalPulse (p : AuxData) (ρ l νGate : ℝ) (v : E) : WeakSite→Channel E :=
  Sum.elim (fun j => ((0,0),slot j.1 (-(p.h*p.μ/256))))
    (Sum.elim (fun j => ((-(p.h*ρ^2*l*νGate), (-(p.h*ρ*sign j.1*νGate)) • v),
      slot j.1 (-(p.h*νGate*sign j.2/512))))
      (fun _ => ((-(p.g*p.h*ρ^2*p.ν/(8*p.g₀)),0),
        fun j => -(p.g*p.h*p.ν*(p.θ j true+p.θ j false)/128))))

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma pulse_bound (p : AuxData) (ρ l νG : ℝ) (v : E) (hρ : |ρ|≤1) (hl : |l|≤4)
    (hn : νG∈Set.Icc (0:ℝ) 1) (hv : ‖v‖≤1) : ∀ i,‖physicalPulse p ρ l νG v i‖≤1024*p.h := by
  have hh : 0≤p.h := by linarith only [p.hpos]
  have h0 : 0≤1024*p.h := by positivity
  have SH (j) : |sign j|=1 := by cases j <;> norm_num [sign]
  have β {j a} (h : |a|≤1024*p.h) : ‖slot j a‖≤1024*p.h := by
    apply (pi_norm_le_iff_of_nonneg h0).mpr
    intro i;dsimp only [slot];split_ifs
    · exact h
    · simpa using h0
  have hμ := mul_le_of_le_one_right hh p.μbox.2
  have hν := mul_le_of_le_one_right hh p.νbox.2
  have hνG := mul_le_of_le_one_right hh hn.2
  have hn' : |νG|≤1 := by simpa only [abs_of_nonneg hn.1] using hn.2
  have ρ2 : |ρ^2|≤1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) hρ
  intro i
  rcases i with (⟨j,b⟩|⟨j,b⟩|⟨⟩)
  · change ‖(((0:ℝ),(0:E)),slot j (-(p.h*p.μ/256)))‖≤_
    apply norm_prod_le_iff.mpr
    constructor
    · simpa using h0
    · apply β
      rw [abs_neg,abs_of_nonneg (by positivity [p.μbox.1])]
      linarith only [hμ,hh]
  · show ‖((-(p.h*ρ^2*l*νG), (-(p.h*ρ*sign j*νG)) • v),
        slot j (-(p.h*νG*sign b/512)))‖ ≤ _
    apply norm_prod_le_iff.mpr
    constructor
    · apply norm_prod_le_iff.mpr
      constructor
      · rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_mul,abs_mul,abs_of_nonneg hh]
        have H := mul_le_mul (mul_le_mul (mul_le_of_le_one_right hh ρ2) hl (abs_nonneg _) hh) hn'
          (abs_nonneg _) (by positivity)
        linarith only [H,hh]
      · rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_mul,abs_mul,abs_mul,abs_of_nonneg hh,SH,mul_one]
        have H := mul_le_mul (mul_le_mul (mul_le_of_le_one_right hh hρ) hn' (abs_nonneg _) hh) hv (norm_nonneg v) (by positivity)
        linarith only [H,hh]
    · apply β
      rw [abs_neg,abs_div,abs_mul,SH,abs_of_nonneg (mul_nonneg hh hn.1),abs_of_pos (by norm_num : (0:ℝ)<512),mul_one]
      linarith only [hνG,hh]
  · show ‖((-(p.g*p.h*ρ^2*p.ν/(8*p.g₀)),(0:E)),fun j => -(p.g*p.h*p.ν*(p.θ j true+p.θ j false)/128))‖ ≤ _
    apply norm_prod_le_iff.mpr
    constructor
    · apply norm_prod_le_iff.mpr
      constructor
      · have gp₀ := p.gpos.trans_le p.gframe.1
        rw [Real.norm_eq_abs,abs_neg,abs_div,abs_mul,abs_mul,abs_of_nonneg (mul_nonneg p.gpos.le hh),abs_of_nonneg p.νbox.1,
          abs_of_pos (by positivity : 0<8*p.g₀)]
        apply (div_le_iff₀ (by positivity)).mpr
        have H := mul_le_mul (mul_le_of_le_one_right (mul_nonneg p.gpos.le hh) ρ2) p.νbox.2 p.νbox.1 (mul_nonneg p.gpos.le hh)
        nlinarith only [H,mul_le_mul_of_nonneg_right p.gframe.1 hh,mul_nonneg gp₀.le hh]
      · simpa using h0
    · apply (pi_norm_le_iff_of_nonneg h0).mpr
      intro j
      rw [Real.norm_eq_abs,abs_neg,abs_div,abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg p.gpos.le hh) p.νbox.1),
        abs_of_pos (by norm_num : (0:ℝ)<128)]
      have H := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right p.gmax hh) p.νbox.2 p.νbox.1 (by positivity))
        (θsum p j).1 (abs_nonneg _) (by positivity)
      linarith only [H,hh]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : ℕ}

noncomputable def regenerated (p : AuxData) (z : ColdState) (β : WeakSite→Channel E)
    (x : ℕ→CoreRead) (G : ℕ→Bool→Bool→ℝ) (t : Fin T) :=
  let s := t.rev.val
  aggregate β (charge p (x s) (trajectory p x z s) (G s))

lemma regenerated_small (p : AuxData) (z : ColdState) (β : WeakSite→Channel E)
    (x : ℕ→CoreRead) (G : ℕ→Bool→Bool→ℝ) {Q : ℝ}
    (hβ : ∀ i,‖β i‖≤1024*p.h) (hr : 2000*Real.log p.h≤Q) (hT : (T:ℝ)*p.g^2≤p.h)
    (zs : ∀ j,Q+33≤z.1 j) (zD : ∀ j,z.2.1 j=0) (zξ : 0≤z.2.2)
    (XA : ∀ t<T,16*(Q+64)≤(x t).1) (XB : ∀ t<T,∀ j,|(x t).2 j|≤1)
    (hG : ∀ t<T,∀ j b,Q≤G t j b) :
    ‖(regenerated p z β x G : Fin T→Channel E)‖≤1/p.h^130 := by
  have hh : 0<p.h := by linarith only [p.hpos]
  have Q0 : 0≤Q := (mul_nonneg (by norm_num : 0≤(2000:ℝ)) (Real.log_nonneg (by linarith only [p.hpos] : 1≤p.h))).trans hr
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro t
  let s := t.rev.val
  have st : s<T := t.rev.isLt
  obtain ⟨U,ξ,D⟩ := orbit_cold p x z T hr hT zs zD zξ XA XB s st.le
  have d : ∀ j,|(trajectory p x z s).2.1 j|≤1 := fun j => (D j).2.trans (pow_le_one₀ p.gpos.le p.gmax)
  have R := readout p (x s) _ Q0 (XA s st) U (XB s st) d ξ
  exact (aggregate_bound β _ hh.le (by positivity) hβ (charge_size p _ _ _ hr R.1 d R.2 (hG s st))).trans
    (budget_small p.hpos).1

lemma regenerated_lip (p : AuxData) (z : ColdState) (β : WeakSite→Channel E)
    (x y : ℕ→CoreRead) (G G' : ℕ→Bool→Bool→ℝ) {Q K : ℝ}
    (hβ : ∀ i,‖β i‖≤1024*p.h) (hr : 2000*Real.log p.h≤Q) (hT : (T:ℝ)*p.g^2≤p.h) (hK : 0≤K)
    (zs : ∀ j,Q+33≤z.1 j) (zD : ∀ j,z.2.1 j=0) (zξ : 0≤z.2.2)
    (XA : ∀ t<T,16*(Q+64)≤(x t).1) (XB : ∀ t<T,∀ j,|(x t).2 j|≤1)
    (YA : ∀ t<T,16*(Q+64)≤(y t).1) (YB : ∀ t<T,∀ j,|(y t).2 j|≤1)
    (xy : ∀ t<T,‖x t-y t‖≤K)
    (GA : ∀ t<T,∀ j b,Q≤G t j b) (GB : ∀ t<T,∀ j b,Q≤G' t j b)
    (GG : ∀ t<T,∀ j b,|G t j b-G' t j b|≤64*K) :
    ‖(regenerated p z β x G : Fin T→Channel E)-regenerated p z β y G'‖≤(1/p.h^30)*K := by
  have hh : 0<p.h := by linarith only [p.hpos]
  have Q0 : 0≤Q := (mul_nonneg (by norm_num : 0≤(2000:ℝ)) (Real.log_nonneg (by linarith only [p.hpos] : 1≤p.h))).trans hr
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro t
  let s := t.rev.val
  have st : s<T := t.rev.isLt
  obtain ⟨U,ξ,D⟩ := orbit_cold p x z T hr hT zs zD zξ XA XB s st.le
  obtain ⟨U',ξ',D'⟩ := orbit_cold p y z T hr hT zs zD zξ YA YB s st.le
  have d : ∀ j,|(trajectory p x z s).2.1 j|≤1 := fun j => (D j).2.trans (pow_le_one₀ p.gpos.le p.gmax)
  have d' : ∀ j,|(trajectory p y z s).2.1 j|≤1 := fun j => (D' j).2.trans (pow_le_one₀ p.gpos.le p.gmax)
  have R := readout p (x s) _ Q0 (XA s st) U (XB s st) d ξ
  have R' := readout p (y s) _ Q0 (YA s st) U' (YB s st) d' ξ'
  have V := orbit_variation p x y z T hr hT hK zs zD zξ XA XB YA YB xy s st.le
  let u := trajectory p x z s
  let v := trajectory p y z s
  have S : ‖u-v‖≤K := V
  have Z := norm_prod_le_iff.mp S
  have Z' := norm_prod_le_iff.mp Z.2
  have C := norm_prod_le_iff.mp (xy s st)
  have H := charge_lip p (x s) (y s) u v (G s) (G' s) hr hK (GA s st) (GB s st) (GG s st)
    R.1 R'.1 d d' R.2 R'.2 C.1 (fun j => (norm_le_pi_norm ((x s-y s).2) j).trans C.2)
    (fun j => (norm_le_pi_norm ((u-v).1) j).trans Z.1) (fun j => (norm_le_pi_norm ((u-v).2.1) j).trans Z'.1) Z'.2
  change ‖aggregate β (charge p (x s) u (G s))-aggregate β (charge p (y s) v (G' s))‖≤_
  rw [aggregate_diff]
  have B := aggregate_bound β _ hh.le (by positivity) hβ H
  apply B.trans
  have L := mul_le_mul_of_nonneg_right (budget_small p.hpos).2 hK
  linarith only [L]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : ℕ}

noncomputable def sample (u : Fin (T+1)→Channel E) (s : ℕ) :=
  if h : s<T then u (Fin.rev (⟨s,h⟩ : Fin T)).succ else (0:Channel E)

omit [InnerProductSpace ℝ E] in
lemma sample_norm (u : Fin (T+1)→Channel E) (s : ℕ) : ‖sample u s‖≤‖u‖ := by
  unfold sample;split_ifs
  · exact norm_le_pi_norm ..
  · simp

omit [InnerProductSpace ℝ E] in
lemma sample_gap (u v : Fin (T+1)→Channel E) (s : ℕ) : ‖sample u s-sample v s‖≤‖u-v‖ := by
  unfold sample;split_ifs
  · exact norm_le_pi_norm (u-v) _
  · simp

noncomputable def rawRead (A : ℕ→ℝ) (u : Fin (T+1)→Channel E) (s : ℕ) : CoreRead :=
  (A s+(sample u s).1.1,(sample u s).2)

noncomputable def gateRead (G : ℕ→Bool→Bool→ℝ) (l ρ : ℝ) (v : E)
    (u : Fin (T+1)→Channel E) (s : ℕ) (j b : Bool) :=
  G s j b+l*(sample u s).1.1+sign j*⟪v,(sample u s).1.2⟫/ρ+16*sign b*(sample u s).2 j

omit [InnerProductSpace ℝ E] in
lemma raw_lip (A : ℕ→ℝ) (u v : Fin (T+1)→Channel E) (s : ℕ) :
    ‖rawRead A u s-rawRead A v s‖≤‖u-v‖ := by
  have H := norm_prod_le_iff.mp (sample_gap u v s)
  have C := norm_prod_le_iff.mp H.1
  apply norm_prod_le_iff.mpr
  refine ⟨?_,H.2⟩
  change |A s+(sample u s).1.1-(A s+(sample v s).1.1)|≤_
  rw [add_sub_add_left_eq_sub]
  exact C.1

lemma gate_lip (G : ℕ→Bool→Bool→ℝ) (l ρ : ℝ) (v : E) (u u' : Fin (T+1)→Channel E)
    (hl : |l|≤4) (hρ : 1/2≤ρ) (hv : ‖v‖≤1) (s : ℕ) (j b : Bool) :
    |gateRead G l ρ v u s j b-gateRead G l ρ v u' s j b|≤64*‖u-u'‖ := by
  have H := norm_prod_le_iff.mp (sample_gap u u' s)
  have C := norm_prod_le_iff.mp H.1
  let z := sample u s-sample u' s
  let K := ‖u-u'‖
  have K0 : 0≤K := norm_nonneg _
  have SH (j) : |sign j|=1 := by cases j <;> norm_num [sign]
  have N : |⟪v,z.1.2⟫|≤K := (abs_real_inner_le_norm ..).trans ((mul_le_mul hv C.2 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have B := (norm_le_pi_norm z.2 j).trans H.2
  have R : |sign j*⟪v,z.1.2⟫/ρ|≤2*K := by
    rw [abs_div,abs_mul,SH,one_mul,abs_of_pos (by linarith only [hρ] : 0<ρ),div_le_iff₀ (by linarith only [hρ])]
    nlinarith only [N,mul_le_mul_of_nonneg_right hρ K0]
  have L : |l*z.1.1|≤4*K := by rw [abs_mul];exact mul_le_mul hl C.1 (abs_nonneg _) (by norm_num)
  have F : |16*sign b*z.2 j|≤16*K := by
    rw [abs_mul,abs_mul,SH,abs_of_pos (by norm_num : (0:ℝ)<16),mul_one]
    exact mul_le_mul_of_nonneg_left B (by norm_num)
  have eq : gateRead G l ρ v u s j b-gateRead G l ρ v u' s j b=
      l*z.1.1+sign j*⟪v,z.1.2⟫/ρ+16*sign b*z.2 j := by
    unfold gateRead z
    change _=l*((sample u s).1.1-(sample u' s).1.1)+sign j*⟪v,(sample u s).1.2-(sample u' s).1.2⟫/ρ+
      16*sign b*((sample u s).2 j-(sample u' s).2 j)
    rw [inner_sub_right];ring
  rw [eq]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add L R)) F).trans (by linarith only [K0]))

noncomputable def field (p : AuxData) (z : ColdState) (ρ l νG : ℝ) (v : E) (A : ℕ→ℝ) (G : ℕ→Bool→Bool→ℝ)
    (u : Fin (T+1)→Channel E) : Fin T→Channel E :=
  regenerated p z (physicalPulse p ρ l νG v) (rawRead A u) (gateRead G l ρ v u)

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : ℕ}

lemma read_box (A : ℕ→ℝ) (G : ℕ→Bool→Bool→ℝ) (l ρ : ℝ) (v : E) (u : Fin (T+1)→Channel E) {Q : ℝ}
    (hu : ‖u‖≤1) (hl : |l|≤4) (hρ : 1/2≤ρ) (hv : ‖v‖≤1)
    (ha : ∀ t<T,16*(Q+64)+1≤A t) (hg : ∀ t<T,∀ j b,Q+64≤G t j b) :
    (∀ s<T,16*(Q+64)≤(rawRead A u s).1) ∧ (∀ s<T,∀ j,|(rawRead A u s).2 j|≤1) ∧
      ∀ s<T,∀ j b,Q≤gateRead G l ρ v u s j b := by
  have N (s) := norm_prod_le_iff.mp ((sample_norm u s).trans hu)
  constructor
  · intro s hs
    have a : |(sample u s).1.1|≤1 := (norm_prod_le_iff.mp (N s).1).1
    dsimp only [rawRead]
    linarith only [ha s hs,(abs_le.mp a).1]
  constructor
  · intro s _ j
    exact (norm_le_pi_norm (sample u s).2 j).trans (N s).2
  · intro s hs j b
    have z : sample (0:Fin (T+1)→Channel E) s=0 := by simp [sample]
    have eq : gateRead G l ρ v (0:Fin (T+1)→Channel E) s j b=G s j b := by
      simp [gateRead,z]
    have H := gate_lip G l ρ v u (0:Fin (T+1)→Channel E) hl hρ hv s j b
    rw [eq,sub_zero] at H
    linarith only [hg s hs j b,(abs_le.mp H).1,hu]

lemma field_size (p : AuxData) (z : ColdState) (ρ l νG : ℝ) (v : E) (A : ℕ→ℝ) (G : ℕ→Bool→Bool→ℝ)
    {Q : ℝ} (hρ : ρ∈Set.Icc (1/2:ℝ) 1) (hl : |l|≤4) (hν : νG∈Set.Icc (0:ℝ) 1) (hv : ‖v‖≤1)
    (hr : 2000*Real.log p.h≤Q) (hT : (T:ℝ)*p.g^2≤p.h) (zs : ∀ j,Q+33≤z.1 j)
    (zD : ∀ j,z.2.1 j=0) (zξ : 0≤z.2.2)
    (ha : ∀ t<T,16*(Q+64)+1≤A t) (hg : ∀ t<T,∀ j b,Q+64≤G t j b) :
    ‖field p z ρ l νG v A G (0:Fin (T+1)→Channel E)‖≤1/p.h^130 ∧
    ∀ u u' : Fin (T+1)→Channel E,‖u‖≤1 → ‖u'‖≤1 →
      ‖field p z ρ l νG v A G u-field p z ρ l νG v A G u'‖≤(1/p.h^30)*‖u-u'‖ := by
  have ρB : |ρ|≤1 := by rw [abs_of_nonneg (by linarith only [hρ.1])];exact hρ.2
  have β := pulse_bound p ρ l νG v ρB hl hν hv
  constructor
  · obtain ⟨X,B,C⟩ := read_box A G l ρ v 0 (by simp) hl hρ.1 hv ha hg
    exact regenerated_small p z _ _ _ β hr hT zs zD zξ X B C
  · intro u u' h h'
    obtain ⟨X,B,C⟩ := read_box A G l ρ v u h hl hρ.1 hv ha hg
    obtain ⟨X',B',C'⟩ := read_box A G l ρ v u' h' hl hρ.1 hv ha hg
    exact regenerated_lip p z _ _ _ _ _ β hr hT (norm_nonneg _) zs zD zξ X B X' B'
      (fun t _ => raw_lip A u u' t) C C' (fun t _ j b => gate_lip G l ρ v u u' hl hρ.1 hv t j b)

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma pulse_params (p : AuxData) (v w : SeedShape) (ρ l l' μ : ℝ) (a a' : E) (hρ : |ρ|≤1) (hμ : |μ|≤1)
    {K : ℝ} (hk : 0≤K) (hl : |l-l'|≤K) (ha : ‖a-a'‖≤K) (ht : ∀ j b,|v.value j b-w.value j b|≤K) :
    ∀ i,‖physicalPulse (shape p v) ρ l μ a i-physicalPulse (shape p w) ρ l' μ a' i‖≤p.h*K := by
  have hh : 0≤p.h := by linarith only [p.hpos]
  have nn := mul_nonneg hh hk
  have posG := p.gpos.le
  have s₂ : |ρ^2|≤1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) hρ
  have eqA : |-(p.h*ρ^2*l*μ)- -(p.h*ρ^2*l'*μ)|≤p.h*K := by
    rw [show -(p.h*ρ^2*l*μ)- -(p.h*ρ^2*l'*μ)= -(p.h*ρ^2*μ)*(l-l') by ring]
    rw [abs_mul,abs_neg,abs_mul,abs_mul,abs_of_nonneg hh]
    have H := mul_le_mul (mul_le_of_le_one_right hh s₂) hμ (abs_nonneg _) hh
    exact (mul_le_mul H hl (abs_nonneg _) (mul_nonneg hh (by norm_num))).trans_eq (by ring)
  have B (j : Bool) : |-(p.h*ρ*sign j*μ)|≤p.h := by
    rw [abs_neg,abs_mul,abs_mul,abs_mul,abs_of_nonneg hh,show |sign j|=1 by cases j <;> norm_num [sign],mul_one]
    exact (mul_le_mul (mul_le_of_le_one_right hh hρ) hμ (abs_nonneg _) hh).trans_eq (mul_one _)
  have J (j : Bool) : |v.value j true+v.value j false-(w.value j true+w.value j false)|≤2*K := by
    rw [show v.value j true+v.value j false-(w.value j true+w.value j false)=
      (v.value j true-w.value j true)+(v.value j false-w.value j false) by ring]
    exact (abs_add_le ..).trans (by linarith only [ht j true,ht j false])
  intro i
  rcases i with (⟨j,b⟩|⟨j,b⟩|⟨⟩)
  · change ‖(((0:ℝ),(0:E)),slot j (-(p.h*p.μ/256)))-(((0:ℝ),(0:E)),slot j (-(p.h*p.μ/256)))‖≤_
    simpa using nn
  · apply norm_prod_le_iff.mpr
    constructor
    · apply norm_prod_le_iff.mpr
      constructor
      · exact eqA
      · change ‖(_ : ℝ) • a-(_ : ℝ) • a'‖≤_
        dsimp only [shape]
        rw [←smul_sub,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (B j) ha (norm_nonneg _) hh
    · change ‖slot j (-(p.h*μ*sign b/512))-slot j (-(p.h*μ*sign b/512))‖≤_
      simpa using nn
  · apply norm_prod_le_iff.mpr
    constructor
    · change ‖((-(p.g*p.h*ρ^2*p.ν/(8*p.g₀)),(0:E)))-(-(p.g*p.h*ρ^2*p.ν/(8*p.g₀)),(0:E))‖≤_
      simpa using nn
    · apply (pi_norm_le_iff_of_nonneg nn).mpr
      intro j
      let L := p.g*p.h*p.ν/128
      have Lp : 0≤L := by dsimp only [L];positivity [p.νbox.1,p.gpos]
      have Lh : L≤p.h/128 := by
        dsimp only [L];apply div_le_div_of_nonneg_right _ (by norm_num)
        exact (mul_le_of_le_one_right (mul_nonneg posG hh) p.νbox.2).trans (mul_le_of_le_one_left hh p.gmax)
      change |-(p.g*p.h*p.ν*(v.value j true+v.value j false)/128)- -(p.g*p.h*p.ν*(w.value j true+w.value j false)/128)|≤_
      rw [show -(p.g*p.h*p.ν*(v.value j true+v.value j false)/128)- -(p.g*p.h*p.ν*(w.value j true+w.value j false)/128)=
        (-L)*(v.value j true+v.value j false-(w.value j true+w.value j false)) by dsimp only [L];ring,abs_mul,abs_neg,abs_of_nonneg Lp]
      exact (mul_le_mul Lh (J j) (abs_nonneg _) (by positivity)).trans (by nlinarith only [nn])

lemma aggregate_pair (B C : WeakSite→Channel E) (w v : WeakSite→ℝ) {h K : ℝ} (hh : 1024≤h) (hk : 0≤K)
    (hB : ∀ i,‖B i‖≤1024*h) (hC : ∀ i,‖B i-C i‖≤h*K) (d : ∀ i,|w i-v i|≤(400/h^2000)*K)
    (hv : ∀ i,|v i|≤1/h^2000) :
    ‖aggregate B w-aggregate C v‖≤(1/h^130)*K := by
  have hp : 0<h := by linarith only [hh]
  have H := aggregate_bound B (w-v) hp.le (show 0≤(400/h^2000)*K by positivity) hB d
  have S := aggregate_bound (B-C) v (mul_nonneg hp.le hk) (show 0≤1/h^2000 by positivity) (fun i =>
    (hC i).trans (by nlinarith only [mul_nonneg hp.le hk] : h*K≤1024*(h*K))) hv
  have eq : aggregate B w-aggregate C v=aggregate B (w-v)+aggregate (B-C) v := by
    unfold aggregate
    rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    simp only [Pi.sub_apply,sub_smul,smul_sub];abel
  rw [eq]
  apply (norm_add_le ..).trans ((add_le_add H S).trans _)
  have M : (400+1)*(9*1024:ℝ)≤h^1869 := by
    have A := pow_le_pow_right₀ (by linarith only [hh] : 1≤h) (by norm_num : 3≤1869)
    nlinarith only [A,pow_le_pow_left₀ (by norm_num : 0≤(1024:ℝ)) hh 3]
  have eqn : 1/h^130=(h^1869*h)/h^2000 := by field_simp
  rw [eqn]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right M hk]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma translated_force (p : AuxData) (v w : SeedShape) (x y : ℕ→CoreRead) (z : ColdState)
    (U : Bool→ℝ) (ξ : ℝ) (G G' : ℕ→Bool→Bool→ℝ) (T : ℕ) (ρ l l' νG : ℝ) (a a' : E)
    {Q K : ℝ} (hr : 2000*Real.log p.h≤Q) (hT : (T:ℝ)*p.g^2≤p.h) (hK : 0≤K)
    (zs : ∀ j,Q+33≤z.1 j) (zD : ∀ j,z.2.1 j=0) (zξ : 0≤z.2.2)
    (XA : ∀ t<T,16*(Q+64)≤(x t).1) (XB : ∀ t<T,∀ j,|(x t).2 j|≤1)
    (YA : ∀ t<T,16*(Q+64)≤(rawShift (shape p w) (y t) U ξ).1)
    (YB : ∀ t<T,∀ j,|(rawShift (shape p w) (y t) U ξ).2 j|≤1)
    (xy : ∀ t<T,‖x t-rawShift (shape p w) (y t) U ξ‖≤K) (param : ∀ j b,|v.value j b-w.value j b|≤K)
    (Gpos : ∀ t<T,∀ j b,Q≤G t j b) (Hpos : ∀ t<T,∀ j b,Q≤G' t j b)
    (GH : ∀ t<T,∀ j b,|G t j b-G' t j b|≤64*K)
    (ρb : |ρ|≤1) (μb : νG∈Set.Icc (0:ℝ) 1) (lb : |l|≤4) (vbox : ‖a‖≤1)
    (dl : |l-l'|≤K) (dv : ‖a-a'‖≤K) :
    ∀ t<T,‖aggregate (physicalPulse (shape p v) ρ l νG a) (charge (shape p v) (x t) (trajectory (shape p v) x z t) (G t))-
      aggregate (physicalPulse (shape p w) ρ l' νG a') (charge (shape p w) (y t) (trajectory (shape p w) y (translate z U ξ) t) (G' t))‖≤(1/p.h^130)*K := by
  let r := fun t => rawShift (shape p w) (y t) U ξ
  have H := coupled_charge p v w x r z G G' T hr hT hK zs zD zξ XA XB YA YB xy param Gpos Hpos GH
  have Y := orbit_cold (shape p w) r z T hr hT zs zD zξ YA YB
  have Q0 := (mul_nonneg (by norm_num : 0≤(2000:ℝ)) (Real.log_nonneg (by linarith only [p.hpos] : 1≤p.h))).trans hr
  have g2 : p.g^2≤1 := pow_le_one₀ p.gpos.le p.gmax
  intro t ht
  rw [offset_charge]
  let zy := trajectory (shape p w) r z t
  obtain ⟨UY,SY,DY⟩ := Y t ht.le
  have yy (j) : |zy.2.1 j|≤1 := (DY j).2.trans g2
  have read := readout (shape p w) (r t) zy Q0 (YA t ht) UY (YB t ht) yy SY
  apply aggregate_pair _ _ _ _ p.hpos hK (pulse_bound (shape p v) ρ l νG a ρb lb μb vbox)
    (pulse_params p v w ρ l l' νG a a' ρb (by simpa only [abs_of_nonneg μb.1] using μb.2) hK dl dv param) (H t ht)
  exact charge_size (shape p w) (r t) zy (G' t) hr read.1 yy read.2 (Hpos t ht)

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

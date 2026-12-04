import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdShapeEntry

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma shift_bound (p : AuxData) (x : CoreRead) (U : Bool→ℝ) (v : ℝ) {K : ℝ}
    (hk : 0≤K) (du : ∀ j,|U j|≤K) (dv : p.g*|v|≤K) : ‖rawShift p x U v-x‖≤44*K := by
  have g := p.gpos
  have gp := g.trans_le p.gframe.1
  have G : p.g₀≤2 := by linarith only [p.gframe.2,p.gmax]
  have off (j) : |8*p.g₀*(U j/(128*p.g)-2*(p.θ j true+p.θ j false)*U j)|≤12*K := by
    have t₁ : |8*p.g₀*(U j/(128*p.g))|≤K/8 := by
      rw [abs_mul,abs_of_pos (by positivity : 0<8*p.g₀),abs_div,abs_of_pos (by positivity : 0<128*p.g),←mul_div_assoc,div_le_iff₀ (by positivity)]
      have q := mul_le_mul p.gframe.2 (du j) (abs_nonneg _) (by positivity)
      nlinarith only [q]
    have t₂ : |8*p.g₀*(2*(p.θ j true+p.θ j false)*U j)|≤11*K := by
      rw [abs_mul,abs_of_pos (by positivity : 0<8*p.g₀),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have h := mul_le_mul (θsum p j).1 (du j) (abs_nonneg _) (by norm_num)
      have q := mul_le_mul G h (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      nlinarith only [q,hk]
    rw [mul_sub];exact (abs_sub ..).trans (by linarith only [t₁,t₂,hk])
  have boundV : |8*p.g₀*v|≤16*K := by
    rw [abs_mul,abs_of_pos (by positivity : 0<8*p.g₀)]
    nlinarith only [mul_le_mul_of_nonneg_right p.gframe.2 (abs_nonneg v),dv]
  apply norm_prod_le_iff.mpr
  constructor
  · change |(x.1+8*p.g₀*(v+_+_))-x.1|≤_
    rw [add_sub_cancel_left,mul_add,mul_add]
    exact ((abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))).trans (by linarith only [off true,off false,boundV,hk])
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    change |(x.2 j+U j/32)-x.2 j|≤_
    rw [add_sub_cancel_left,abs_div,abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith only [du j,hk]

lemma read_gate_parameters {T : ℕ} (G G' : ℕ→Bool→Bool→ℝ) (l l' ρ : ℝ) (v w : E)
    (u u' : Fin (T+1)→Channel E) {K M : ℝ} (hk : 0≤K) (hρ : 1/2≤ρ)
    (lmax : |l|≤4) (vmax : ‖v‖≤1) (raw : ‖u-u'‖≤K) (ut : ‖u'‖≤1)
    (vs : ‖v-w‖≤K) (ls : |l-l'|≤K) (s : ℕ) (j b : Bool) (delta : |G s j b-G' s j b|≤M) :
    |gateRead G l ρ v u s j b-gateRead G' l' ρ w u' s j b|≤M+68*K := by
  let P := sample u' s
  have ph := (sample_norm u' s).trans ut
  change ‖P‖≤1 at ph
  have a := (norm_prod_le_iff.mp (norm_prod_le_iff.mp ph).1).1
  change |P.1.1|≤1 at a
  have center := (norm_prod_le_iff.mp (norm_prod_le_iff.mp ph).1).2
  have vdiff := (abs_real_inner_le_norm (v-w) P.1.2).trans ((mul_le_of_le_one_right (norm_nonneg _) center).trans vs)
  have h0 : 0<ρ := by linarith only [hρ]
  have sgn : |sign j|=1 := by cases j <;> norm_num [sign]
  have B : |sign j*⟪v-w,P.1.2⟫/ρ|≤2*K := by
    rw [abs_div,abs_mul,sgn,one_mul,abs_of_pos h0,div_le_iff₀ h0]
    nlinarith only [vdiff,mul_le_mul_of_nonneg_right hρ hk]
  have A : |(l-l')*P.1.1|≤K := by rw [abs_mul];exact (mul_le_mul ls a (abs_nonneg _) hk).trans_eq (mul_one _)
  have eq : gateRead G l ρ v u' s j b-gateRead G' l' ρ w u' s j b=
      (G s j b-G' s j b)+(l-l')*P.1.1+sign j*⟪v-w,P.1.2⟫/ρ := by
    dsimp only [gateRead,P];rw [inner_sub_left];ring
  have par := (abs_add_le ((G s j b-G' s j b)+(l-l')*P.1.1) (sign j*⟪v-w,P.1.2⟫/ρ)).trans
    (add_le_add (abs_add_le ..) (le_refl _))
  rw [←eq] at par
  have changeU := gate_lip G l ρ v u u' lmax hρ vmax s j b
  rw [show gateRead G l ρ v u s j b-gateRead G' l' ρ w u' s j b=
    (gateRead G l ρ v u s j b-gateRead G l ρ v u' s j b)+(gateRead G l ρ v u' s j b-gateRead G' l' ρ w u' s j b) by abel]
  exact (abs_add_le ..).trans (by linarith only [par,B,A,changeU,raw,delta,hk])

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : ℕ}

structure ShootData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Q : ℝ) (T : ℕ) where
  z : ColdState
  θ : SeedShape
  l : ℝ
  v : E
  G : ℕ→Bool→Bool→ℝ
  Ubox : ∀ b,Q+33≤z.1 b
  Dzero : ∀ b,z.2.1 b=0
  seed : 0≤z.2.2
  pitch : |l|≤4
  tilt : ‖v‖≤1
  gate : ∀ t<T,∀ b j,Q+64≤G t b j

noncomputable def report (p : AuxData) {Q : ℝ} (m : ShootData E Q T) (ρ ν : ℝ) (A : ℕ→ℝ)
    (u : Fin (T+1)→Channel E) := field (shape p m.θ) m.z ρ m.l ν m.v A m.G u

lemma report_zero (p : AuxData) {Q : ℝ} (m : ShootData E Q T) {ρ ν : ℝ} (A : ℕ→ℝ)
    (u : Fin (T+1)→Channel E) (hr : 2000*Real.log p.h≤Q) (hT : (T:ℝ)*p.g^2≤p.h)
    (hb : ρ∈Set.Icc (1/2:ℝ) 1) (hn : ν∈Set.Icc (0:ℝ) 1) (hu : ‖u‖≤1)
    (ha : ∀ t<T,16*(Q+64)+1≤A t) : ‖report p m ρ ν A u‖≤1/p.h^130 := by
  obtain ⟨X,B,C⟩ := read_box A m.G m.l ρ m.v u hu m.pitch hb.1 m.tilt ha m.gate
  have β := pulse_bound (shape p m.θ) ρ m.l ν m.v (by rw [abs_of_nonneg (by linarith only [hb.1])];exact hb.2) m.pitch hn m.tilt
  exact regenerated_small (shape p m.θ) m.z _ _ _ β hr hT m.Ubox m.Dzero m.seed X B C

lemma report_stability (p : AuxData) {Q K ρ ν : ℝ} (m n : ShootData E Q T) (A : ℕ→ℝ)
    (u v : Fin (T+1)→Channel E) (hr : 2000*Real.log p.h≤Q) (hT : (T:ℝ)*p.g^2≤p.h)
    (hb : ρ∈Set.Icc (1/2:ℝ) 1) (hn : ν∈Set.Icc (0:ℝ) 1) (hu : ‖u‖≤1/4) (hv : ‖v‖≤1/4)
    (ha : ∀ t<T,16*(Q+64)+2≤A t) (hk : 0≤K) (dist : ‖u-v‖≤K)
    (du : ∀ j,|m.z.1 j-n.z.1 j|≤K) (dξ : p.g*|m.z.2.2-n.z.2.2|≤K)
    (dθ : ∀ j b,|m.θ.value j b-n.θ.value j b|≤K) (dl : |m.l-n.l|≤K) (dt : ‖m.v-n.v‖≤K)
    (dG : ∀ s<T,∀ j b,|m.G s j b-n.G s j b|≤p.h^6*K) :
    ‖report p m ρ ν A u-report p n ρ ν A v‖≤K/p.h^110 := by
  have a₀ (t) (ht:t<T) : 16*(Q+64)+1≤A t := by linarith only [ha t ht]
  have p₀ : 0<p.h := by linarith only [p.hpos]
  have p₁ : 1≤p.h := by linarith only [p.hpos]
  have p₆ : 1024≤p.h^6 := p.hpos.trans (by simpa only [pow_one] using pow_le_pow_right₀ p₁ (show 1≤6 by norm_num))
  have p₁₆ : 1024≤p.h^16 := p.hpos.trans (by simpa only [pow_one] using pow_le_pow_right₀ p₁ (show 1≤16 by norm_num))
  by_cases small : K≤1/p.h^16
  · let x := rawRead A u
    let y := rawRead A v
    let U := fun j => n.z.1 j-m.z.1 j
    let ξ := n.z.2.2-m.z.2.2
    let V := shape p n.θ
    have U₀ (j) : |U j|≤K := by simpa [U,abs_sub_comm] using du j
    have ξ₀ : p.g*|ξ|≤K := by simpa only [ξ,abs_sub_comm] using dξ
    have Z : translate m.z U ξ=n.z := by
      apply Prod.ext
      · funext j;change m.z.1 j+(n.z.1 j-m.z.1 j)=n.z.1 j;ring
      · apply Prod.ext
        · funext j;exact (m.Dzero j).trans (n.Dzero j).symm
        · change m.z.2.2+(n.z.2.2-m.z.2.2)=n.z.2.2;ring
    have near (s) := shift_bound V (y s) U ξ hk U₀ ξ₀
    have d := raw_lip A u v
    have joint (s) : ‖x s-rawShift V (y s) U ξ‖≤45*K := by
      rw [show x s-rawShift V (y s) U ξ=(x s-y s)-(rawShift V (y s) U ξ-y s) by abel]
      exact (norm_sub_le ..).trans (by linarith only [near s,(d s).trans dist])
    have small₁ : 44*K≤1/4 := by
      have ll := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1024) p₁₆)
      linarith only [small,ll]
    obtain ⟨X₁,X₂,X₃⟩ := read_box A m.G m.l ρ m.v u (hu.trans (by norm_num)) m.pitch hb.1 m.tilt a₀ m.gate
    obtain ⟨_,_,Y₃⟩ := read_box A n.G n.l ρ n.v v (hv.trans (by norm_num)) n.pitch hb.1 n.tilt a₀ n.gate
    have ry (s) := norm_prod_le_iff.mp ((sample_norm v s).trans hv)
    have Y₁ (s) (ht:s<T) : 16*(Q+64)≤(rawShift V (y s) U ξ).1 := by
      have o := (norm_prod_le_iff.mp (near s)).1
      change |(rawShift V (y s) U ξ).1-(A s+(sample v s).1.1)|≤_ at o
      have r := (norm_prod_le_iff.mp (ry s).1).1
      change |(sample v s).1.1|≤1/4 at r
      linarith only [(abs_le.mp o).1,(abs_le.mp r).1,small₁,ha s ht]
    have Y₂ (s) (_:s<T) (j) : |(rawShift V (y s) U ξ).2 j|≤1 := by
      have o := (norm_le_pi_norm ((rawShift V (y s) U ξ-y s).2) j).trans (norm_prod_le_iff.mp (near s)).2
      change |(rawShift V (y s) U ξ).2 j-(sample v s).2 j|≤_ at o
      have n := (norm_le_pi_norm (sample v s).2 j).trans (ry s).2
      change |(sample v s).2 j|≤1/4 at n
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp o).1,(abs_le.mp n).1,small₁],by linarith only [(abs_le.mp o).2,(abs_le.mp n).2,small₁]⟩
    let M := p.h^6*K
    have hM : 1024*K≤M := mul_le_mul_of_nonneg_right p₆ hk
    have kM : K≤M := by linarith only [hk,hM]
    have M₀ := hk.trans kM
    have gt (s) (ht:s<T) (j b) : |gateRead m.G m.l ρ m.v u s j b-gateRead n.G n.l ρ n.v v s j b|≤64*M := by
      have l := read_gate_parameters m.G n.G m.l n.l ρ m.v n.v u v hk hb.1 m.pitch m.tilt dist (hv.trans (by norm_num)) dt dl s j b (dG s ht j b)
      change _≤M+68*K at l
      linarith only [l,hM,hk]
    have rr := translated_force p m.θ n.θ x y m.z U ξ (gateRead m.G m.l ρ m.v u) (gateRead n.G n.l ρ n.v v)
      T ρ m.l n.l ν m.v n.v hr hT M₀ m.Ubox m.Dzero m.seed X₁ X₂ Y₁ Y₂
      (fun s _ => (joint s).trans (by linarith only [hk,hM])) (fun j b => (dθ j b).trans kM) X₃ Y₃ gt
      (by rw [abs_of_nonneg (by linarith only [hb.1])];exact hb.2) hn m.pitch m.tilt (dl.trans kM) (dt.trans kM)
    rw [Z] at rr
    have scale : (1/p.h^130)*M≤K/p.h^110 := by
      rw [show p.h^130=p.h^110*p.h^20 by ring]
      dsimp only [M]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ p₁ (n:=14)) hk]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro t
    exact (rr t.rev.val t.rev.isLt).trans scale
  · have k : 1/p.h^16≤K := (lt_of_not_ge small).le
    have V := (norm_sub_le ..).trans (add_le_add (report_zero p m A u hr hT hb hn (hu.trans (by norm_num)) a₀)
      (report_zero p n A v hr hT hb hn (hv.trans (by norm_num)) a₀))
    apply V.trans
    have s : 2/p.h^130≤(1/p.h^16)/p.h^110 := by
      rw [show p.h^130=p.h^16*p.h^110*p.h^4 by ring];field_simp
      have P := pow_le_pow_right₀ p₁ (show 1≤4 by norm_num)
      rw [pow_one] at P
      linarith only [p.hpos,P]
    exact (show 1/p.h^130+1/p.h^130=2/p.h^130 by ring).le.trans (s.trans (div_le_div_of_nonneg_right k (pow_nonneg p₀.le _)))

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

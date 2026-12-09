import LongTails.Proofs.SeparableLogisticShiftedScale
import LongTails.Proofs.SeparableLogisticMixedSensitivity

namespace LongTails.Proofs.SeparableLogisticShiftedShape

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticMixedPerturbation
open SeparableLogisticMixedGates SeparableLogisticMixedSensitivity

open SeparableLogisticShiftedScale

structure Scale (δ r v : ℝ) : Prop where
  pos : 0 < δ
  tiny : δ ≤ 1/10^7
  normal : δ*v=(1-δ)/214
  offset : (1-base δ)*(2*v)=1-7*δ*(2*v)
  factor : r ∈ Set.Icc (0:ℝ) (δ/2)
  base_diag : (frame δ r 0 0).z ∈ Set.Icc (1-7*δ/10) (1-3*δ/10)
  base_schur : (frame δ r 0 0).s ∈ Set.Icc (100*δ) (102*δ)

lemma scale {N c : ℝ} (hn : 100000≤N)
    (lo : 4520/1000≤c/(107*N+1)) (hi : c/(107*N+1)≤4524/1000) :
    let δ := 1/(107*N+1)
    Scale δ (1/(c-2/δ)) (N/2) := by
  intro δ
  have np : 0<N := by linarith only [hn]
  have gp : 0<107*N+1 := by linarith only [np]
  have hp : 0<δ := one_div_pos.mpr gp
  have tiny : δ≤1/10^7 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hn])
  have eq : δ*(107*N+1)=1 := by dsimp only [δ];field_simp
  have ⟨factor,diag,schur⟩ := geometry (c:=c) hp tiny
    (by simpa only [δ,div_eq_mul_inv,one_mul] using lo)
    (by simpa only [δ,div_eq_mul_inv,one_mul] using hi)
  exact ⟨hp,tiny,(pitch np eq).1,(by convert (pitch np eq).2 using 1 <;> ring),factor,diag,schur⟩

lemma Scale.base_box {δ r v : ℝ} (S : Scale δ r v) {β κ : ℝ} (hβ : |β| ≤ 1)
    (hκ : |κ| ≤ 1) :
    let f := frame δ r β κ
    f.b ∈ Set.Icc (99/100:ℝ) 1 ∧ f.k ∈ Set.Icc (6:ℝ) 8 := by
  intro f
  have db := abs_le.mp hβ
  have dk := abs_le.mp hκ
  have sq : δ^2 ≤ δ := by nlinarith only [mul_nonneg S.pos.le (by linarith only [S.tiny] : 0≤1-δ)]
  have ⟨bl,bu⟩ := baseline S.pos S.tiny
  dsimp only [f,frame,shape]
  exact ⟨⟨by nlinarith only [S.tiny,mul_le_mul_of_nonneg_left db.1 (sq_nonneg δ),mul_le_mul_of_nonneg_left S.tiny S.pos.le,bl],
    by nlinarith only [mul_le_mul_of_nonneg_left db.2 (sq_nonneg δ),sq,S.pos,bu]⟩,
    by constructor <;> nlinarith only [mul_le_mul_of_nonneg_left dk.1 S.pos.le,
      mul_le_mul_of_nonneg_left dk.2 S.pos.le,S.tiny]⟩

lemma Scale.lip {δ r v : ℝ} (S : Scale δ r v) {β κ β' κ' D : ℝ}
    (hβ : |β| ≤ 1) (hκ : |κ| ≤ 1) (hβ' : |β'| ≤ 1) (hκ' : |κ'| ≤ 1)
    (dp : 0 ≤ D) (db : |β-β'| ≤ D) (dk : |κ-κ'| ≤ D) :
    ShapeDist (frame δ r β κ) (frame δ r β' κ') δ D := by
  let f := frame δ r β κ
  let g := frame δ r β' κ'
  obtain ⟨fb,fk⟩ := S.base_box hβ hκ
  obtain ⟨gb,gk⟩ := S.base_box hβ' hκ'
  have bf : |f.b-g.b| ≤ δ^2*D := by
    rw [show f.b-g.b=δ^2*(β-β') by dsimp only [f,g,frame,shape];ring,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left db (sq_nonneg _)
  have kf : |f.k-g.k| ≤ δ*D := by
    rw [show f.k-g.k=δ*(κ-κ') by dsimp only [f,g,frame,shape];ring,abs_mul,abs_of_pos S.pos]
    exact mul_le_mul_of_nonneg_left dk S.pos.le
  have l := shape_lip rfl S.pos (by linarith only [S.tiny]) dp S.factor.1 S.factor.2
    (abs_le.mpr ⟨by linarith only [fb.1],fb.2⟩) (abs_le.mpr ⟨by linarith only [gb.1],gb.2⟩)
    (abs_le.mpr ⟨by linarith only [fk.1],fk.2⟩) (abs_le.mpr ⟨by linarith only [gk.1],gk.2⟩) bf kf
  exact ⟨rfl,bf,kf,l.2.2,l.2.1,l.1⟩

lemma Scale.bounds {δ r v : ℝ} (S : Scale δ r v) {β κ : ℝ} (hb : |β| ≤ 1)
    (hk : |κ| ≤ 1) :
    let f := frame δ r β κ
    Box f δ ∧ f.s*v ∈ Set.Icc (46/100:ℝ) (49/100) := by
  intro f
  let g := frame δ r 0 0
  have D := S.lip hb hk (by norm_num : |(0:ℝ)|≤1) (by norm_num : |(0:ℝ)|≤1)
    zero_le_one (by simpa only [sub_zero] using hb) (by simpa only [sub_zero] using hk)
  have s := abs_le.mp D.schur
  have z := abs_le.mp D.diag
  change -(54*δ^2*1) ≤ f.s-g.s ∧ f.s-g.s ≤ 54*δ^2*1 at s
  change -(88*δ^2*1) ≤ f.z-g.z ∧ f.z-g.z ≤ 88*δ^2*1 at z
  have sq := mul_le_mul_of_nonneg_left S.tiny S.pos.le
  have y := S.base_schur
  have di := S.base_diag
  change g.s ∈ _ at y
  change g.z ∈ _ at di
  obtain ⟨B,K⟩ := S.base_box hb hk
  have sl : 99*δ ≤ f.s := by nlinarith only [s.1,y.1,sq,S.pos]
  have su : f.s ≤ 103*δ := by nlinarith only [s.2,y.2,sq,S.pos]
  have dl : (99/100:ℝ) ≤ f.z := by nlinarith only [z.1,di.1,sq,S.tiny]
  have du : f.z ≤ 1 := by nlinarith only [z.2,di.2,sq,S.pos]
  have ma : f.m ∈ Set.Icc δ (2*δ) := by
    change _ ≤ 1-(1-δ)^2 ∧ 1-(1-δ)^2 ≤ _
    constructor <;> nlinarith only [sq_nonneg δ,sq,S.pos]
  have be : f.b-f.d = δ*f.b+f.k*f.m := by change _-( (1-δ)*f.b-f.k*f.m)=_;ring
  have vp : 0<v := pos_of_mul_pos_right (S.normal.trans_gt (by linarith only [S.tiny])) S.pos.le
  refine ⟨⟨S.pos,by linarith only [S.tiny],rfl,B,K,⟨?_,?_⟩,⟨dl,du⟩,⟨by linarith only [sl,S.pos],by linarith only [su,S.pos]⟩⟩,?_,?_⟩
  · rw [be]; exact add_nonneg (mul_nonneg S.pos.le (by linarith only [B.1]))
      (mul_nonneg (by linarith only [K.1]) (S.pos.le.trans ma.1))
  · rw [be]
    nlinarith only [mul_le_mul_of_nonneg_left B.2 S.pos.le,
      mul_le_mul K.2 ma.2 (S.pos.le.trans ma.1) (by norm_num),S.tiny]
  · nlinarith only [mul_le_mul_of_nonneg_right sl vp.le,S.normal,S.tiny]
  · nlinarith only [mul_le_mul_of_nonneg_right su vp.le,S.normal,S.pos]

end LongTails.Proofs.SeparableLogisticShiftedShape

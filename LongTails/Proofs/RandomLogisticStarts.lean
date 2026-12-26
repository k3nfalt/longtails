import LongTails.Proofs.RandomLogisticOrientations
import LongTails.Proofs.RandomLogisticScales
import LongTails.Proofs.RandomLogisticSwing
import LongTails.Proofs.RandomLogisticMesh

open LongTails.Setups.RandomStartLogistic
open Real

namespace LongTails.Proofs.RandomLogistic

noncomputable section

variable {p : Params}

def size (p : Params) := ⌈2^10*(p.R/p.γ)⌉₊

namespace Plan

variable (P : Plan p) (f : Frame p)

def tiny (b : Bool) : Family p :=
  ⟨P.G, f, 1/8, if b then 1/2 else 1/8, by norm_num, le_rfl,
    by split <;> norm_num, by split <;> norm_num, P.mass, P.order⟩

def mid (i : Fin (2*size p)) : Family p :=
  ⟨P.G, f, pitch i, 0, (pitch_range i).1, (pitch_range i).2,
    le_rfl, by norm_num, P.mass, P.order⟩

end Plan

namespace Family

variable (D : Family p) {w : Point p} {B η : ℝ} {t : ℕ}

lemma large (hp : spec.valid p) (ornt : Oriented D.f w)
    (big : 2^40*L p ≤ B) (ht : t < depth p) (P : Plan p) (eq : D.G = P.G) :
    D.Large B w t := by
  have ⟨gp,ra,rp,_,_,lp,eu,_⟩ := data_bounds hp
  have b : 2^40 ≤ B := by linarith
  have bp : 0 < B := by linarith
  have ap : 0 < D.a := by linarith [D.low]
  have hm := D.freq.1
  have hr := D.freq.2.2.2
  refine ⟨rp,b,eu,?_,by rw [eq]; exact work hp P ht,?_,?_,?_,?_⟩
  · have h : p.ε ≤ 16*D.G.α*L p := eq.symm ▸ P.rare
    linarith only [mul_le_mul_of_nonneg_left big hr.le,h,
      mul_pos hr (zero_lt_one.trans_le lp)]
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos gp.le ornt.hx) bp.le
  · apply div_le_div_of_nonneg_right _ bp.le
    have h : 1 ≤ √3 := by norm_num
    linarith only [mul_le_mul_of_nonpos_right h (mul_nonpos_of_nonneg_of_nonpos gp.le
      (ornt.hz.trans ornt.hx)),mul_le_mul_of_nonneg_left ornt.hz gp.le]
  · exact div_nonneg (mul_nonneg rp.le ornt.hy) (by positivity)
  · have hb : 0 ≤ D.b := sqrt_nonneg _
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hb rp.le) ornt.hu) bp.le

lemma far_miss (Lh : D.Large B w t) (eq : B = η*p.R^2)
    (hc : D.c = 0) (away : Away (D.Y B w)) :
    p.ε < loss D.rows ((step D.rows η)^[t] w) := by
  obtain ⟨j,lo,hi⟩ := away
  have hk : 2^24 ≤ B*D.k := by
    linarith only [mul_le_mul Lh.big D.k_bounds.1 (by norm_num) (by linarith [Lh.big] : 0 ≤ B)]
  exact D.locked Lh eq 0 j (Nat.zero_le _) (band_start hk lo hi) (Or.inl hc)

lemma tiny_miss (hp : spec.valid p) (Lh : D.Large B w t) (eq : B = η*p.R^2)
    (ornt : Oriented D.f w) (hy : D.Y B w < 1/8)
    (away : Away (D.Y B (step D.rows η w))) :
    p.ε < loss D.rows ((step D.rows η)^[t] w) := by
  have ⟨gp,ra,rp,_,eu,_⟩ := data_bounds hp
  have bp : 0 < B := by linarith [Lh.big]
  by_cases ht : t = 0
  · subst t
    exact eu.trans_le (D.initial bp Lh.hx Lh.hz Lh.hy Lh.hu)
  obtain ⟨j,lo,hi⟩ := away
  have hk : 2^24 ≤ B*D.k := by
    linarith only [mul_le_mul Lh.big D.k_bounds.1 (by norm_num) bp.le]
  have mp := D.freq.1
  have ap : 0 < D.a := by linarith [D.low]
  have hu : -D.G.m/64 ≤ D.U B w := by
    unfold Y at hy
    rw [div_lt_iff₀ (by positivity)] at hy
    unfold U
    rw [le_div_iff₀ bp]
    have hs := mul_le_mul_of_nonneg_left ornt.side rp.le
    have hb := mul_le_mul_of_nonpos_right (D.b_bounds gp ra).2.1
      (mul_nonpos_of_nonneg_of_nonpos rp.le ornt.hu)
    linarith only [hs,hb,hy,mul_le_mul_of_nonneg_left D.high (mul_pos bp mp).le]
  have hj : j ≤ 1 := by
    have h : |D.Y B (step D.rows η w)| ≤ 2 := by
      rw [D.moveY rp bp eq, swing, abs_le]
      have h₁ := sigmoid_nonneg (-(B*D.k*(D.H B w+D.Y B w)))
      have h₂ := sigmoid_le_one (-(B*D.k*(D.H B w+D.Y B w)))
      have h₃ := sigmoid_nonneg (-(B*D.k*(D.H B w-D.Y B w)))
      have h₄ := sigmoid_le_one (-(B*D.k*(D.H B w-D.Y B w)))
      have h₅ : D.c*D.V w ≤ 1/2*1 := mul_le_mul D.ch (sigmoid_le_one _)
        (sigmoid_nonneg _) (by norm_num)
      have h₆ := mul_nonneg D.cl (show 0 ≤ D.V w from sigmoid_nonneg _)
      constructor <;> linarith [Lh.hy]
    have : (j:ℝ) < 2 := by linarith
    have : j < 2 := by exact_mod_cast this
    omega
  exact D.locked Lh eq 1 j (by omega) (band_start hk lo hi)
    (Or.inr ⟨D.launch_floor Lh eq gp ra hu,hj⟩)

end Family

end

end LongTails.Proofs.RandomLogistic

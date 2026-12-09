import LongTails.Proofs.SeparableLogisticRelay.CollisionParameters

namespace LogisticUniformCollision.ShortSeed

open Param Real Set

noncomputable def angle (N δ B x : ℝ) := 3/4-((1-δ)/8+x/B-3*δ*N)/((1-δ)*N)

lemma pitch {N δ B x : ℝ} (large : 1000 ≤ N) (dp : 0 ≤ δ) (thin : 1000*N*δ ≤ 1)
    (bp : 2048*N ≤ B) (site : |x| ≤ 16) :
    let a:=1-δ
    let θ:=angle N δ B x
    0 ≤ 3/4-θ ∧ (3/4-θ)*N ≤ 1 ∧
    (a*(3/4-θ)+3*δ)*N=a/8+x/B ∧ |θ-3/4| ≤ 1/1000 := by
  intro a θ
  have np : 0<N := by linarith only [large]
  have b : 0<B := by linarith only [bp,large]
  have du : δ ≤ 1/1000 := by nlinarith only [thin,mul_le_mul_of_nonneg_right large dp]
  have ap : 99/100 ≤ a := by dsimp only [a];linarith only [du]
  have a0 : 0<a := by linarith only [ap]
  have au : a ≤ 1 := by dsimp only [a];linarith only [dp]
  have tx : |x/B| ≤ 1/100 := by
    rw [abs_div,abs_of_pos b,div_le_iff₀ b]
    linarith only [site,bp,large]
  have dens : (a*(3/4-θ)+3*δ)*N=a/8+x/B := by
    dsimp only [a,θ,angle];field_simp [np.ne',show 1-δ≠0 by linarith only [du]];ring
  have po : 0 ≤ 3/4-θ := by
    by_contra! no
    nlinarith only [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg a0 no) np,dens,thin,ap,(abs_le.mp tx).1]
  have upper : (3/4-θ)*N ≤ 1 := by
    apply (mul_le_mul_iff_left₀ a0).mp
    nlinarith only [dens,mul_nonneg dp np.le,ap,au,(abs_le.mp tx).2]
  have near : 3/4-θ ≤ 1/1000 := by nlinarith only [upper,mul_le_mul_of_nonneg_left large po]
  exact ⟨po,upper,dens,abs_le.mpr ⟨by linarith only [near],by linarith only [po]⟩⟩

lemma line {N u δ B x θ : ℝ} (large : 1000 ≤ N) (lo : 0 ≤ u) (before : u+4 ≤ N)
    (dp : 0 ≤ δ) (thin : 1000*N*δ ≤ 1) (bp : 2048*N ≤ B) (site : |x| ≤ 16)
    (po : 0 ≤ 3/4-θ) (eq : ((1-δ)*(3/4-θ)+3*δ)*N=(1-δ)/8+x/B) :
    let lam := (3/4-θ)*u-1/8
    let E := -3*δ*u;
    -(1/8:ℝ) ≤ lam ∧ lam ≤  -(1/(5*N)) ∧ -(3/1000:ℝ) ≤ E ∧ E ≤ 0 ∧
      (1-δ)*lam-E ≤  -(1/(4*N)) := by
  intro l E
  have np : 0<N := by linarith only [large]
  have b : 0<B := by linarith only [large,bp]
  have du : δ ≤ 1/1000 := by nlinarith only [thin,mul_le_mul_of_nonneg_right large dp]
  have a0 : 0<1-δ := by linarith only [du]
  have ud := mul_le_mul_of_nonneg_right (show u ≤ N by linarith only [before]) dp
  have eu : E ≤ 0 := by dsimp only [E];nlinarith only [mul_nonneg dp lo]
  have tx : (x/B)*u ≤ 1/100 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ b]
    nlinarith only [mul_le_mul_of_nonneg_right (show x ≤ 16 by linarith only [(abs_le.mp site).2]) lo,before,bp,lo]
  have z : ((1-δ)*l-E)*N=((1-δ)/8)*(u-N)+(x/B)*u := by
    dsimp only [l,E];nlinarith only [congrArg (fun r:ℝ=>r*u) eq]
  have sz : (1-δ)*l-E ≤  -(1/(4*N)) := by
    rw [le_neg];rw [div_le_iff₀ (by positivity)]
    nlinarith only [z,tx,mul_le_mul_of_nonneg_left before a0.le,du]
  have ln : l ≤ 0 := by
    by_contra! no
    have pos : 0<1/(4*N) := by positivity
    linarith only [sz,eu,mul_pos a0 no,pos]
  have ez : -(1/8:ℝ) ≤ l := by dsimp only [l];nlinarith only [mul_nonneg po lo]
  have sl : l ≤  -(1/(5*N)) := by
    have le : l ≤ (1-δ)*l-E := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos dp ln,eu]
    apply le.trans (sz.trans _)
    apply neg_le_neg
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [np])
  exact ⟨ez,sl,by dsimp only [E];nlinarith only [ud,thin],eu,sz⟩

end LogisticUniformCollision.ShortSeed

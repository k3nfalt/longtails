import Mathlib.Tactic
namespace LogisticUniformRelay
lemma regulate {w y a δ:ℝ} (base:w∈Set.Icc (1871/10000:ℝ) (1879/10000))
    (close:|w-a|≤δ/4) (small:δ≤1/10^9) (pos:0≤δ) (range:|y-w|≤1500*δ)
    (down:(1875/10000:ℝ)≤a→y≤w-δ) (up:a<1875/10000→w+δ≤y):
    y∈Set.Icc (1871/10000:ℝ) (1879/10000):=by
  by_cases h:(1875/10000:ℝ)≤a
  · exact ⟨by linarith only [h,(abs_le.mp close).1,(abs_le.mp range).1,small],by linarith only [down h,base.2,pos]⟩
  · exact ⟨by linarith only [up (not_le.mp h),base.1,pos],by linarith only [(not_le.mp h).le,(abs_le.mp close).2,(abs_le.mp range).2,small]⟩
end LogisticUniformRelay

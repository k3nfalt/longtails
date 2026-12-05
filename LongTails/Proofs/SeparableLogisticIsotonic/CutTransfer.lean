import LongTails.Proofs.SeparableLogisticIsotonic.CutIteration

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutTransfer

open LongTails.Algorithms.SeparableLogisticContactStep CutTree CutDyadic

lemma transfer {n ε c d R m:ℝ} (np:1≤n) (ep:0<ε) (c1:1≤c) (d1:1≤d) (dc:d≤c)
    (m1:1≤m) (r1:1≤R) (bound:let A:=131072*scale n c ε;W A c≤R*W (m*A) d) :
    scale n d ε≤2*max m R*scale n c ε := by
  let h:=scale n c ε
  let t:=max m R*h
  have z1:=Balance.crossing np c1 ep
  have z2:=Balance.crossing np d1 ep
  have h1:n≤h:=z1.1
  have hp:0<h:=zero_lt_one.trans_le (np.trans h1)
  have mr1:1≤max m R:=m1.trans (le_max_left ..)
  have hh:h≤t:=by dsimp only [t];simpa only [one_mul] using mul_le_mul_of_nonneg_right mr1 hp.le
  have tp:=hp.trans_le hh
  have R0:0≤R:=zero_le_one.trans r1
  have m0:0≤m:=zero_le_one.trans m1
  have share:m*(131072*h)≤131072*t:=by dsimp only [t];nlinarith only [mul_le_mul_of_nonneg_right (le_max_left m R) hp.le]
  have wk:=mono (show 0<m*(131072*h) by positivity) share (zero_le_one.trans d1) le_rfl
  have obs:d≤t*ε*W (131072*t) d:=by
    calc
      _ ≤ h*ε*W (131072*h) c:=dc.trans z1.2.1
      _ ≤ h*ε*(R*W (131072*t) d):=mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_left wk R0)) (mul_pos hp ep).le
      _ ≤ _:=by
        rw [show h*ε*(R*W (131072*t) d)=((R*h)*ε)*W (131072*t) d by ring]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_right _ ep.le;exact mul_le_mul_of_nonneg_right (le_max_right ..) hp.le
  rcases z2.2.2 with end0|⟨_,prior⟩
  · rw [end0];change _≤2*max m R*h;linarith only [h1,hh,tp,show 2*max m R*h=2*t by dsimp [t];ring]
  by_contra! bad
  have before:t≤scale n d ε/2:=by nlinarith only [bad,show 2*max m R*scale n c ε=2*t by dsimp [t,h];ring]
  exact (obs.trans (weighted_mono tp before ep (zero_le_one.trans d1))).not_gt prior

end LongTails.Proofs.SeparableLogisticIsotonic.CutTransfer

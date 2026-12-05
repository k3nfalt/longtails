import LongTails.Proofs.SeparableLogisticIsotonic.CutSlide

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutDyadic

open LogisticRenewal.Thermal
open LongTails.Algorithms.SeparableLogisticContactStep CutSlide

lemma amplitude_mono {A B C:ℝ} (ap:0<A) (ab:A≤B) (cn:0≤C) : envelope A C≤envelope B C := by
  apply maximum (ap.trans_le ab)
  obtain ⟨a,sz,fee⟩:=Balance.extremum (A:=A) cn
  exact ⟨a,fun i hi=>⟨(sz i hi).1,(sz i hi).2.trans ab⟩,fee⟩

lemma weighted_mono {x y ε C:ℝ} (xp:0<x) (xy:x≤y) (ep:0<ε) (cn:0≤C) :
    x*ε*(envelope (131072*x) C:ℝ)≤y*ε*(envelope (131072*y) C:ℝ) := by
  have en:=(Nat.cast_le (α:=ℝ)).mpr (amplitude_mono (show 0<131072*x by positivity) (mul_le_mul_of_nonneg_left xy (by norm_num)) cn)
  exact mul_le_mul (mul_le_mul_of_nonneg_right xy ep.le) en (Nat.cast_nonneg _) (mul_nonneg (xp.le.trans xy) ep.le)

lemma idx_spec {n ε t C:ℝ} (np:1≤n) (ep:0<ε) (t1:1≤t) (cp:1≤C) :
    let x:=(2:ℝ)^(idx n ε t C)*n
    t≤x*ε*(envelope (131072*x) C:ℝ) := by
  intro x;dsimp only [x,idx]
  have ex:=exists_idx np ep t1 cp
  rw [dite_eq_left ex]
  exact Nat.find_spec ex

lemma price_window {n ε t C:ℝ} (np:1≤n) (ep:0<ε) (tp:1≤t) (low:t≤C) (high:C≤2*t) :
    idx n ε t C≤cutoff n C ε ∧ cutoff n C ε ≤ idx n ε t C+1 := by
  have nz:=zero_lt_one.trans_le np
  have cp:=tp.trans low
  have cn:=zero_le_one.trans cp
  have ex:=exists_idx np ep tp cp
  obtain ⟨_,yes,or⟩:=Balance.crossing np cp ep
  have early:idx n ε t C ≤ cutoff n C ε:=by
    dsimp only [idx];rw [dite_eq_left ex]
    exact Nat.find_min' ex (low.trans yes)
  refine ⟨early,?_⟩
  let i:=idx n ε t C
  let s:=(2:ℝ)^i*n
  have zero:0<s:=mul_pos (by positivity) nz
  obtain old|⟨_,pre⟩:=or
  · have id:(2:ℝ)^(cutoff n C ε)=1:=by
      apply mul_right_cancel₀ nz.ne'
      simpa only [one_mul] using (show (2:ℝ)^(cutoff n C ε)*n=n from old)
    by_contra! bad
    have u:1≤cutoff n C ε:=by omega
    have le:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) u
    rw [id,pow_one] at le;linarith only [le]
  · by_contra! bad
    have pow:(2:ℝ)^(i+2)≤(2:ℝ)^(cutoff n C ε):=pow_le_pow_right₀ (by norm_num) (show i+2≤cutoff n C ε by omega)
    have room:2*s≤scale n C ε/2:=by
      have est:=mul_le_mul_of_nonneg_right pow nz.le
      change 2*((2:ℝ)^i*n)≤((2:ℝ)^(cutoff n C ε)*n)/2
      rw [pow_add] at est;linarith only [est]
    have single:t≤s*ε*(envelope (131072*s) C:ℝ):=idx_spec np ep tp cp
    have double:=(Nat.cast_le (α:=ℝ)).mpr (amplitude_mono (show 0<131072*s by positivity) (show 131072*s≤131072*(2*s) by linarith) cn)
    have hit:C≤(2*s)*ε*(envelope (131072*(2*s)) C:ℝ):=by
      calc
        _ ≤ 2*(s*ε*(envelope (131072*s) C:ℝ)):=high.trans (mul_le_mul_of_nonneg_left single (by norm_num))
        _ ≤ _ := by rw [show 2*(s*ε*(envelope (131072*s) C:ℝ))=2*s*ε*(envelope (131072*s) C:ℝ) by ring];gcongr
    exact (hit.trans (weighted_mono (by positivity) room ep cn)).not_gt pre

end LongTails.Proofs.SeparableLogisticIsotonic.CutDyadic

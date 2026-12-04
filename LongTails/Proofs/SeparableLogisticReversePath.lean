import LongTails.Proofs.SeparableLogisticSchedule

open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticReversePath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def trace (a B δ : ℝ) (E : ℝ) : List ι → (ι → ℝ) → (ι → ℝ) → Prop
  | [], v, w => w = v
  | i :: l, v, w => ∃ z : ι → ℝ, δ/2 ≤ Real.sigmoid (-(B*z i)) ∧
      (∑ k, |z k-fire a i v k|) ≤ 2*Real.log (2/δ)/B ∧
      (∀ k, |scoreStep a B z k - v k| ≤ E) ∧ trace a B δ E l z w

lemma reverse_path_sign {a B δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : ((Fintype.card ι : ℝ)-1)*a ≤ 1) (hB : 0 < B) (hδ : 0 < δ)
    (hscale : Real.log (2/δ)/B ≤ δ/2) (l : List ι) (v u : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hsmall : (∑ i, v i) ≤ 1/4) (hfire : above a (2*δ) l v)
    (d : ℝ) (herror : (∑ i, |u i-v i|) ≤ d)
    (hroom : d+l.length*(2*Real.log (2/δ)/B) ≤ min (a*δ/4) (min δ (1/4))) :
    ∃ w : ι → ℝ, (∀ i,0 ≤ u i → 0≤w i) ∧ trace a B δ ((Fintype.card ι : ℝ)*Real.exp (-(B*a*δ/4))) l u w ∧
      (∑ i, |w i-run a l v i|) ≤ d+l.length*(2*Real.log (2/δ)/B) := by
  induction l generalizing v u d with
  | nil => exact ⟨u,fun _ h => h,rfl,by simpa [run] using herror⟩
  | cons i l ih =>
    obtain ⟨hi,hrest⟩ := hfire
    let h := 2*Real.log (2/δ)/B
    have htotal : v i ≤ 1/4 := (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)).trans hsmall
    have hlog : 0 ≤ Real.log (2/δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have hh : 0 ≤ h := by dsimp [h]; positivity
    change d + ((i :: l).length : ℝ)*h ≤ _ at hroom
    simp only [List.length_cons, Nat.cast_succ] at hroom
    have hd : d ≤ min (a*δ/4) (min δ (1/4)) := by
      apply le_trans _ hroom
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hh)
    have herr (k : ι) : |u k - v k| ≤ d :=
      (Finset.single_le_sum (fun j _ => abs_nonneg (u j-v j)) (Finset.mem_univ k)).trans herror
    have hlow (k : ι) : -(a*δ/4) ≤ u k := by
      linarith [(le_min_iff.mp hd).1, (abs_le.mp (herr k)).1, hv k]
    have hd' := le_min_iff.mp (le_min_iff.mp hd).2
    obtain ⟨z,hpos,hz,hze,hforward⟩ := reverse_step_positive a B δ i u ha ha' hs hB hδ
      (by linarith [(abs_le.mp (herr i)).1]) (by linarith [(abs_le.mp (herr i)).2])
      (fun k _ => hlow k) hscale
    have hnorm : (∑ k, |z k-fire a i v k|) ≤ d+h := by
      calc
        _ ≤ ∑ k, (|z k-fire a i u k| + |fire a i u k-fire a i v k|) := by
          apply Finset.sum_le_sum
          intro k _
          simpa only [sub_add_sub_cancel] using
            abs_add_le (z k-fire a i u k) (fire a i u k-fire a i v k)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          have hn := (fire_nonexpansive ha hs i u v).trans herror
          change _ ≤ h at hze
          linarith
    have hsum : (∑ k, fire a i v k) ≤ 1/4 := by
      rw [fire_sum]
      linarith [mul_nonneg (sub_nonneg.mpr hs) (hv i)]
    have hroom' : (d+h)+l.length*h ≤ min (a*δ/4) (min δ (1/4)) := by linarith
    obtain ⟨w,hpositive,hpath,hend⟩ := ih _ z (fire_nonneg ha i hv) hsum hrest (d+h) hnorm hroom'
    refine ⟨w,fun k _ => hpositive k (hpos k),⟨z,hz,hze,hforward,hpath⟩, ?_⟩
    simp only [List.length_cons, Nat.cast_succ, run]
    change _ ≤ d + (_+1)*h
    change _ ≤ d+h+_*h at hend
    linarith

lemma reverse_path {a B δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : ((Fintype.card ι : ℝ)-1)*a ≤ 1) (hB : 0 < B) (hδ : 0 < δ)
    (hscale : Real.log (2/δ)/B ≤ δ/2) (l : List ι) (v u : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hsmall : (∑ i, v i) ≤ 1/4) (hfire : above a (2*δ) l v)
    (d : ℝ) (herror : (∑ i, |u i-v i|) ≤ d)
    (hroom : d+l.length*(2*Real.log (2/δ)/B) ≤ min (a*δ/4) (min δ (1/4))) :
    ∃ w : ι → ℝ, trace a B δ ((Fintype.card ι : ℝ)*Real.exp (-(B*a*δ/4))) l u w ∧
      (∑ i, |w i-run a l v i|) ≤ d+l.length*(2*Real.log (2/δ)/B) := by
  obtain ⟨w,_,hw⟩ := reverse_path_sign ha ha' hs hB hδ hscale l v u hv hsmall hfire d herror hroom
  exact ⟨w,hw⟩

end LongTails.Proofs.SeparableLogisticReversePath

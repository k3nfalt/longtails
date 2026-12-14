import LongTails.Proofs.SeparableLogisticRelayEnvironment
import LongTails.Proofs.SeparableLogisticCalibratedOrbit
import LongTails.Proofs.SeparableLogisticControlledSchedule
import LongTails.Proofs.SeparableLogisticEmpiricalEmbedding
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LongTails.Proofs.SeparableLogisticSampleCounts

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticDistanceKernel
open LongTails.Proofs.SeparableLogisticLevelWeights

variable {k N : ℕ}

noncomputable def sumCount (k N : ℕ) := ∑ i : Fin (k+1),copies k N i
noncomputable def prob (k N : ℕ) (i : Fin (k+1)) : ℝ := (copies k N i : ℝ)/(2*(sumCount k N : ℝ))

lemma total (hN : k+1 ≤ N) : (N:ℝ) ≤ sumCount k N ∧ (sumCount k N : ℝ) ≤ 10*N := by
  have h₁ : (∑ i : Fin (k+1),(N:ℝ)*(1/(k+1:ℝ)))=N := by simp; field_simp
  have hs₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => (mul_le_mul_of_nonneg_left (minimum k i) (Nat.cast_nonneg N)).trans (copies_bounds hN i).1
  have hs₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ => (copies_bounds hN i).2
  rw [h₁] at hs₁
  rw [← Finset.mul_sum] at hs₂
  simp only [sumCount,Nat.cast_sum]
  refine ⟨hs₁,?_⟩
  nlinarith only [hs₂,mul_le_mul_of_nonneg_left (integrable k) (Nat.cast_nonneg N : (0:ℝ)≤N)]

lemma positive (hN : k+1 ≤ N) (l : Fin (k+1)) : 0 < prob k N l := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd := (show (0:ℝ)<1/(k+1:ℝ) by positivity).trans_le (minimum k l)
  exact div_pos ((mul_pos hp hd).trans_le (copies_bounds hN l).1)
    (mul_pos (by norm_num) (hp.trans_le (total hN).1))

lemma probability (hN : k+1 ≤ N) : (∑ i : Site k,prob k N i.1)=1 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs := hp.trans_le (total hN).1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib,prob,← Finset.sum_div,← Nat.cast_sum]
  rw [Nat.cast_add]
  change ((sumCount k N : ℝ)+(sumCount k N : ℝ))/(2*(sumCount k N : ℝ))=1
  field_simp; norm_num

lemma lower (hN : k+1 ≤ N) (l : Fin (k+1)) : density k l/20 ≤ prob k N l := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs := hp.trans_le (total hN).1
  have hd := (show 0 ≤ 1/(k+1:ℝ) by positivity).trans (minimum k l)
  rw [prob,le_div_iff₀ (by positivity)]
  nlinarith only [(copies_bounds hN l).1,mul_le_mul_of_nonneg_left (total hN).2 hd]

lemma floor (hN : k+1 ≤ N) (l : Fin (k+1)) : 1/(20*((k:ℝ)+1)) ≤ prob k N l := by
  apply le_trans _ (lower hN l)
  rw [show 1/(20*((k:ℝ)+1))=(1/(k+1:ℝ))/20 by rw [div_div,mul_comm (20:ℝ)]]
  exact div_le_div_of_nonneg_right (minimum k l) (by norm_num)

lemma near (hN : k+1 ≤ N) (l : Fin (k+1)) : 1/(20*((l.val:ℝ)+1)^2) ≤ prob k N l := by
  apply le_trans _ (lower hN l)
  have h : tailWeight l.val ≤ density k l := by dsimp only [density,tailWeight]; linarith [show (0:ℝ) ≤ 1/(((k-l.val:ℕ):ℝ)+1)^2 by positivity,show (0:ℝ) ≤ 1/(k+1:ℝ) by positivity]
  dsimp only [tailWeight] at h
  rw [show 1/(20*((l.val:ℝ)+1)^2)=(1/((l.val:ℝ)+1)^2)/20 by rw [div_div,mul_comm (20:ℝ)]]
  exact div_le_div_of_nonneg_right h (by norm_num)

lemma far (hN : k+1 ≤ N) : 1/20 ≤ prob k N (Fin.last k) := by
  apply le_trans _ (lower hN _)
  have h : 1 ≤ density k (Fin.last k) := by
    dsimp only [density,tailWeight,Fin.val_last]; rw [Nat.sub_self]; norm_num only [Nat.cast_zero,zero_add,one_pow,div_one]; linarith [show (0:ℝ) ≤ 1/((k:ℝ)+1)^2 by positivity,show (0:ℝ) ≤ 1/(k+1:ℝ) by positivity]
  exact div_le_div_of_nonneg_right h (by norm_num)

lemma ratios (hN : k+1 ≤ N) (i j : Fin (k+1)) :
    prob k N j ≤ 2*((sep i j:ℕ)+1:ℝ)^2*prob k N i := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs := hp.trans_le (total hN).1
  have h := ratio k j i (sep i j) (by dsimp only [sep]; omega) (by dsimp only [sep]; omega)
  dsimp only [prob]; rw [mul_div_assoc',div_le_div_iff_of_pos_right (by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N (α := ℝ))
  nlinarith only [(copies_bounds hN j).2,h₂,mul_le_mul_of_nonneg_left (copies_bounds hN i).1
    (sq_nonneg ((sep i j:ℕ)+1:ℝ))]

end LongTails.Proofs.SeparableLogisticSampleCounts

namespace LongTails.Proofs.SeparableLogisticPackedCounts

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticSampleCounts
open LongTails.Proofs.SeparableLogisticLevelWeights
open LongTails.Proofs.SeparableLogisticFullOrbit

noncomputable def count (k n : ℕ) : Group k → ℕ :=
  Sum.elim (fun i => copies k (n/64) i.1) (fun i => if i then n-2*sumCount k (n/64)-1 else 1)

noncomputable def activeFraction (k n : ℕ) : ℝ := (2*sumCount k (n/64):ℕ)/((n:ℕ):ℝ)
noncomputable def helperFraction (k n : ℕ) : ℝ := (count k n (.inr true):ℝ)/n

lemma packing {k n : ℕ} (hN : k+1 ≤ n/64) :
    (∀ i,0 < count k n i) ∧ (∑ i,count k n i)=n ∧ 1/4 ≤ helperFraction k n ∧
      activeFraction k n+helperFraction k n+1/n=1 ∧
      ∀ i : Site k,(count k n (.inl i):ℝ)/n=activeFraction k n*prob k (n/64) i.1 := by
  let S := sumCount k (n/64)
  obtain ⟨hl,hu⟩ := total hN
  have hs : S ≤ 10*(n/64) := by exact_mod_cast hu
  have hs' : n/64 ≤ S := by exact_mod_cast hl
  have hspos : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcast : ((n-2*S-1:ℕ):ℝ)=(n:ℝ)-2*S-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; push_cast; ring
  have hhelper : 1/4 ≤ ((n-2*S-1:ℕ):ℝ)/n := by
    rw [le_div_iff₀ hn,hcast]
    have h : 8*S+4 ≤ 3*n := by omega
    linarith only [show 8*(S:ℝ)+4 ≤ 3*n by exact_mod_cast h]
  refine ⟨?_,?_,hhelper,?_,?_⟩
  · intro i
    cases i with
    | inl i =>
      have hp := positive hN i.1
      change 0 < (copies k (n/64) i.1:ℝ)/(2*(S:ℝ)) at hp
      have hc := (div_pos_iff_of_pos_right (by positivity)).mp hp
      exact_mod_cast hc
    | inr i => cases i
               · exact Nat.zero_lt_one
               · change 0 < n-2*S-1; omega
  · rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [count,Sum.elim_inl,Sum.elim_inr,Fintype.sum_bool,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib]
    change S+S+((n-2*S-1)+1)=n
    omega
  · change (↑(2*S):ℝ)/n+((n-2*S-1:ℕ):ℝ)/n+1/n=1
    rw [hcast]; push_cast; field_simp [hn.ne']; ring
  · intro i
    change _=(↑(2*S):ℝ)/n*((copies k (n/64) i.1:ℝ)/(2*(S:ℝ)))
    push_cast; change (copies k (n/64) i.1:ℝ)/n=_
    field_simp [hspos.ne']

end LongTails.Proofs.SeparableLogisticPackedCounts

namespace LongTails.Proofs.SeparableLogisticSampledChain

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticLevelWeights
open LongTails.Proofs.SeparableLogisticSampleCounts
open LongTails.Proofs.SeparableLogisticCutEnvelope
open LongTails.Proofs.SeparableLogisticDistanceKernel

variable {k n N : ℕ}

lemma scaling {M : ℝ} (hM : 0 < M) (j : Fin (k+1)) :
    size M j=size M (0 : Fin (k+1))*(1/8:ℝ)^j.val := by
  have h := weight_ratio hM (0 : Fin (k+1)) j (Fin.zero_le j)
  have hd : sep (0 : Fin (k+1)).val j.val=j.val := by simp [sep]
  rw [decay,hd] at h
  rw [h]; field_simp [(hM.trans_le (minimum_size hM.le (0 : Fin (k+1)))).ne']

lemma count_floor (hN : k+1 ≤ N) (j : Fin (k+1)) :
    (N:ℝ)/((j.val:ℝ)+1)^2 ≤ copies k N j := by
  have h : tailWeight j.val ≤ density k j := by
    dsimp only [density]; linarith only [show 0 ≤ tailWeight (k-j.val) by dsimp only [tailWeight]; positivity,
      show (0:ℝ) ≤ 1/(k+1:ℝ) by positivity]
  have hh := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)).trans (copies_bounds hN j).1
  simpa only [tailWeight,mul_one_div] using hh

noncomputable def model (h D M b s : ℝ) (hn : 0 < n) (hN : k+1 ≤ N)
    (hh : 0 < h) (hD : 0 ≤ D) (hb : 0 < b) (hb' : b ≤ 1/2^40)
    (hM : 10 ≤ M) (hf : 2^20 ≤ b^2*M) (hscale : 1024 ≤ (b^2/4096)^2*M)
    (hs : 0 < s) (hs' : 80*((k:ℝ)+1)*s ≤ 1)
    (hsize : 256*(96*size M (0 : Fin (k+1))+D) ≤ h*N/n) : Model k := by
  let w := size M (0 : Fin (k+1))
  let B := 96+D/w
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hMp : 0 < M := by linarith
  have hw : 0 < w := hMp.trans_le (minimum_size hMp.le _)
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB : 96 ≤ B := by dsimp only [B]; linarith [div_nonneg hD hw.le]
  refine ⟨⟨M,s,b,prob k N,positive hN,ratios hN,hb,by norm_num at hb' ⊢; linarith,hM,hf,hscale,hs,?_⟩,
    (fun i => h*(copies k N i.1 : ℝ)/n),?_,B,hB,?_,fun _ => rfl⟩
  · intro l
    have h₁ := floor hN l
    have h₂ : 4*s ≤ 1/(20*((k:ℝ)+1)) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hs'])
    linarith
  · intro i
    have hc := (show (0:ℝ) < N/((i.1.val:ℝ)+1)^2 by positivity).trans_le (count_floor hN i.1)
    exact div_pos (mul_pos hh hc) hn'
  · intro l
    have hBw : B*w=96*w+D := by dsimp only [B]; field_simp
    have hsmall : 256*B*w ≤ h*N/n := by rw [mul_assoc,hBw]; exact hsize
    have hc := capacity (M := h*N/n) (τ := w) (h := 1) (B := B) (d := 96*b) l.val
      (by norm_num) hw.le (by linarith) (by linarith) (by norm_num at hb' ⊢; linarith) hsmall
    simp only [one_mul] at hc
    rw [scaling hMp l]
    have hh' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (count_floor hN l) hh.le) hn'.le
    have he : h*(N/((l.val:ℝ)+1)^2)/n=(h*N/n)/((l.val:ℝ)+1)^2 := by ring
    rw [he] at hh'
    exact hc.trans (div_le_div_of_nonneg_right hh' (by norm_num))

end LongTails.Proofs.SeparableLogisticSampledChain

namespace LongTails.Proofs.SeparableLogisticHorizonScales

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticSampleCounts

set_option exponentiation.threshold 2048

lemma dimensions {n k : ℕ} {H : ℝ} (hk : (k:ℝ) ≤ Real.log H)
    (hn : 128*(1+Real.log H) ≤ n) :
    k+1 ≤ n/64 ∧ n ≤ 128*(n/64) := by
  have hl : 128*(k+1) ≤ n := by exact_mod_cast (show 128*((k:ℝ)+1) ≤ n by linarith only [hk,hn])
  constructor <;> omega

end LongTails.Proofs.SeparableLogisticHorizonScales

namespace LongTails.Proofs.SeparableLogisticReservoirRoom

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticSampleCounts

lemma units {k N : ℕ} {M D s : ℝ} (hN : k+1 ≤ N) (hM : 0 < M) (hD : 0 ≤ D)
    (hs : 0 ≤ s) (hscale : 800*s*size M (0 : Fin (k+1)) ≤ D) (i : Fin (k+1)) :
    2*s*size M i ≤ prob k N i*(prob k N 0*D) := by
  let j := i.val
  have hroot : 1/20 ≤ prob k N 0 := by simpa using near hN (0 : Fin (k+1))
  have hp := mul_le_mul (near hN i) (mul_le_mul_of_nonneg_right hroot hD) (by positivity) (positive hN i).le
  have hj : (j:ℝ)+1 ≤ 2^j := by
    dsimp only [j]; generalize i.val=m
    induction m with
    | zero => norm_num
    | succ m ih => rw [Nat.cast_succ,pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := m)]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+1) hj 2
  rw [pow_right_comm,show (2:ℝ)^2=4 by norm_num] at hsq
  have hpow := hsq.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) (by norm_num : (4:ℝ)≤8) j)
  have hw := (show 0 ≤ size M (0 : Fin (k+1)) by dsimp [size]; positivity)
  apply le_trans _ hp
  rw [SeparableLogisticSampledChain.scaling hM i]
  change 2*s*(size M (0 : Fin (k+1))*(1/8:ℝ)^j) ≤ 1/(20*((j:ℝ)+1)^2)*(1/20*D)
  rw [one_div (8:ℝ),inv_pow,← div_eq_mul_inv]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hpow (mul_nonneg hs hw),mul_le_mul_of_nonneg_right hscale (pow_nonneg (by norm_num : (0:ℝ) ≤ 8) j)]

end LongTails.Proofs.SeparableLogisticReservoirRoom

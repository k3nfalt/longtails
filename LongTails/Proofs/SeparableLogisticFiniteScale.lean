import LongTails.Proofs.SeparableLogisticFiniteWitness
import Mathlib.Data.List.FinRange

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticFiniteWitness

namespace LongTails.Proofs.SeparableLogisticFiniteScale

lemma amplify {a D W : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hw : 1 ≤ W)
    (haW : 1 ≤ a*W) (hDW : 32 ≤ D*W) (k K : ℕ) (hk : k+1 ≤ K) :
    32 ≤ a^k*D*W^K := by
  have hh := one_le_pow₀ (n := k) haW
  calc
    _ ≤ D*W := hDW
    _ ≤ (a*W)^k*(D*W) := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (mul_nonneg hD (by linarith : 0 ≤ W))
    _ = a^k*D*W^(k+1) := by rw [mul_pow,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hk) (by positivity)

lemma repeat_bound {ι : Type*} (m : ℕ) (hm : 0 < m) (i : ι)
    (l : List ι) {r : ℕ} (hl : l.length ≤ r) (hr : 2 ≤ r) {W : ℝ} (hw : 8 ≤ W) :
    ((schedule m i l).length : ℝ)+4 ≤ W^(4*r*(m+1)) := by
  have hmw : 2*m ≤ (2:ℕ)^(m+1) := by
    have hh : m < 2^m := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  have hwp : 1 ≤ W := by linarith
  have hbase : (2*(m : ℝ)) ≤ W^(m+1) := (show 2*(m : ℝ) ≤ (2:ℝ)^(m+1) by exact_mod_cast hmw).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have hs := schedule_upper m hm i l
  have hs' : ((schedule m i l).length : ℝ) ≤ (2*(m : ℝ))^l.length := by exact_mod_cast hs
  let k := (m+1)*r
  have hbound : ((schedule m i l).length : ℝ) ≤ W^k := by
    calc
      _ ≤ _ := hs'
      _ ≤ (W^(m+1))^l.length := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hwp (Nat.mul_le_mul_left _ hl)
  have hh := one_le_pow₀ (n := k) hwp
  have hexp : k+1 ≤ 4*r*(m+1) := by dsimp only [k]; nlinarith
  apply le_trans _ (pow_le_pow_right₀ hwp hexp)
  rw [pow_succ]
  nlinarith only [hbound,hh,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ W^k)]

set_option maxHeartbeats 1200000 in
lemma hard {p : Params} {r : ℕ} (hn : r+1=(p.n : ℕ)) (hr : 2 ≤ r)
    {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/8) (hgeo : 24*((r : ℝ)*g)^2 ≤ 1)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (m : ℕ) (hm : 0 < m)
    (hacc : (p.n : ℝ)*p.ε*(4194304*r/g^2)^(400*r*(m+1)) < 1) (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ j ≤ m^(r-1),p.ε <
      loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  classical
  let W := 4194304*r/g^2
  let K := 4*r*(m+1)
  let Q := W^K
  let s := 1/(4*(r : ℝ))
  let a := (1-s)/((r : ℝ)-1)
  let D := g^2/(4096*r)
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hρ : 0 < (r : ℝ) := by linarith
  have hsq := pow_le_pow_left₀ hg.le hg' 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsn : (r : ℝ)*s=1/4 := by dsimp only [s]; field_simp
  have hs' : s ≤ 1/8 := by dsimp only [s]; rw [div_le_iff₀ (by positivity)]; linarith
  have hden : 0 < (r : ℝ)-1 := by linarith
  have ha : 0 < a := div_pos (by linarith) hden
  have ha' : a ≤ 1 := by dsimp only [a]; rw [div_le_one hden]; linarith
  have he : s=1-((r : ℝ)-1)*a := by dsimp only [a]; field_simp; ring
  have hgs : (r : ℝ)*g^2 ≤ s/6 := by
    apply (mul_le_mul_iff_left₀ hρ).mp
    nlinarith only [hgeo,hsn]
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hD : D ≤ (r : ℝ)*g^2/s/4096 := by
    dsimp only [D]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hs' (sq_nonneg g),
      mul_le_mul_of_nonneg_right (show 1 ≤ (r : ℝ)^2 by nlinarith) (sq_nonneg g)]
  have hDs : D ≤ s/8 := by dsimp only [D,s]; rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_le_mul_of_nonneg_right hsq hρ.le]
  have hD' : D ≤ 1/64 := by linarith
  have hwp : 4096*(r : ℝ) ≤ W := by
    dsimp only [W]; rw [le_div_iff₀ (sq_pos_of_pos hg)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hρ.le]
  have hW : 1024 ≤ W := by linarith
  have hDW : D*W=1024 := by dsimp only [D,W]; field_simp; ring
  have h1 : 1 ≤ W := by linarith
  have hK : 1 ≤ K := by change 0 < 4*r*(m+1); positivity
  have hQW : W ≤ Q := by simpa [Q] using pow_le_pow_right₀ h1 hK
  have haW : 4 ≤ a*W := by
    dsimp only [a]; rw [div_mul_eq_mul_div,le_div_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_right (sub_nonneg.mpr hs') (by linarith : 0 ≤ W)]
  have hDq : D*W ≤ D*Q := mul_le_mul_of_nonneg_left hQW hDpos.le
  have hlevel : 128 ≤ ((r : ℝ)*g^2/s)*Q := by
    have h₁ := mul_le_mul_of_nonneg_right hD (show 0 ≤ Q by linarith)
    nlinarith only [h₁,hDq,hDW]
  have hKmul : K*100=400*r*(m+1) := by dsimp only [K]; ring
  have hQacc : (p.n : ℝ)*p.ε*Q^100 < 1 := by dsimp only [Q]; rw [← pow_mul,hKmul]; exact hacc
  cases hx : List.finRange r with
  | nil =>
    have h := congrArg List.length hx
    simp at h; omega
  | cons i l =>
    have hn' : (i :: l).Nodup := hx ▸ List.nodup_finRange r
    have hlen : r=l.length+1 := by simpa using congrArg List.length hx
    have hf : (2*m+1)*l.length+1 ≤ K := by dsimp only [K]; nlinarith [Nat.zero_le (l.length*m)]
    have hFire := amplify ha.le hDpos.le h1 (by linarith : 1 ≤ a*W) (by linarith : 32 ≤ D*W)
      ((2*m+1)*l.length) K hf
    obtain ⟨I,hI⟩ := combined hn hr i l hn' m hm hg hg' ha ha' hs he hsn hgs hD hDs hD' hDpos hγ hR hε h0
      (show 1024 ≤ Q by linarith) (show (r : ℝ)+2 ≤ Q by linarith)
      (haW.trans (mul_le_mul_of_nonneg_left hQW ha.le)) (by linarith : 4 ≤ D*Q) hlevel hFire
      (repeat_bound m hm i l (by omega : l.length ≤ r) hr (by linarith : 8 ≤ W)) hQacc B hB
    exact ⟨I,by simpa only [show r-1=l.length by omega] using hI⟩

end LongTails.Proofs.SeparableLogisticFiniteScale

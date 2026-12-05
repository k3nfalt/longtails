import LongTails.Proofs.SeparableLogisticCopiedWitness
import LongTails.Proofs.SeparableLogisticCopiedModerate
import Mathlib.Data.List.FinRange

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticCopiedModerate

namespace LongTails.Proofs.SeparableLogisticStaircaseScale

lemma schedule_le {ι : Type*} (m : ℕ) (hm : 0 < m) (i : ι) (l : List ι) :
    (schedule m i l).length ≤ (2*m)^l.length := by
  induction l generalizing i with
  | nil => simp [schedule]
  | cons j t ih =>
    simp only [schedule,length_repeats,List.length_cons,pow_succ]
    have hh := ih j
    have hpos : 1 ≤ (2*m)^t.length := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left m hh,Nat.mul_le_mul_left m hpos]

lemma schedule_room {ι : Type*} (m : ℕ) (hm : 0 < m) (i : ι)
    (l : List ι) {r : ℕ} (hl : l.length ≤ r) (hr : 2 ≤ r) {W : ℝ} (hw : 8 ≤ W) :
    ((schedule m i l).length : ℝ)+4 ≤ W^(4*r*(m+1)) := by
  have hmw : 2*m ≤ (2:ℕ)^(m+1) := by
    have hh : m < 2^m := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  have hwp : 1 ≤ W := by linarith
  have hbase : (2*(m : ℝ)) ≤ W^(m+1) := (show 2*(m : ℝ) ≤ (2:ℝ)^(m+1) by exact_mod_cast hmw).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have hs := schedule_le m hm i l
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

lemma amplified {a D W : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hw : 1 ≤ W)
    (haW : 1 ≤ a*W) (hDW : 32 ≤ D*W) (k K : ℕ) (hk : k+1 ≤ K) :
    32 ≤ a^k*D*W^K := by
  have hh := one_le_pow₀ (n := k) haW
  calc
    _ ≤ D*W := hDW
    _ ≤ (a*W)^k*(D*W) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (mul_nonneg hD (by linarith : 0 ≤ W))
    _ = a^k*D*W^(k+1) := by rw [mul_pow,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hk) (by positivity)

lemma geometry {R q G N s D : ℝ} (hR : 2 ≤ R) (hRN : R ≤ N) (hq : 0 < q) (hq' : q ≤ 1)
    (hG0 : 0 < G) (hG : G*(R+(N+R)^2/(N^2-R)+q) ≤ 1) (hs : s=1-q*G/4) (hD : D=q*G/64) :
    0 < s-R*G ∧ G+R*(G+(s+2*D)/N)^2/(s-R*G)+24*D^2 ≤ 1 ∧
      G+R*(G+s/N)^2/(s-R*G) ≤ 1 ∧ G*(R+1) ≤ 1 := by
  have hRp : 0 < R := by linarith
  have hN2 : 2 ≤ N := by linarith
  have hNp : 0 < N := by linarith
  have hNN : 2*N ≤ N^2 := by nlinarith only [hN2]
  have hM : N^2/2 ≤ N^2-R := by linarith only [hNN,hRN]
  have hMp : 0 < N^2-R := by nlinarith only [hM,hNp]
  set T := (N+R)^2/(N^2-R) with hTdef
  have hT : T*(N^2-R) = (N+R)^2 := div_mul_cancel₀ _ hMp.ne'
  have hT1 : 1 ≤ T := by
    rw [hTdef,le_div_iff₀ hMp]
    nlinarith only [hRp,hNp]
  have hGq : 0 < G*q := mul_pos hG0 hq
  have hGqG : G*q ≤ G := by nlinarith only [hG0,hq']
  have hGT : G ≤ G*T := by nlinarith only [hG0,hT1]
  have hGC : G*(R+T) ≤ 1-G*q := by linarith only [hG]
  have hG1 : G*(R+1) ≤ 1 := by linarith only [hGC,hGT,hGq]
  have hGR : R*G ≤ 1 := by linarith only [hG1,hG0]
  have hG3 : 3*G ≤ 1 := by nlinarith only [hG1,hG0,hR]
  have hD0 : 0 < D := by rw [hD]; positivity
  have hDG : D ≤ G/64 := by rw [hD]; linarith only [hGqG]
  have hD' : D ≤ 1/192 := by linarith only [hDG,hG3]
  have hs1 : s ≤ 1 := by rw [hs]; linarith only [hGq]
  have hs7 : 7/8 ≤ s := by rw [hs]; linarith only [hGqG,hG3]
  have hρ : 0 < s-R*G := by rw [hs]; linarith only [hGC,hGT,hGq,hGqG,hG0]
  have hρ1 : s-R*G ≤ 1 := by nlinarith only [hs1,hRp,hG0]
  let u := N⁻¹
  have huN : u*N = 1 := inv_mul_cancel₀ hNp.ne'
  have hu0 : 0 < u := inv_pos.mpr hNp
  have hu2 : u ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_left hN2 hu0.le
    linarith only [this,huN]
  have hRu : R*u ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hRN hu0.le
    linarith only [this,huN]
  have hkey : G*q/2*N^2 ≤ N^2-G*(N^2*(1+R)+2*R*N)-R := by
    have h1 := mul_le_mul_of_nonneg_left hGC hMp.le
    have h3 : (N^2-R)*(G*(R+T)) = G*(R*(N^2-R)+(N+R)^2) := by rw [← hT]; ring
    have h4 := mul_le_mul_of_nonneg_right hM hGq.le
    rw [h3] at h1
    linarith only [h1,h4]
  have hF0 : G*q/2 ≤ 1-G*(1+R)-2*R*G*u-R*u^2 := by
    have h := mul_le_mul_of_nonneg_left hkey (sq_nonneg u)
    have e1 : u^2*(G*q/2*N^2) = G*q/2*(u*N)^2 := by ring
    have e2 : u^2*(N^2-G*(N^2*(1+R)+2*R*N)-R) =
        (u*N)^2-G*((u*N)^2*(1+R)+2*R*u*(u*N))-R*u^2 := by ring
    rw [e1,e2,huN] at h
    linarith only [h]
  have hω0 : 0 ≤ (s+2*D)*u := by positivity
  have hω : (s+2*D)*u ≤ u+2*D*u := by
    have := mul_le_mul_of_nonneg_right (show s+2*D ≤ 1+2*D by linarith only [hs1]) hu0.le
    linarith only [this]
  have hDu : D*u ≤ D/2 := by
    have := mul_le_mul_of_nonneg_left hu2 hD0.le
    linarith only [this]
  have hDu0 : 0 ≤ D*u := by positivity
  have ht1 : D*u*(R*G) ≤ D/2 := by
    have := mul_le_mul_of_nonneg_left hGR hDu0
    linarith only [this,hDu]
  have hv : 2*u+2*D*u ≤ 3/2 := by linarith only [hu2,hDu,hD']
  have hv0 : 0 ≤ 2*u+2*D*u := by positivity
  have ht2 : D*(R*u)*(2*u+2*D*u) ≤ D*(3/2) := by
    have h1 : D*(R*u) ≤ D := by
      have := mul_le_mul_of_nonneg_left hRu hD0.le
      linarith only [this]
    have h2 := mul_le_mul h1 hv hv0 hD0.le
    linarith only [h2]
  have hsq : R*(G+(s+2*D)*u)^2 ≤ R*(G+(u+2*D*u))^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hω]) 2) hRp.le
  have hexp : R*(G+(u+2*D*u))^2 =
      R*(G+u)^2+4*(D*u*(R*G))+2*(D*(R*u)*(2*u+2*D*u)) := by ring
  have h24 : 24*D^2*(s-R*G) ≤ D := by
    have h1 : 24*D^2 ≤ D := by nlinarith only [hD0,hD']
    have h2 := mul_le_mul_of_nonneg_left hρ1 (show 0 ≤ 24*D^2 by positivity)
    linarith only [h1,h2]
  have he : (1-G)*(q*G/4) ≤ q*G/4 := by nlinarith only [hG0,hGq]
  have hmain : R*(G+(s+2*D)/N)^2 ≤ (1-G-24*D^2)*(s-R*G) := by
    rw [div_eq_mul_inv]
    change R*(G+(s+2*D)*u)^2 ≤ _
    have hid : (1-G-24*D^2)*(s-R*G) = (1-G)*(1-R*G)-(1-G)*(q*G/4)-24*D^2*(s-R*G) := by
      rw [hs]; ring
    have hid2 : (1-G)*(1-R*G)-R*(G+u)^2 = 1-G*(1+R)-2*R*G*u-R*u^2 := by ring
    have hDq : D = G*q/64 := by rw [hD]; ring
    rw [hid]
    linarith only [hsq,hexp,ht1,ht2,h24,he,hid2,hF0,hDq,hGq]
  have hdiv : R*(G+(s+2*D)/N)^2/(s-R*G) ≤ 1-G-24*D^2 := by
    rw [div_le_iff₀ hρ]; exact hmain
  refine ⟨hρ,by linarith only [hdiv],?_,hG1⟩
  have hle : R*(G+s/N)^2/(s-R*G) ≤ R*(G+(s+2*D)/N)^2/(s-R*G) := by
    apply div_le_div_of_nonneg_right _ hρ.le
    apply mul_le_mul_of_nonneg_left _ hRp.le
    apply pow_le_pow_left₀ (by positivity)
    have : s/N ≤ (s+2*D)/N := div_le_div_of_nonneg_right (by linarith only [hD0]) hNp.le
    linarith only [this]
  nlinarith only [hle,hdiv,sq_nonneg D]

end LongTails.Proofs.SeparableLogisticStaircaseScale

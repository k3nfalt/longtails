import LongTails.Proofs.SeparableLogisticAttenuatedHorizon
import LongTails.Proofs.SeparableLogisticLowerExecution

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticFineProfile

set_option exponentiation.threshold 32768

lemma attenuation_room {H L g c X : ℝ} (hg : 0 < g) (hc : 0 < c) (hinv : c*g^2=1)
    (hL : L=1+Real.log H) (hH : 2^16384 ≤ H) (hcap : 81*2^78*L ≤ c)
    (hX : X=2^40*g*L*Real.sqrt L) (hweak : c < 2^76*L^3) :
    2^1024 ≤ H*(g/Real.exp X)^4 := by
  have hp : 0 < H := by linarith only [hH]
  have hlog := Real.log_le_log (by positivity) hH
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hl : 0 < L := by linarith only [hL,hlog,Real.log_two_gt_d9]
  have hx : 2^40*g*Real.sqrt L ≤ 2/9 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hl.le]
    nlinarith only [mul_le_mul_of_nonneg_right hcap (sq_nonneg g),hinv]
  have hX' := mul_le_mul_of_nonneg_right hx hl.le
  have hlogc := Real.log_le_log hc hweak.le
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlogc
  have hd := Real.log_le_sub_one_of_pos (show 0 < L/512 by positivity)
  rw [Real.log_div hl.ne' (by norm_num),show (512:ℝ)=2^9 by norm_num,Real.log_pow] at hd
  have hi := congrArg Real.log hinv
  rw [Real.log_mul hc.ne' (by positivity),Real.log_pow,Real.log_one] at hi
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hp.ne' (by positivity),Real.log_pow,Real.log_pow,Real.log_div hg.ne' (Real.exp_pos _).ne',Real.log_exp]
  norm_num only [Nat.cast_ofNat] at *
  nlinarith only [hd,hlog,hlogc,hi,hX,hX',hL,Real.log_two_gt_d9]

lemma room {H g : ℝ} (hg : 0 < g) (hH : 2^16384 ≤ H) (wide : 1 ≤ H*g^2)
    (hcap : 81*2^78*(1+Real.log H) ≤ 1/g^2) :
    2^4096 ≤ H^11*(g/Real.exp (SeparableLogisticAttenuatedHorizon.distance H g))^20 := by
  set L := 1+Real.log H with hL
  set X := SeparableLogisticAttenuatedHorizon.distance H g with hX
  have hp : 0 < H := by linarith only [hH]
  have hinv : 1/g^2*g^2=1 := by field_simp
  by_cases deep : 2^76*L^3 ≤ 1/g^2
  · have l0 : 0 ≤ L := by
      rw [hL]; linarith only [Real.log_nonneg (show 1 ≤ H by linarith only [hH])]
    have square : X^2 ≤ 4^2 := by
      have e : X^2=2^80*g^2*L^3 := by
        rw [hX,SeparableLogisticAttenuatedHorizon.distance,← hL,mul_pow,Real.sq_sqrt l0]; ring
      rw [e]; nlinarith only [mul_le_mul_of_nonneg_right deep (sq_nonneg g),hinv]
    have X4 : X ≤ 4 := le_of_pow_le_pow_left₀ (by decide) (by norm_num) square
    have e : Real.exp X ≤ 2^7 := by
      have a := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
      rw [← Real.exp_nat_mul] at a
      exact (Real.exp_le_exp.mpr X4).trans (by norm_num at a ⊢; linarith only [a])
    have d : g/2^7 ≤ g/Real.exp X := div_le_div_of_nonneg_left hg.le (Real.exp_pos _) e
    have w := one_le_pow₀ wide (n := 10)
    calc
      _ ≤ H/2^140 := by rw [le_div_iff₀ (by positivity)]; linarith only [hH]
      _ ≤ H*(H*g^2)^10/2^140 := div_le_div_of_nonneg_right (le_mul_of_one_le_right hp.le w) (by positivity)
      _ = H^11*(g/2^7)^20 := by rw [div_pow,← pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d 20) (by positivity)
  · have a := attenuation_room hg (by positivity : 0 < 1/g^2) hinv hL hH hcap (X := X) rfl (lt_of_not_ge deep)
    have b := pow_le_pow_left₀ (by positivity) a 5
    have c := one_le_pow₀ (show 1 ≤ H by linarith only [hH]) (n := 6)
    calc
      _ ≤ ((2:ℝ)^1024)^5 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      _ ≤ (H*(g/Real.exp X)^4)^5 := b
      _ ≤ H^6*(H*(g/Real.exp X)^4)^5 := le_mul_of_one_le_left (by positivity) c
      _ = _ := by ring

lemma attenuated_discount {X : ℝ} :
    2^486*(Real.exp X)^3 ≤ 2^18000*Real.exp (3*max 0 (X-4)) := by
  have h : 3*X ≤ 12+3*max 0 (X-4) := by linarith only [le_max_right (0:ℝ) (X-4)]
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_add,show Real.exp (3*X)=(Real.exp X)^3 by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul X 3] at he
  have hsmall : Real.exp 12 ≤ 3^12 := by
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat,mul_one] using pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 12
  have h' := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (3*max 0 (X-4))).le
  linarith only [he,h',Real.exp_pos (3*max 0 (X-4))]

lemma small_at {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H) (hn : 128*(1+Real.log H) ≤ (p.n:ℝ))
    (hH : H ≤ 2^16384) (t : ℕ) (ht : t ≤ ⌊H/(2^18000*g^2)⌋₊) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hn' : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hHp := hn'.trans hnH
  have hp : 0 < H := by linarith only [hHp]
  have h128 : 128 ≤ H := by linarith only [Real.log_nonneg hHp,hn,hnH]
  have hl : 3 ≤ Real.log H := (Real.le_log_iff_exp_le hp).mpr (by
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh; linarith only [hh,h128])
  have hn512 : 512 ≤ (p.n:ℕ) := by exact_mod_cast (show 512 ≤ (p.n:ℝ) by linarith only [hn,hl])
  have he512 : p.ε ≤ 1/512 := by
    nlinarith only [hscale,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤128) h128 2) hε.le]
  by_cases hg' : g ≤ 1/8
  · have hratio : p.γ/p.R=g := (div_eq_iff hR.ne').mpr (by linarith only [hγ])
    have hlog : 1 ≤ Real.log (1/(16*p.ε)) := (Real.le_log_iff_exp_le (by positivity)).mpr
      ((Real.exp_one_lt_three.le).trans ((le_div_iff₀ (by positivity)).mpr (by linarith only [he512])))
    have hs : 1 ≤ min (p.n:ℝ) (Real.log (1/(16*p.ε))/p.ε) :=
      le_min hn' ((le_div_iff₀ hε).mpr (by linarith only [hlog,he512]))
    obtain ⟨D,hD⟩ := SeparableLogisticHardInstance.exists_hard p hn512 hε he512 hR
      (hγ ▸ mul_pos hR hg) (hratio ▸ hg')
    refine ⟨D,hD η hη t (((Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))).trans ?_)⟩
    rw [hratio]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hH (sq_nonneg g),mul_le_mul_of_nonneg_right hs (sq_nonneg g)]
  · have hz : H/(2^18000*g^2) < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [hH,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) (le_of_not_ge hg') 2]
    have ht₀ : t=0 := Nat.eq_zero_of_le_zero (ht.trans_eq (Nat.floor_eq_zero.mpr hz))
    exact ⟨P,by simpa only [ht₀,Function.iterate_zero_apply,loss_zero] using he⟩

lemma at_scale {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H) (hn : 128*(1+Real.log H) ≤ (p.n:ℝ))
    (hcap : 81*2^78*(1+Real.log H) ≤ 1/g^2) (room : 1 ≤ H*g^2) (t : ℕ) :
    let X := SeparableLogisticAttenuatedHorizon.distance H g
    t ≤ ⌊H/(2^18000*g^2*Real.exp (3*max 0 (X-4)))⌋₊ →
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let c := 1/g^2
  let L := 1+Real.log H
  let X := SeparableLogisticAttenuatedHorizon.distance H g
  let E := Real.exp (3*max 0 (X-4))
  dsimp only
  intro ht
  change t ≤ ⌊H/(2^18000*g^2*E)⌋₊ at ht
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg (by norm_num) (le_max_left _ _))
  have hHp := (show 1 ≤ (p.n:ℝ) by exact_mod_cast p.n.pos).trans hnH
  have hp : 0 < H := by linarith only [hHp]
  have he₁ : 2^18000*g^2 ≤ 2^18000*g^2*E := le_mul_of_one_le_right (by positivity) hE
  by_cases hH : 2^16384 ≤ H
  · have gap : 2^80*g^2*(1+Real.log H) ≤ 1 := by
      have a := (le_div_iff₀ (sq_pos_of_pos hg)).mp hcap
      have l : 0 ≤ 1+Real.log H := by linarith only [Real.log_nonneg hHp]
      nlinarith only [a,mul_nonneg (sq_nonneg g) l]
    obtain ⟨I,hI⟩ := SeparableLogisticAttenuatedHorizon.hard P hg hR hγ hη hε he hscale hnH
      (by linarith only [hH]) gap (SeparableLogisticFineProfile.room hg hH room hcap) hn
    refine ⟨I,hI t (ht.trans (Nat.floor_mono ?_))⟩
    change H/(2^18000*g^2*E) ≤ H/(2^486*g^2*(Real.exp X)^3)
    apply div_le_div_of_nonneg_left hp.le (by positivity)
    have hh := mul_le_mul_of_nonneg_right (attenuated_discount (X := X)) (sq_nonneg g)
    dsimp only [E]; linarith only [hh]
  · exact small_at P hg hR hγ hη hε he hscale hnH hn (le_of_not_ge hH) t
      (ht.trans (Nat.floor_mono (div_le_div_of_nonneg_left hp.le (by positivity) he₁)))

def retarget {p : Params} (D : Data p) (ε : ℝ) : Data {p with ε := ε} :=
  ⟨D.x,D.positive⟩

lemma transfer {p : Params} {ε η : ℝ} (hε : p.ε ≤ ε) {t : ℕ}
    (D : Instance {p with ε := ε})
    (hD : ε < loss D.val ((stoppedStep D.val η)^[t] 0)) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let I : Instance p := ⟨retarget D.val p.ε,D.property⟩
  have hf (j : ℕ) (hj : j ≤ t) : ε < loss I.val ((step I.val η)^[j] 0) := by
    apply lt_of_not_ge
    intro hitt
    exact hD.not_ge (stopped_reaches D.val η hj hitt)
  refine ⟨I,?_⟩
  rw [stopped_of_miss I.val η t (fun j hj => lt_of_le_of_lt hε (hf j hj.le))]
  exact lt_of_le_of_lt hε (hf t le_rfl)

lemma at_smaller_scale {p : Params} {g H Y η : ℝ} (P : Instance p)
    (hg : 0 < g) (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η)
    (hH : 0 < H) (hscale : p.ε*H^2=1) (hYH : Y ≤ H) (hnY : (p.n:ℝ) ≤ Y)
    (hn : 128*(1+Real.log Y) ≤ (p.n:ℝ)) (hc : 81*2^78*(1+Real.log Y) ≤ 1/g^2)
    (cY : 1/g^2 ≤ Y) (t : ℕ) :
    let c := 1/g^2
    let X := SeparableLogisticAttenuatedHorizon.distance Y g
    t ≤ ⌊c*Y/(2^18000*Real.exp (3*max 0 (X-4)))⌋₊ →
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  intro c X ht
  have y1 := (show 1 ≤ (p.n:ℝ) by exact_mod_cast p.n.pos).trans hnY
  have y128 : 128 ≤ Y := by linarith only [Real.log_nonneg y1,hn,hnY]
  have yPos : 0 < Y := by linarith only [y1]
  have accuracy : p.ε ≤ 1/Y^2 := by
    rw [(eq_div_iff (sq_pos_of_pos hH).ne').mpr hscale]
    exact one_div_le_one_div_of_le (sq_pos_of_pos yPos) (pow_le_pow_left₀ yPos.le hYH 2)
  have belowStart : 1/Y^2 < Real.log 2 := by
    apply (div_lt_iff₀ (sq_pos_of_pos yPos)).mpr
    nlinarith only [mul_le_mul Real.log_two_gt_d9.le
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 128) y128 2)
      (by positivity) (show 0 ≤ Real.log 2 by positivity)]
  let Q : Instance {p with ε := 1/Y^2} := ⟨retarget P.val _,P.property⟩
  obtain ⟨I,miss⟩ := at_scale Q hg hR hγ hη (by change 0 < 1/Y^2; positivity) belowStart
    (show 1/Y^2*Y^2=1 by field_simp) hnY hn hc ((div_le_iff₀ (sq_pos_of_pos hg)).mp cY) t (ht.trans (Nat.floor_mono (by
      dsimp only [c,X]; exact le_of_eq (by ring))))
  exact transfer accuracy I miss

end LongTails.Proofs.SeparableLogisticFineProfile

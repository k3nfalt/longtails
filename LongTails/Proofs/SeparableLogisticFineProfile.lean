import LongTails.Proofs.SeparableLogisticAttenuatedHorizon
import LongTails.Proofs.SeparableLogisticTimerHorizon
import LongTails.Proofs.SeparableLogisticWideHorizon
import LongTails.Proofs.SeparableLogisticLowerExecution

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticFineProfile

set_option exponentiation.threshold 32768

lemma logarithmic_room {H : ℝ} (hH : 2^16384 ≤ H) :
    2^2624*(1+Real.log H)^6 ≤ H := by
  have hp : 0 < H := by linarith only [hH]
  have hy : 1 ≤ Real.log H := (Real.le_log_iff_exp_le hp).mpr (by linarith only [Real.exp_one_lt_three,hH])
  have hx := Real.pow_div_factorial_le_exp _ (show 0 ≤ Real.log H/2 by linarith only [hy]) 6
  have he : Real.exp (Real.log H/2)=Real.sqrt H := by
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [sq,← Real.exp_add,add_halves,Real.exp_log hp,Real.sq_sqrt hp.le]
  rw [he] at hx
  norm_num at hx
  have hs : (2:ℝ)^3000 ≤ Real.sqrt H := (Real.le_sqrt (by positivity) hp.le).mpr (by linarith only [hH])
  have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg H)
  rw [← sq,Real.sq_sqrt hp.le] at hh
  have hl := pow_le_pow_left₀ (show 0 ≤ 1+Real.log H by linarith only [hy])
    (show 1+Real.log H ≤ 2*Real.log H by linarith only [hy]) 6
  nlinarith only [hl,hx,hh,Real.sqrt_nonneg H]

lemma wide_room {H g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hH : 2^16384 ≤ H) (hc : 1 ≤ H*g^2) :
    2^4096 ≤ H*g^(15/14:ℝ) := by
  have hp : 0 < H := by linarith only [hH]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  have hpow : g^6 ≤ (g^(15/14:ℝ))^4 := by
    rw [← Real.rpow_natCast g 6,← Real.rpow_natCast (g^(15/14:ℝ)) 4,← Real.rpow_mul hg.le]
    exact Real.rpow_le_rpow_of_exponent_ge hg hg' (by norm_num)
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) hc) hp.le
  rw [mul_pow]
  nlinarith only [hH,hh,mul_le_mul_of_nonneg_left hpow (pow_nonneg hp.le 4)]

lemma dense {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g) (hg' : g ≤ 1)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H) (hn : 128*(1+Real.log H) ≤ (p.n:ℝ))
    (hH : 2^16384 ≤ H) (hc : 2^76*(1+Real.log H)^3 ≤ 1/g^2) :
    ∃ I : Instance p,∀ t ≤ ⌊H/(2^18000*g^2*max 1 (Real.log (1/g^2)/H))⌋₊,
      p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let c := 1/g^2
  let L := 1+Real.log H
  let A := max 1 (Real.log c/H)
  have hp : 0 < H := by linarith only [hH]
  have ha : 1 ≤ A := le_max_left _ _
  have hC : c*g^2=1 := by dsimp only [c]; field_simp
  have hbase : H/(2^18000*g^2*A) ≤ H/(2^18000*g^2) := by
    apply div_le_div_of_nonneg_left hp.le (by positivity)
    exact le_mul_of_one_le_right (by positivity) ha
  by_cases ht : H*g^2 ≤ 1
  · obtain ⟨I,hI⟩ := SeparableLogisticTimerHorizon.hard P hg hR hγ hη hε he hscale hnH
      (by linarith only [hH]) ht hn
    refine ⟨I,fun t hh => hI t (hh.trans (Nat.floor_mono ?_))⟩
    change H/(2^18000*g^2*A) ≤ H^2/(2^512*g^2*max H (2^130*Real.log c))
    have hlog : Real.log c ≤ A*H := (div_le_iff₀ hp).mp (le_max_right _ _)
    have hz : max H (2^130*Real.log c) ≤ 2^130*(A*H) := by
      apply max_le
      · have h := le_mul_of_one_le_left hp.le ha
        linarith only [h,hp.le]
      · gcongr
    rw [div_le_div_iff₀ (by positivity [ha]) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hz (mul_nonneg hp.le (sq_nonneg g))
    nlinarith only [h,mul_nonneg (sq_nonneg H) (mul_nonneg (sq_nonneg g) (show 0 ≤ A by linarith only [ha]))]
  by_cases hw : 2^800*L^3 ≤ c
  · have hcrit := (le_div_iff₀ (sq_pos_of_pos hg)).mp hw
    obtain ⟨I,hI⟩ := SeparableLogisticWideHorizon.second P hg hR hγ hη hε he hscale hnH hn
      (by change 2^800*g^2*L^3 ≤ 1; linarith only [hcrit]) (wide_room hg hg' hH (le_of_not_ge ht))
    exact ⟨I,fun t hh => hI t (hh.trans (Nat.floor_mono hbase))⟩
  · have hlog := logarithmic_room hH
    have hl : 0 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg (by linarith only [hH] : 1 ≤ H)]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ c) (le_of_not_ge hw) 2
    have hbig : 2^1024 ≤ H*g^4 := by
      have h₁ : 2^1024*c^2 ≤ H := by change 2^2624*L^6 ≤ H at hlog; nlinarith only [hsq,hlog]
      have hh := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hg.le 4)
      have heq : c^2*g^4=1 := by dsimp only [c]; field_simp
      nlinarith only [hh,heq]
    obtain ⟨I,hI⟩ := SeparableLogisticWideHorizon.first P hg hR hγ hη hε he hscale hnH hn
      (by have hh := (le_div_iff₀ (sq_pos_of_pos hg)).mp hc; linarith only [hh]) hbig
    have hden : 2^440*g^2 ≤ 2^18000*g^2 := by nlinarith only [sq_nonneg g]
    exact ⟨I,fun t hh => hI t (hh.trans (Nat.floor_mono (hbase.trans (div_le_div_of_nonneg_left hp.le (by positivity) hden))))⟩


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

lemma attenuated_discount {X : ℝ} :
    2^440*(Real.exp X)^3 ≤ 2^18000*Real.exp (3*max 0 (X-4)) := by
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
    apply SeparableLogisticLowerExecution.instance_at_budget p hε he (hγ ▸ mul_pos hR hg) ⟨P⟩ η hη t
    rw [hratio,ite_eq_left ⟨hn512,he512,hg'⟩]
    apply ht.trans (Nat.floor_mono _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hH (sq_nonneg g),mul_le_mul_of_nonneg_right hs (sq_nonneg g)]
  · have hz : H/(2^18000*g^2) < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [hH,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) (le_of_not_ge hg') 2]
    have ht₀ : t=0 := Nat.eq_zero_of_le_zero (ht.trans_eq (Nat.floor_eq_zero.mpr hz))
    exact ⟨P,by simpa only [ht₀,Function.iterate_zero_apply,loss_zero] using he⟩


lemma at_scale {p : Params} {g H η : ℝ} (P : Instance p) (hg : 0 < g) (hg' : g ≤ 1)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (hscale : p.ε*H^2=1) (hnH : (p.n:ℝ) ≤ H) (hn : 128*(1+Real.log H) ≤ (p.n:ℝ))
    (hcap : 81*2^78*(1+Real.log H) ≤ 1/g^2) (t : ℕ) :
    let X := SeparableLogisticAttenuatedHorizon.distance H g
    t ≤ ⌊H/(2^18000*g^2*Real.exp (3*max 0 (X-4))*max 1 (Real.log (1/g^2)/H))⌋₊ →
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let c := 1/g^2
  let L := 1+Real.log H
  let A := max 1 (Real.log c/H)
  let X := SeparableLogisticAttenuatedHorizon.distance H g
  let E := Real.exp (3*max 0 (X-4))
  dsimp only
  intro ht
  change t ≤ ⌊H/(2^18000*g^2*E*A)⌋₊ at ht
  have ha : 1 ≤ A := le_max_left _ _
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg (by norm_num) (le_max_left _ _))
  have hHp := (show 1 ≤ (p.n:ℝ) by exact_mod_cast p.n.pos).trans hnH
  have hp : 0 < H := by linarith only [hHp]
  have he₁ : 2^18000*g^2 ≤ 2^18000*g^2*E := le_mul_of_one_le_right (by positivity) hE
  have he₂ : 2^18000*g^2*E ≤ 2^18000*g^2*E*A := le_mul_of_one_le_right (by positivity [hE]) ha
  by_cases hH : 2^16384 ≤ H
  · by_cases hmain : 2^76*L^3 ≤ c
    · obtain ⟨I,hI⟩ := dense P hg hg' hR hγ hη hε he hscale hnH hn hH hmain
      refine ⟨I,hI t (ht.trans (Nat.floor_mono ?_))⟩
      change H/(2^18000*g^2*E*A) ≤ H/(2^18000*g^2*A)
      apply div_le_div_of_nonneg_left hp.le (by positivity [ha])
      exact mul_le_mul_of_nonneg_right he₁ (by linarith only [ha])
    · have hc : c*g^2=1 := by dsimp only [c]; field_simp
      have hr := attenuation_room hg (show 0 < c by dsimp [c]; positivity) hc rfl hH hcap
        (X := X) rfl (lt_of_not_ge hmain)
      obtain ⟨I,hI⟩ := SeparableLogisticAttenuatedHorizon.hard P hg hg' hR hγ hη hε he hscale hnH hr hn
      refine ⟨I,hI t (ht.trans (Nat.floor_mono ?_))⟩
      change H/(2^18000*g^2*E*A) ≤ H/(2^440*g^2*(Real.exp X)^3)
      apply div_le_div_of_nonneg_left hp.le (by positivity)
      apply le_trans _ he₂
      have hh := mul_le_mul_of_nonneg_right (attenuated_discount (X := X)) (sq_nonneg g)
      dsimp only [E]; linarith only [hh]
  · exact small_at P hg hR hγ hη hε he hscale hnH hn (le_of_not_ge hH) t
      (ht.trans (Nat.floor_mono (div_le_div_of_nonneg_left hp.le (by positivity) (he₁.trans he₂))))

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

lemma proxy {p : Params} {g H M η : ℝ} (P : Instance p) (hg : 0 < g) (hg' : g ≤ 1)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hη : 0 < η) (hscale : p.ε*H^2=1) (hH : 0 < H)
    (t : ℕ) :
    let c := 1/g^2
    let Y := min H (Real.exp (min ((p.n:ℝ)/128) (c/(81*2^78))-1))
    let L := 1+Real.log Y
    let X := 2^40*g*L*Real.sqrt L
    (p.n:ℝ) ≤ Y → t ≤ ⌊c*min M Y/(2^18000*Real.exp (3*max 0 (X-4))*max 1 (Real.log c/Y))⌋₊ →
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let c := 1/g^2
  let Y := min H (Real.exp (min ((p.n:ℝ)/128) (c/(81*2^78))-1))
  let E := Real.exp (3*max 0 (SeparableLogisticAttenuatedHorizon.distance Y g-4))
  let A := max 1 (Real.log c/Y)
  dsimp only
  intro hn ht
  change (p.n:ℝ) ≤ Y at hn
  change t ≤ ⌊c*min M Y/(2^18000*E*A)⌋₊ at ht
  have hy₁ := (show 1 ≤ (p.n:ℝ) by exact_mod_cast p.n.pos).trans hn
  have hy : 0 < Y := by linarith only [hy₁]
  have hlog := (Real.log_le_iff_le_exp hy).mpr (min_le_right H (Real.exp (min ((p.n:ℝ)/128) (c/(81*2^78))-1)))
  have hN : 128*(1+Real.log Y) ≤ (p.n:ℝ) := by linarith only [hlog,min_le_left ((p.n:ℝ)/128) (c/(81*2^78))]
  have hC : 81*2^78*(1+Real.log Y) ≤ c := by linarith only [hlog,min_le_right ((p.n:ℝ)/128) (c/(81*2^78))]
  have hsize : 128 ≤ Y := by linarith only [Real.log_nonneg hy₁,hN,hn]
  have hYH : Y ≤ H := min_le_left _ _
  have hε : p.ε=1/H^2 := (eq_div_iff (sq_pos_of_pos hH).ne').mpr hscale
  have he : p.ε ≤ 1/Y^2 := hε ▸ one_div_le_one_div_of_le (sq_pos_of_pos hy) (pow_le_pow_left₀ hy.le hYH 2)
  have hlow : 1/Y^2 < Real.log 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hy)]
    nlinarith only [mul_le_mul Real.log_two_gt_d9.le (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤128) hsize 2)
      (by positivity) (show 0 ≤ Real.log 2 by positivity),Real.log_two_gt_d9]
  let P' : Instance {p with ε := 1/Y^2} := ⟨retarget P.val _,P.property⟩
  obtain ⟨I,hI⟩ := at_scale P' hg hg' hR hγ hη (by change 0 < 1/Y^2; positivity) hlow
    (show 1/Y^2*Y^2=1 by field_simp) hn hN hC t (ht.trans (Nat.floor_mono (by
      change c*min M Y/(2^18000*E*A) ≤ Y/(2^18000*g^2*E*A)
      have ha : 1 ≤ A := le_max_left _ _
      have hc : 0 ≤ c := by dsimp [c]; positivity
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right M Y) hc) (by positivity [ha])).trans_eq
      dsimp only [c]; ring)))
  exact transfer he I hI

end LongTails.Proofs.SeparableLogisticFineProfile

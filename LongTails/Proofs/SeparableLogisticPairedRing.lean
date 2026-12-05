import LongTails.Proofs.SeparableLogisticRingBudget
import LongTails.Proofs.SeparableLogisticPairedPath

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticRingFiring
open LongTails.Proofs.SeparableLogisticRingPath (above above_mono)
open LongTails.Proofs.SeparableLogisticPairedPath
open LongTails.Proofs.SeparableLogisticSchedule (length_repeats)

namespace LongTails.Proofs.SeparableLogisticPairedRing

def pair4 (q b : ℝ) (j i : Fin 4) : ℝ :=
  if i=j then 1 else if (i:ℕ)/2=(j:ℕ)/2 then -q else -b

lemma pair4_coupled {q b : ℝ} (hb : 0 ≤ b) (hbq : b ≤ q) (hq : q ≤ 1) (hσ : q+2*b ≤ 1) :
    Coupled (pair4 q b) b (q+2*b) where
  diag := fun i => by simp [pair4]
  symm := fun i j => by fin_cases i <;> fin_cases j <;> simp [pair4]
  low := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [pair4] at h ⊢ <;> linarith
  bound := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [pair4,abs_le] <;> constructor <;> linarith
  sum := fun j => by
    fin_cases j <;> simp [Fin.sum_univ_four,pair4] <;> ring
  pos := hb
  cap := hσ

set_option maxHeartbeats 1600000 in
lemma paired {p : Params} {N : ℕ} (hn : 4+N=(p.n : ℕ)) (hN1 : 1 ≤ N)
    {g c Λ : ℝ} (hg : 0 < g) (hcg : c*g^2 = 1) (hc : 100 ≤ c)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hΛ : Λ = Real.log (1/(2*(p.n : ℝ)*p.ε)))
    (a d M : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hga : (a : ℝ)*(336/c) ≤ Λ/24-Real.log (2048*c))
    (hgd : (d : ℝ)*(6*Real.log c) ≤ Λ/24-Real.log (2048*c))
    (hM : 10*c ≤ M)
    (hUM : 25*(M : ℝ)*Real.log (1024*M*(4*(a : ℝ)^2*d+1)) ≤ Λ/2)
    (hT : 4*(a : ℝ)^2*d+4 ≤ Real.exp (Λ/24)) (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ j ≤ a^2*d,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hG : g^2 = 1/c := by rw [eq_div_iff hc0.ne']; linarith only [hcg]
  have hg2 : 0 < g^2 := by positivity
  have hg100 : g^2 ≤ 1/100 := by
    rw [hG]; exact one_div_le_one_div_of_le (by norm_num) hc
  let b := g^2
  let q := 1-14*g^2
  let s := 12*g^2
  let D := g^2/64
  let Q := Real.exp (Λ/24)
  let T₀ := 4*(a : ℝ)^2*d+1
  let U := 1024*(M : ℝ)*T₀
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have h4 : ((4:ℕ):ℝ) = 4 := by norm_num
  have hq0 : 1/2 ≤ q := by dsimp only [q]; linarith only [hg100]
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith only [hg2]
  have hbq : b ≤ q := by dsimp only [b,q]; linarith only [hg100]
  have hC := pair4_coupled hg2.le hbq hq1 (by dsimp only [q,b]; linarith only [hg2])
  have hσ : q+2*b = 1-s := by dsimp only [q,b,s]; ring
  rw [hσ] at hC
  let t : List (ℝ × ℕ × Fin 4) := [(q,a,1),(b,d,2),(q,a,3)]
  let l := nest (0 : Fin 4) t
  have hch : chained (pair4 q b) (0 : Fin 4) t := by
    refine ⟨?_,by linarith only [hq0],hq1,ha,?_,hg2.le,by linarith only [hg100],hd,?_,
      by linarith only [hq0],hq1,ha,trivial⟩ <;> simp [pair4]
  have hnod : ((0 : Fin 4) :: rows t).Nodup := by simp [t,rows]
  have hlen : (l.length : ℝ) = a*(1+d*(1+a*(1+1))) := by
    simp [l,t,nest,length_repeats]
    left; ring
  have hlen4 : (l.length : ℝ) ≤ 4*(a : ℝ)^2*d := by
    rw [hlen]
    nlinarith only [ha',hd',mul_le_mul ha' hd' (by norm_num) (by linarith only [ha']),
      mul_nonneg (mul_nonneg (by linarith only [ha'] : (0:ℝ) ≤ a) (by linarith only [ha'] : (0:ℝ) ≤ a))
        (by linarith only [hd'] : (0:ℝ) ≤ d-1)]
  have hsize : a^2*d ≤ l.length := by
    have := size_le (0 : Fin 4) t
    simp only [t,size,mul_one] at this
    calc a^2*d = a*(d*a) := by ring
      _ ≤ _ := this
  have hE : 0 < Λ/24-Real.log (2048*c) := by
    have : 0 < (a : ℝ)*(336/c) := by positivity
    linarith only [this,hga]
  have hQpos : 0 < Q := Real.exp_pos _
  have hQc : 2048*c ≤ Q := by
    have h1 : Real.exp (Real.log (2048*c)) ≤ Real.exp (Λ/24) :=
      Real.exp_le_exp.mpr (by linarith only [hE])
    rwa [Real.exp_log (by positivity)] at h1
  have hlogc : 0 < Real.log c := Real.log_pos (by linarith only [hc])
  have hΛ0 : 0 < Λ := by
    have : 0 ≤ Real.log (2048*c) := Real.log_nonneg (by linarith only [hc])
    linarith only [hE,this]
  have hlogq : -(28/c) ≤ Real.log q := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < q by linarith only [hq0])
    have h2 : q⁻¹ ≤ 1+28*g^2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith only [hq0])]
      dsimp only [q]; nlinarith only [hg100,hg2]
    have h3 : 28/c = 28*g^2 := by rw [hG]; ring
    linarith only [h1,h2,h3]
  have hlogb : Real.log b = -Real.log c := by
    dsimp only [b]; rw [hG,one_div,Real.log_inv]
  have hgainpos : 0 < gain t := by
    simp only [t,gain]; positivity
  have hloggain : -(Λ/24-Real.log (2048*c)) ≤ Real.log (gain t) := by
    have hq' : 0 < q := by linarith only [hq0]
    have e : Real.log (gain t) = 2*((2*a+1 : ℕ):ℝ)*Real.log q+((2*d+1 : ℕ):ℝ)*Real.log b := by
      simp only [t,gain,mul_one]
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_pow,Real.log_pow]
      ring
    rw [e,hlogb]
    push_cast
    have h1 : (2*(a : ℝ)+1) ≤ 3*a := by linarith only [ha']
    have h2 : (2*(d : ℝ)+1) ≤ 3*d := by linarith only [hd']
    have h3 : 2*(2*(a : ℝ)+1)*Real.log q ≥ -(6*a*(28/c)) := by
      have hpos : 0 ≤ 28/c := by positivity
      nlinarith only [hlogq,h1,ha',hpos,mul_le_mul_of_nonneg_right h1 hpos]
    have h4' : (2*(d : ℝ)+1)*Real.log c ≤ 3*d*Real.log c :=
      mul_le_mul_of_nonneg_right h2 hlogc.le
    have h5 : 6*(a : ℝ)*(28/c) = (a : ℝ)*(336/c)/2 := by ring
    linarith only [h3,h4',h5,hga,hgd]
  have hgQ : 2048*c ≤ gain t*Q := by
    have h1 : Real.log (2048*c) ≤ Real.log (gain t*Q) := by
      rw [Real.log_mul hgainpos.ne' hQpos.ne',Real.log_exp]
      linarith only [hloggain]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hab : above (pair4 q b) (16/Q) l (fun j => if j=(0 : Fin 4) then D/2 else 0) := by
    have hz (j : Fin 4) : 0 ≤ (fun j : Fin 4 => if j=(0 : Fin 4) then D/2 else 0) j := by
      dsimp only; split <;> positivity
    refine above_mono _ ?_ _ _ (nest_above hC 0 t hnod hch _ hz)
    simp only [ite_true]
    rw [div_le_iff₀ hQpos]
    have e : gain t*(D/2)*Q = gain t*Q*g^2/128 := by dsimp only [D]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hgQ hg2.le
    rw [mul_assoc,hcg] at this
    linarith only [this]
  have hs : 0 < s := by dsimp only [s]; positivity
  have hMr : (1000:ℝ) ≤ M := by linarith only [hM,hc]
  have hMg : 10 ≤ (M : ℝ)*g^2 := by
    have := mul_le_mul_of_nonneg_right hM hg2.le
    rw [mul_assoc,hcg] at this
    linarith only [this]
  have hM4 : 4 ≤ M := by exact_mod_cast (by linarith only [hMr] : (4:ℝ) ≤ M)
  have hT₀ : 1 ≤ T₀ := by dsimp only [T₀]; nlinarith only [ha',hd',sq_nonneg (a : ℝ)]
  have hU : 1024 ≤ U := by
    dsimp only [U]; nlinarith only [hMr,hT₀]
  have hUpos : 0 < U := by linarith only [hU]
  have hlogU : Real.log U ≤ U := (Real.log_le_sub_one_of_pos hUpos).trans (by linarith only)
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg (by linarith only [hU])
  have hUT : 1+11*(M : ℝ)*Real.log U*(1+3*(l.length : ℝ)) ≤ U^11 := by
    have h1 : 1+3*(l.length : ℝ) ≤ 3*T₀ := by dsimp only [T₀]; linarith only [hlen4]
    have h2 : 11*(M : ℝ)*Real.log U*(1+3*(l.length : ℝ)) ≤ 11*(M : ℝ)*U*(3*T₀) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hlogU (by positivity)) h1
        (by positivity) (by positivity)
    have h3 : 11*(M : ℝ)*U*(3*T₀) = 33*U*U/1024 := by dsimp only [U]; ring
    have h5 : U^2 ≤ U^11 := pow_le_pow_right₀ (by linarith only [hU]) (by norm_num)
    nlinarith only [h2,h3,h5,hU]
  have hexpΛ : Real.exp Λ = 1/(2*(p.n : ℝ)*p.ε) := by
    rw [hΛ,Real.exp_log]
    have : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
    positivity
  have hnp : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hw : (p.n : ℝ)*p.ε = 1/(2*Real.exp Λ) := by
    rw [hexpΛ]; field_simp
  have hQ12 : Q^12 = Real.exp (Λ/2) := by
    dsimp only [Q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hacc : (p.n : ℝ)*p.ε*Q^12 < 1 := by
    rw [hw,hQ12,div_mul_eq_mul_div,one_mul,div_lt_one (by positivity)]
    have : Real.exp (Λ/2) ≤ Real.exp Λ := Real.exp_le_exp.mpr (by linarith only [hΛ0])
    linarith only [this,Real.exp_pos Λ]
  have hUpow : U^(25*M) ≤ Real.exp (Λ/2) := by
    have e : U^(25*M) = Real.exp (((25*M : ℕ) : ℝ)*Real.log U) := by
      rw [Real.exp_nat_mul,Real.exp_log hUpos]
    rw [e]
    apply Real.exp_le_exp.mpr
    push_cast
    exact hUM
  have hacc2 : (p.n : ℝ)*p.ε*(U^(25*M)*Q) < 1 := by
    rw [hw,div_mul_eq_mul_div,one_mul,div_lt_one (by positivity)]
    have h1 : U^(25*M)*Q ≤ Real.exp (Λ/2)*Real.exp (Λ/24) :=
      mul_le_mul_of_nonneg_right hUpow hQpos.le
    rw [← Real.exp_add] at h1
    have h2 : Real.exp (Λ/2+Λ/24) ≤ Real.exp Λ := Real.exp_le_exp.mpr (by linarith only [hΛ0])
    linarith only [h1,h2,Real.exp_pos Λ]
  have hQ1 : 1 ≤ Q := by linarith only [hQc,hc]
  have hfitA (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 13*g^2) :
      g^2+4*(g^2+x)^2/(s-4*g^2)+g^2 ≤ 1 := by
    have e : s-4*g^2 = 8*g^2 := by dsimp only [s]; ring
    rw [e]
    have h1 : 4*(g^2+x)^2/(8*g^2) ≤ 98*g^2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hx0,hx,hg2]
    linarith only [h1,hg100]
  have hsN : s/(N : ℝ) ≤ s := div_le_self hs.le hN'
  have hsDN : (s+2*D)/(N : ℝ) ≤ s+2*D := div_le_self (by positivity) hN'
  obtain ⟨I,hI⟩ := SeparableLogisticRingBudget.combined_list (N := N) hn (by norm_num) hN1
    (0 : Fin 4) l hC hab hg hs (by ring) (by rw [h4]; dsimp only [s]; linarith only [hg2])
    (by
      rw [h4]
      have h1 := hfitA ((s+2*D)/(N : ℝ)) (by positivity)
        (hsDN.trans (by dsimp only [s,D]; linarith only [hg2]))
      have h2 : 16*D^2/s ≤ g^2 := by
        rw [div_le_iff₀ hs]; dsimp only [D,s]; nlinarith only [hg2,hg100]
      linarith only [h1,h2])
    (by
      rw [h4]
      have h1 := hfitA (s/(N : ℝ)) (by positivity) (hsN.trans (by dsimp only [s]; linarith only [hg2]))
      linarith only [h1,hg2])
    (by dsimp only [D]; linarith only [hg2]) (by dsimp only [D,s]; linarith only [hg2])
    (by dsimp only [D]; linarith only [hg100]) hDpos M hM4
    (by nlinarith only [hMg,hN',hg2])
    (by dsimp only [s]; linarith only [hMg])
    (by rw [h4]; nlinarith only [hMg,hN',mul_le_mul_of_nonneg_left hN' (by linarith only [hN'] : (0:ℝ) ≤ N)])
    (by
      have h1 : 1/Q^2 ≤ g^2/2048 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := mul_le_mul_of_nonneg_right hQc hg2.le
        rw [mul_assoc,hcg] at this
        nlinarith only [this,hQ1,hg2]
      dsimp only [D]
      nlinarith only [h1,hN',hg2])
    hγ hR hε h0 (by linarith only [hQc,hc]) (by rw [h4]; linarith only [hQc,hc])
    (by
      have := mul_le_mul_of_nonneg_right hQc hg2.le
      rw [mul_assoc,hcg] at this
      change 4 ≤ g^2*Q
      linarith only [this])
    (by
      have := mul_le_mul_of_nonneg_right hQc hg2.le
      rw [mul_assoc,hcg] at this
      dsimp only [D]
      linarith only [this])
    (by linarith only [hlen4,hT]) hU hUT hacc hacc2 B hB
  exact ⟨I,fun j hj => hI j (hj.trans hsize)⟩

noncomputable def pairedCount (p : Params) : ℕ :=
  let c := (p.R/p.γ)^2
  let Λ := Real.log (1/(2*(p.n : ℝ)*p.ε))
  let E := Λ/24-Real.log (2048*c)
  let M := ⌈10*c⌉₊
  let a := ⌊c*E/336⌋₊
  let d := ⌊E/(6*Real.log c)⌋₊
  if 5 ≤ (p.n : ℕ) ∧ 100 ≤ c ∧ 50*(M : ℝ)*Real.log (1024*M*(4*(a : ℝ)^2*d+1)) ≤ Λ then a^2*d
  else 0

lemma paired_at {p : Params} (P : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (η : ℝ) (hη : 0 < η) (t : ℕ) (ht : t ≤ pairedCount p) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hzero (h : t=0) : ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) :=
    ⟨P,by simpa only [h,Function.iterate_zero_apply,loss_zero] using he⟩
  by_cases ht0 : t=0
  · exact hzero ht0
  obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P hγ
  let g := p.γ/p.R
  let c := (p.R/p.γ)^2
  let Λ := Real.log (1/(2*(p.n : ℝ)*p.ε))
  let E := Λ/24-Real.log (2048*c)
  let M := ⌈10*c⌉₊
  let a := ⌊c*E/336⌋₊
  let d := ⌊E/(6*Real.log c)⌋₊
  change t ≤ if 5 ≤ (p.n : ℕ) ∧ 100 ≤ c ∧
    50*(M : ℝ)*Real.log (1024*M*(4*(a : ℝ)^2*d+1)) ≤ Λ then a^2*d else 0 at ht
  split at ht
  next hh =>
    obtain ⟨hn5,hc,hcond⟩ := hh
    have hg : 0 < g := by dsimp only [g]; positivity
    have hcg : c*g^2 = 1 := by dsimp only [c,g]; field_simp
    have hc0 : 0 < c := by linarith only [hc]
    have ha : 0 < a := by
      by_contra! h
      have : a=0 := by omega
      rw [this] at ht; simp at ht; omega
    have hd : 0 < d := by
      by_contra! h
      have : d=0 := by omega
      rw [this] at ht; simp at ht; omega
    have hlogc : 0 < Real.log c := Real.log_pos (by linarith only [hc])
    have ha1 : (a : ℝ) ≤ c*E/336 :=
      Nat.floor_le (le_trans zero_le_one (Nat.floor_pos.mp ha))
    have hd1 : (d : ℝ) ≤ E/(6*Real.log c) :=
      Nat.floor_le (le_trans zero_le_one (Nat.floor_pos.mp hd))
    have hM : 10*c ≤ M := Nat.le_ceil _
    have hMr : (1000:ℝ) ≤ M := by linarith only [hM,hc]
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hT0 : (1:ℝ) ≤ 4*(a : ℝ)^2*d+1 := by nlinarith only [ha',hd',sq_nonneg (a : ℝ)]
    have hX : 4*(a : ℝ)^2*d+4 ≤ 1024*M*(4*(a : ℝ)^2*d+1) := by nlinarith only [hMr,hT0]
    have hXpos : 0 < 1024*(M : ℝ)*(4*(a : ℝ)^2*d+1) := by positivity
    have hlogX : 0 ≤ Real.log (1024*M*(4*(a : ℝ)^2*d+1)) :=
      Real.log_nonneg (by nlinarith only [hMr,hT0])
    have hML : (M : ℝ)*Real.log (1024*M*(4*(a : ℝ)^2*d+1)) ≤ Λ/50 := by linarith only [hcond]
    have hlogle : Real.log (1024*M*(4*(a : ℝ)^2*d+1)) ≤ Λ/24 := by
      nlinarith only [hML,hlogX,hMr]
    have hT : 4*(a : ℝ)^2*d+4 ≤ Real.exp (Λ/24) := by
      apply hX.trans
      rw [← Real.exp_log hXpos]
      exact Real.exp_le_exp.mpr hlogle
    obtain ⟨N,hN⟩ : ∃ N, 4+N = (p.n : ℕ) := ⟨(p.n : ℕ)-4,by omega⟩
    let B := η*p.R^2/(p.n : ℝ)
    have hnp : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
    have hBp : 0 < B := by dsimp only [B]; positivity
    have hη' : B*(p.n : ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    obtain ⟨I,hI⟩ := paired (N := N) hN (by omega) hg hcg hc
      (by dsimp only [g]; field_simp) hR hε he (Λ := Λ) rfl a d M ha hd
      (by
        have : (a : ℝ)*(336/c) ≤ c*E/336*(336/c) :=
          mul_le_mul_of_nonneg_right ha1 (by positivity)
        have e : c*E/336*(336/c) = E := by field_simp
        exact this.trans_eq e)
      (by
        have : (d : ℝ)*(6*Real.log c) ≤ E/(6*Real.log c)*(6*Real.log c) :=
          mul_le_mul_of_nonneg_right hd1 (by positivity)
        have e : E/(6*Real.log c)*(6*Real.log c) = E := by field_simp
        exact this.trans_eq e)
      hM (by linarith only [hML]) hT B hBp
    exact ⟨I,by simpa only [hη'] using hI t ht⟩
  next _ => exact hzero (by omega)

end LongTails.Proofs.SeparableLogisticPairedRing

import LongTails.Proofs.SeparableLogisticRingBudget
import LongTails.Proofs.SeparableLogisticPairedPath

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticRingFiring
open LongTails.Proofs.SeparableLogisticRingPath (above above_mono)
open LongTails.Proofs.SeparableLogisticPairedPath
open LongTails.Proofs.SeparableLogisticSchedule (length_repeats)

namespace LongTails.Proofs.SeparableLogisticPairedRing

def partner (r : ℕ) (j : Fin r) : ℕ := if (j : ℕ)%2=0 then j+1 else j-1

def pairG {r : ℕ} (q b : ℝ) (j i : Fin r) : ℝ :=
  if i=j then 1 else if (i : ℕ)=partner r j then -q else -b

lemma pairG_coupled {P' : ℕ} {q b : ℝ} (hb : 0 ≤ b) (hbq : b ≤ q) (hq : q ≤ 1)
    (hσ : q+2*(P' : ℝ)*b ≤ 1) :
    Coupled (pairG (r := 2*P'+2) q b) b (q+2*(P' : ℝ)*b) where
  diag := fun i => by simp [pairG]
  symm := fun i j => by
    have h : ((j : ℕ) = partner _ i) ↔ ((i : ℕ) = partner _ j) := by
      unfold partner; split_ifs <;> omega
    unfold pairG
    simp only [h, eq_comm (a := j) (b := i)]
  low := fun i j h => by
    unfold pairG
    rw [ite_eq_right h]
    split_ifs <;> linarith
  bound := fun i j => by
    unfold pairG
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  sum := fun j => by
    have hp : partner (2*P'+2) j < 2*P'+2 := by
      have := j.isLt
      unfold partner; split_ifs <;> omega
    let p : Fin (2*P'+2) := ⟨partner _ j, hp⟩
    have hpj : p ≠ j := by
      intro h
      have h' : partner _ j = (j : ℕ) := congrArg Fin.val h
      unfold partner at h'
      split_ifs at h' <;> omega
    have e : ∀ i, pairG q b j i = -b+(if i=j then 1+b else 0)+(if i=p then b-q else 0) := by
      intro i
      unfold pairG
      by_cases h1 : i=j
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (fun h => hpj (h.symm.trans h1))]; ring
      · by_cases h2 : i=p
        · have h3 : (i : ℕ)=partner _ j := congrArg Fin.val h2
          rw [ite_eq_right h1, ite_eq_left h3, ite_eq_right h1, ite_eq_left h2]; ring
        · have h3 : ¬ (i : ℕ)=partner _ j := fun h => h2 (Fin.ext h)
          rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  pos := hb
  cap := hσ

section Levels

variable {r : ℕ} (hr : 0 < r) (q b : ℝ) (a d : ℕ)

def tl : ℕ → ℕ → List (ℝ × ℕ × Fin r)
  | _, 0 => []
  | k, n+1 => (if k%2=1 then q else b, if k%2=1 then a else d, ⟨k%r, Nat.mod_lt _ hr⟩) ::
      tl (k+1) n

lemma tl_length : ∀ n k, (tl hr q b a d k n).length = n
  | 0, _ => rfl
  | n+1, k => by simp [tl, tl_length n (k+1)]

lemma gain_tl : ∀ j k, gain (tl hr q b a d k (2*j)) = (q^(2*a+1)*b^(2*d+1))^j
  | 0, _ => by simp [tl, gain]
  | j+1, k => by
    have ih := gain_tl j (k+1+1)
    rw [show 2*(j+1) = 2*j+1+1 by ring]
    simp only [tl, gain, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k+1)%2 = 1 := by omega
      have h0 : ¬ k%2 = 1 := by omega
      rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h', ite_eq_left h']; ring
    · have h' : ¬ (k+1)%2 = 1 := by omega
      rw [ite_eq_left h, ite_eq_left h, ite_eq_right h', ite_eq_right h']; ring

lemma size_tl : ∀ j k, size (tl hr q b a d k (2*j)) = (a*d)^j
  | 0, _ => by simp [tl, size]
  | j+1, k => by
    have ih := size_tl j (k+1+1)
    rw [show 2*(j+1) = 2*j+1+1 by ring]
    simp only [tl, size, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k+1)%2 = 1 := by omega
      have h0 : ¬ k%2 = 1 := by omega
      rw [ite_eq_right h0, ite_eq_left h']; ring
    · have h' : ¬ (k+1)%2 = 1 := by omega
      rw [ite_eq_left h, ite_eq_right h']; ring

lemma rows_tl_ge : ∀ n k (j : Fin r), k+n ≤ r → j ∈ rows (tl hr q b a d k n) → k ≤ (j : ℕ)
  | 0, _, _, _, h => by simp [tl, rows] at h
  | n+1, k, j, hk, h => by
    simp only [tl, rows, List.mem_cons] at h
    rcases h with h | h
    · rw [h]; simp [Nat.mod_eq_of_lt (by omega : k < r)]
    · have := rows_tl_ge n (k+1) j (by omega) h
      omega

lemma rows_tl_lt : ∀ n k (j : Fin r), k+n ≤ r → j ∈ rows (tl hr q b a d k n) → (j : ℕ) < k+n
  | 0, _, _, _, h => by simp [tl, rows] at h
  | n+1, k, j, hk, h => by
    simp only [tl, rows, List.mem_cons] at h
    rcases h with h | h
    · rw [h]; simp [Nat.mod_eq_of_lt (by omega : k < r)]
    · have := rows_tl_lt n (k+1) j (by omega) h
      omega

lemma rows_tl_nodup : ∀ n k, k+n ≤ r → (rows (tl hr q b a d k n)).Nodup
  | 0, _, _ => by simp [tl, rows]
  | n+1, k, hk => by
    simp only [tl, rows, List.nodup_cons]
    refine ⟨fun h => ?_, rows_tl_nodup n (k+1) (by omega)⟩
    have := rows_tl_ge hr q b a d n (k+1) _ (by omega) h
    simp [Nat.mod_eq_of_lt (by omega : k < r)] at this

lemma chained_tl {q b : ℝ} {a d : ℕ} (hb0 : 0 ≤ b) (hbq : b ≤ q) (hq1 : q ≤ 1) (ha : 0 < a)
    (hd : 0 < d) : ∀ n k (i : Fin r), (i : ℕ)+1 = k → k+n ≤ r →
    chained (pairG q b) i (tl hr q b a d k n)
  | 0, _, _, _, _ => trivial
  | n+1, k, i, hi, hk => by
    have hkr : k%r = k := Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, ?_, ?_, ?_, chained_tl hb0 hbq hq1 ha hd n (k+1) ⟨k%r, Nat.mod_lt _ hr⟩
      (by simp [hkr]) (by omega)⟩
    · have hne : i ≠ ⟨k%r, Nat.mod_lt _ hr⟩ := by
        intro h
        have := congrArg Fin.val h
        simp only [hkr] at this
        omega
      unfold pairG partner
      rw [ite_eq_right hne]
      simp only [hkr]
      split_ifs <;> first | linarith | omega
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · split_ifs <;> assumption

end Levels

set_option maxHeartbeats 1600000 in
lemma core {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hN1 : 1 ≤ N)
    {g c Λ : ℝ} (hg : 0 < g) (hcg : c*g^2 = 1) (hc : 9*(r : ℝ)^2 ≤ c)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hΛ : Λ = Real.log (1/(2*(p.n : ℝ)*p.ε)))
    {G : Fin r → Fin r → ℝ} (hC : Coupled G (g^2) (1-3*(r : ℝ)*g^2))
    (i0 : Fin r) (t : List (ℝ × ℕ × Fin r)) (hch : chained G i0 t) (hnod : (i0 :: rows t).Nodup)
    (hgainpos : 0 < gain t) (hloggain : -(Λ/24-Real.log (2048*c)) ≤ Real.log (gain t))
    (hE : 0 < Λ/24-Real.log (2048*c))
    (M : ℕ) (hM : (2*(r : ℝ)+2)*c ≤ M) (T : ℝ) (hlen : ((2^t.length*size t : ℕ) : ℝ) ≤ T)
    (hUM : 25*(M : ℝ)*Real.log (1024*M*(T+1)) ≤ Λ/2)
    (hT : T+4 ≤ Real.exp (Λ/24)) (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ j ≤ size t,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let rr : ℝ := (r : ℝ)
  have hrr2 : 2 ≤ rr := by dsimp only [rr]; exact_mod_cast hr
  have hrr0 : 0 < rr := by linarith only [hrr2]
  change 9*rr^2 ≤ c at hc
  change (2*rr+2)*c ≤ M at hM
  have hc36 : 36 ≤ c := by nlinarith only [hc,hrr2]
  have hc0 : 0 < c := by linarith only [hc36]
  have hg2 : 0 < g^2 := by positivity
  have hrg : 9*(rr^2*g^2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hc hg2.le
    rw [hcg] at this
    linarith only [this]
  have hA : 2*(rr*g^2) ≤ rr^2*g^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hrr2 (mul_nonneg hrr0.le hg2.le)]
  have hB4 : 4*g^2 ≤ rr^2*g^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hrr2 hg2.le,hA]
  have hC2 : 2*g^2 ≤ rr*g^2 := mul_le_mul_of_nonneg_right hrr2 hg2.le
  let s := 3*rr*g^2
  let D := g^2/64
  let Q := Real.exp (Λ/24)
  let T₀ := T+1
  let U := 1024*(M : ℝ)*T₀
  change 25*(M : ℝ)*Real.log U ≤ Λ/2 at hUM
  change T+4 ≤ Q at hT
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hT0 : 0 ≤ T := le_trans (Nat.cast_nonneg _) hlen
  let l := nest i0 t
  have hlen4 : (l.length : ℝ) ≤ T :=
    le_trans (Nat.cast_le.mpr (nest_length_le i0 t hch)) hlen
  have hsize : size t ≤ l.length := size_le i0 t
  have hQpos : 0 < Q := Real.exp_pos _
  have hQc : 2048*c ≤ Q := by
    have h1 : Real.exp (Real.log (2048*c)) ≤ Real.exp (Λ/24) :=
      Real.exp_le_exp.mpr (by linarith only [hE])
    rwa [Real.exp_log (by positivity)] at h1
  have hΛ0 : 0 < Λ := by
    have : 0 ≤ Real.log (2048*c) := Real.log_nonneg (by linarith only [hc36])
    linarith only [hE,this]
  have hgQ : 2048*c ≤ gain t*Q := by
    have h1 : Real.log (2048*c) ≤ Real.log (gain t*Q) := by
      rw [Real.log_mul hgainpos.ne' hQpos.ne',Real.log_exp]
      linarith only [hloggain]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hab : above G (16/Q) l (fun j => if j=i0 then D/2 else 0) := by
    have hz (j : Fin r) : 0 ≤ (fun j : Fin r => if j=i0 then D/2 else 0) j := by
      dsimp only; split <;> positivity
    refine above_mono _ ?_ _ _ (nest_above hC.linked i0 t hnod hch _ hz)
    simp only [ite_true]
    rw [div_le_iff₀ hQpos]
    have e : gain t*(D/2)*Q = gain t*Q*g^2/128 := by dsimp only [D]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hgQ hg2.le
    rw [mul_assoc,hcg] at this
    linarith only [this]
  have hs : 0 < s := by dsimp only [s]; positivity
  have hMg : 2*rr+2 ≤ (M : ℝ)*g^2 := by
    have := mul_le_mul_of_nonneg_right hM hg2.le
    rw [mul_assoc,hcg] at this
    linarith only [this]
  have hMr : (216:ℝ) ≤ M := by nlinarith only [hM,hc36,hrr2]
  have hM4 : 4 ≤ M := by exact_mod_cast (by linarith only [hMr] : (4:ℝ) ≤ M)
  have hT₀ : 1 ≤ T₀ := by dsimp only [T₀]; linarith only [hT0]
  have hU : 1024 ≤ U := by
    dsimp only [U]; nlinarith only [hMr,hT₀]
  have hUpos : 0 < U := by linarith only [hU]
  have hlogU : Real.log U ≤ U := (Real.log_le_sub_one_of_pos hUpos).trans (by linarith only)
  have hUT : 1+11*(M : ℝ)*Real.log U*(1+3*(l.length : ℝ)) ≤ U^11 := by
    have h1 : 1+3*(l.length : ℝ) ≤ 3*T₀ := by dsimp only [T₀]; linarith only [hlen4]
    have h2 : 11*(M : ℝ)*Real.log U*(1+3*(l.length : ℝ)) ≤ 11*(M : ℝ)*U*(3*T₀) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hlogU (by positivity)) h1
        (by positivity) (by positivity)
    have h3 : 11*(M : ℝ)*U*(3*T₀) = 33*U*U/1024 := by dsimp only [U]; ring
    have h5 : U^2 ≤ U^11 := pow_le_pow_right₀ (by linarith only [hU]) (by norm_num)
    nlinarith only [h2,h3,h5,hU]
  have hnp : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hexpΛ : Real.exp Λ = 1/(2*(p.n : ℝ)*p.ε) := by
    rw [hΛ,Real.exp_log]
    positivity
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
  have hQ1 : 1 ≤ Q := by linarith only [hQc,hc36]
  have hQg : 2048 ≤ Q*g^2 := by
    have := mul_le_mul_of_nonneg_right hQc hg2.le
    rw [mul_assoc,hcg] at this
    linarith only [this]
  have hfitA (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ (3*rr+1)*g^2) :
      g^2+rr*(g^2+x)^2/(s-rr*g^2)+g^2 ≤ 1 := by
    have e : s-rr*g^2 = 2*rr*g^2 := by dsimp only [s]; ring
    rw [e]
    have hx' : g^2+x ≤ (3*rr+2)*g^2 := by linarith only [hx]
    have hsq : (g^2+x)^2 ≤ ((3*rr+2)*g^2)^2 := pow_le_pow_left₀ (by positivity) hx' 2
    have h1 : rr*(g^2+x)^2/(2*rr*g^2) ≤ (3*rr+2)^2*g^2/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hsq hrr0.le]
    have h2 : (3*rr+2)^2*g^2/2 = 9/2*(rr^2*g^2)+6*(rr*g^2)+2*g^2 := by ring
    linarith only [h1,h2,hrg,hA,hB4]
  have hsN : s/(N : ℝ) ≤ s := div_le_self hs.le hN'
  have hsDN : (s+2*D)/(N : ℝ) ≤ s+2*D := div_le_self (by positivity) hN'
  obtain ⟨I,hI⟩ := SeparableLogisticRingBudget.combined_list (N := N) hn hr hN1
    i0 l hC hab hg hs (by dsimp only [s,rr]; ring) (by dsimp only [s]; nlinarith only [hrr0,hg2])
    (by
      have h1 := hfitA ((s+2*D)/(N : ℝ)) (by positivity)
        (hsDN.trans (by dsimp only [s,D]; linarith only [hg2]))
      have h2 : 16*D^2/s ≤ g^2 := by
        rw [div_le_iff₀ hs]; dsimp only [D,s]
        nlinarith only [mul_nonneg (mul_nonneg hg2.le hg2.le) (by linarith only [hrr2] : 0 ≤ rr-2),
          mul_pos hg2 hg2]
      linarith only [h1,h2])
    (by
      have h1 := hfitA (s/(N : ℝ)) (by positivity) (hsN.trans (by dsimp only [s]; linarith only [hg2]))
      linarith only [h1,hg2])
    (by dsimp only [D]; linarith only [hg2]) (by dsimp only [D,s]; linarith only [hg2,hC2])
    (by dsimp only [D]; linarith only [hrg,hB4,hg2]) hDpos M hM4
    (by nlinarith only [hMg,hN',hg2,hrr2])
    (by dsimp only [s]; nlinarith only [hMg,hrr2,hg2])
    (by
      have h1 : (2*rr+2)*((N : ℝ)*N) ≤ (M : ℝ)*g^2*((N : ℝ)*N) :=
        mul_le_mul_of_nonneg_right hMg (by positivity)
      nlinarith only [h1,hN',hrr2,mul_le_mul_of_nonneg_left hN' (by linarith only [hN'] : (0:ℝ) ≤ N)])
    (by
      have h1 : 1/Q^2 ≤ g^2/2048 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hQg,hQ1,hg2]
      dsimp only [D]
      nlinarith only [h1,hN',hg2])
    hγ hR hε h0 (by linarith only [hQc,hc36]) (by nlinarith only [hQc,hc,hrr2])
    (by linarith only [hQg])
    (by dsimp only [D]; linarith only [hQg])
    (by linarith only [hlen4,hT]) hU hUT hacc hacc2 B hB
  exact ⟨I,fun j hj => hI j (hj.trans hsize)⟩

set_option maxHeartbeats 1600000 in
lemma core_mod {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hN1 : 1 ≤ N)
    {g c Λ : ℝ} (hg : 0 < g) (hcg : c*g^2 = 1) (hc : 9*(r : ℝ)^2 ≤ c)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hΛ : Λ = Real.log (1/(2*(p.n : ℝ)*p.ε)))
    {G : Fin r → Fin r → ℝ} (hC : Coupled G (g^2) (1-3*(r : ℝ)*g^2)) (Tn : ℕ)
    (hE : 0 < Λ/24-Real.log (2048*c))
    (M : ℕ) (hM : (2*(r : ℝ)+2)*c ≤ M) (T : ℝ) (hlen : (Tn : ℝ) ≤ T)
    (hUM : 25*(M : ℝ)*Real.log (1024*M*(T+1)) ≤ Λ/2)
    (hT : T+4 ≤ Real.exp (Λ/24)) (B : ℝ) (hB : 0 < B)
    (hhot : Real.exp (Λ/24)^8 ≤ B → ∃ I : Instance p, ∀ j ≤ Tn,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0)) :
    ∃ I : Instance p, ∀ j ≤ Tn,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let rr : ℝ := (r : ℝ)
  have hrr2 : 2 ≤ rr := by dsimp only [rr]; exact_mod_cast hr
  have hrr0 : 0 < rr := by linarith only [hrr2]
  change 9*rr^2 ≤ c at hc
  change (2*rr+2)*c ≤ M at hM
  have hc36 : 36 ≤ c := by nlinarith only [hc,hrr2]
  have hc0 : 0 < c := by linarith only [hc36]
  have hg2 : 0 < g^2 := by positivity
  have hrg : 9*(rr^2*g^2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hc hg2.le
    rw [hcg] at this
    linarith only [this]
  have hA : 2*(rr*g^2) ≤ rr^2*g^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hrr2 (mul_nonneg hrr0.le hg2.le)]
  have hB4 : 4*g^2 ≤ rr^2*g^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hrr2 hg2.le,hA]
  let s := 3*rr*g^2
  let Q := Real.exp (Λ/24)
  let T₀ := T+1
  let U := 1024*(M : ℝ)*T₀
  change 25*(M : ℝ)*Real.log U ≤ Λ/2 at hUM
  change T+4 ≤ Q at hT
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hT0 : 0 ≤ T := le_trans (Nat.cast_nonneg _) hlen
  have hlen4 : (Tn : ℝ) ≤ T := hlen
  have hQpos : 0 < Q := Real.exp_pos _
  have hQc : 2048*c ≤ Q := by
    have h1 : Real.exp (Real.log (2048*c)) ≤ Real.exp (Λ/24) :=
      Real.exp_le_exp.mpr (by linarith only [hE])
    rwa [Real.exp_log (by positivity)] at h1
  have hΛ0 : 0 < Λ := by
    have : 0 ≤ Real.log (2048*c) := Real.log_nonneg (by linarith only [hc36])
    linarith only [hE,this]
  have hs : 0 < s := by dsimp only [s]; positivity
  have hMg : 2*rr+2 ≤ (M : ℝ)*g^2 := by
    have := mul_le_mul_of_nonneg_right hM hg2.le
    rw [mul_assoc,hcg] at this
    linarith only [this]
  have hMr : (216:ℝ) ≤ M := by nlinarith only [hM,hc36,hrr2]
  have hM4 : 4 ≤ M := by exact_mod_cast (by linarith only [hMr] : (4:ℝ) ≤ M)
  have hT₀ : 1 ≤ T₀ := by dsimp only [T₀]; linarith only [hT0]
  have hU : 1024 ≤ U := by
    dsimp only [U]; nlinarith only [hMr,hT₀]
  have hUpos : 0 < U := by linarith only [hU]
  have hlogU : Real.log U ≤ U := (Real.log_le_sub_one_of_pos hUpos).trans (by linarith only)
  have hUT : 1+11*(M : ℝ)*Real.log U*(1+3*(Tn : ℝ)) ≤ U^11 := by
    have h1 : 1+3*(Tn : ℝ) ≤ 3*T₀ := by dsimp only [T₀]; linarith only [hlen4]
    have h2 : 11*(M : ℝ)*Real.log U*(1+3*(Tn : ℝ)) ≤ 11*(M : ℝ)*U*(3*T₀) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hlogU (by positivity)) h1
        (by positivity) (by positivity)
    have h3 : 11*(M : ℝ)*U*(3*T₀) = 33*U*U/1024 := by dsimp only [U]; ring
    have h5 : U^2 ≤ U^11 := pow_le_pow_right₀ (by linarith only [hU]) (by norm_num)
    nlinarith only [h2,h3,h5,hU]
  have hnp : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hexpΛ : Real.exp Λ = 1/(2*(p.n : ℝ)*p.ε) := by
    rw [hΛ,Real.exp_log]
    positivity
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
  have hfitA (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ (3*rr+1)*g^2) :
      g^2+rr*(g^2+x)^2/(s-rr*g^2)+g^2 ≤ 1 := by
    have e : s-rr*g^2 = 2*rr*g^2 := by dsimp only [s]; ring
    rw [e]
    have hx' : g^2+x ≤ (3*rr+2)*g^2 := by linarith only [hx]
    have hsq : (g^2+x)^2 ≤ ((3*rr+2)*g^2)^2 := pow_le_pow_left₀ (by positivity) hx' 2
    have h1 : rr*(g^2+x)^2/(2*rr*g^2) ≤ (3*rr+2)^2*g^2/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hsq hrr0.le]
    have h2 : (3*rr+2)^2*g^2/2 = 9/2*(rr^2*g^2)+6*(rr*g^2)+2*g^2 := by ring
    linarith only [h1,h2,hrg,hA,hB4]
  have hsN : s/(N : ℝ) ≤ s := div_le_self hs.le hN'
  exact SeparableLogisticRingBudget.combined_mod (N := N) hn hr hN1 Tn hC hg hs
    (by dsimp only [s,rr]; ring) (by dsimp only [s]; nlinarith only [hrr0,hg2])
    (by
      have h1 := hfitA (s/(N : ℝ)) (by positivity) (hsN.trans (by dsimp only [s]; linarith only [hg2]))
      linarith only [h1,hg2])
    M hM4
    (by nlinarith only [hMg,hN',hg2,hrr2])
    (by dsimp only [s]; nlinarith only [hMg,hrr2,hg2])
    (by
      have h1 : (2*rr+2)*((N : ℝ)*N) ≤ (M : ℝ)*g^2*((N : ℝ)*N) :=
        mul_le_mul_of_nonneg_right hMg (by positivity)
      nlinarith only [h1,hN',hrr2,mul_le_mul_of_nonneg_left hN' (by linarith only [hN'] : (0:ℝ) ≤ N)])
    hγ hR hε h0 (by linarith only [hQc,hc36]) (by linarith only [hlen4,hT]) hU hUT hacc hacc2 B hB
    hhot

lemma pairs {p : Params} {P' N : ℕ} (hn : 2*P'+2+N=(p.n : ℕ)) (hN1 : 1 ≤ N)
    {g c Λ : ℝ} (hg : 0 < g) (hcg : c*g^2 = 1) (hc : 9*(2*(P' : ℝ)+2)^2 ≤ c)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hΛ : Λ = Real.log (1/(2*(p.n : ℝ)*p.ε)))
    (a d M : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hga : (a : ℝ)*(24*(2*(P' : ℝ)+2)^2/c) ≤ Λ/24-Real.log (2048*c))
    (hgd : 2*(P' : ℝ)*((2*(d : ℝ)+1)*Real.log c) ≤ Λ/24-Real.log (2048*c))
    (hM : (2*(2*(P' : ℝ)+2)+2)*c ≤ M)
    (hUM : 25*(M : ℝ)*Real.log (1024*M*(2^(2*P'+1)*(a : ℝ)^(P'+1)*(d : ℝ)^P'+1)) ≤ Λ/2)
    (hT : 2^(2*P'+1)*(a : ℝ)^(P'+1)*(d : ℝ)^P'+4 ≤ Real.exp (Λ/24)) (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ j ≤ a^(P'+1)*d^P',
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let rr : ℝ := 2*(P' : ℝ)+2
  have hrc : ((2*P'+2 : ℕ) : ℝ) = rr := by push_cast; rfl
  have hrr2 : 2 ≤ rr := by
    have : (0:ℝ) ≤ P' := Nat.cast_nonneg _
    dsimp only [rr]; linarith only [this]
  have hrr0 : 0 < rr := by linarith only [hrr2]
  change 9*rr^2 ≤ c at hc
  change (a : ℝ)*(24*rr^2/c) ≤ Λ/24-Real.log (2048*c) at hga
  change (2*rr+2)*c ≤ M at hM
  have hc36 : 36 ≤ c := by nlinarith only [hc,hrr2]
  have hc0 : 0 < c := by linarith only [hc36]
  have hG : g^2 = 1/c := by rw [eq_div_iff hc0.ne']; linarith only [hcg]
  have hg2 : 0 < g^2 := by positivity
  have hrg : 9*(rr^2*g^2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hc hg2.le
    rw [hcg] at this
    linarith only [this]
  have hA : 2*(rr*g^2) ≤ rr^2*g^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hrr2 (mul_nonneg hrr0.le hg2.le)]
  have hB4 : 4*g^2 ≤ rr^2*g^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hrr2 hg2.le,hA]
  have hC2 : 2*g^2 ≤ rr*g^2 := mul_le_mul_of_nonneg_right hrr2 hg2.le
  let b := g^2
  let q := 1-(4*rr-2)*g^2
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hq0 : 1/2 ≤ q := by dsimp only [q]; linarith only [hrg,hA,hg2]
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith only [hC2,hg2]
  have hbq : b ≤ q := by dsimp only [b,q]; linarith only [hrg,hA,hB4,hg2]
  have hσ : q+2*(P' : ℝ)*b = 1-3*((2*P'+2 : ℕ) : ℝ)*g^2 := by
    rw [hrc]; dsimp only [q,b,rr]; ring
  have hC := pairG_coupled (P' := P') hg2.le hbq hq1
    (by rw [hσ,hrc]; nlinarith only [hrr0,hg2])
  rw [hσ] at hC
  have hrpos : 0 < 2*P'+2 := by omega
  let i0 : Fin (2*P'+2) := ⟨0, hrpos⟩
  let t := tl hrpos q b a d 1 (2*P'+1)
  have hch : chained (pairG q b) i0 t :=
    chained_tl hrpos hg2.le hbq hq1 ha hd (2*P'+1) 1 i0 rfl (by omega)
  have hnod : (i0 :: rows t).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, rows_tl_nodup hrpos q b a d _ 1 (by omega)⟩
    have := rows_tl_ge hrpos q b a d _ 1 i0 (by omega) h
    simp [i0] at this
  have ht1 : t = (q, a, ⟨1%(2*P'+2), Nat.mod_lt _ hrpos⟩) :: tl hrpos q b a d 2 (2*P') := rfl
  have hsz : size t = a^(P'+1)*d^P' := by
    rw [ht1]; simp only [size]; rw [size_tl]; ring
  have hgain : gain t = q^(2*a+1)*(q^(2*a+1)*b^(2*d+1))^P' := by
    rw [ht1]; simp only [gain]; rw [gain_tl]
  have hE : 0 < Λ/24-Real.log (2048*c) := by
    have : 0 < (a : ℝ)*(24*rr^2/c) := by positivity
    linarith only [this,hga]
  have hlogc : 0 < Real.log c := Real.log_pos (by linarith only [hc36])
  have hq' : 0 < q := by linarith only [hq0]
  have hlogq : -(8*rr/c) ≤ Real.log q := by
    have h1 := Real.one_sub_inv_le_log_of_pos hq'
    have h2 : q⁻¹ ≤ 1+2*((4*rr-2)*g^2) := by
      rw [inv_le_iff_one_le_mul₀ hq']
      have hx0 : 0 ≤ (4*rr-2)*g^2 := by nlinarith only [hrr2,hg2]
      have hx1 : (4*rr-2)*g^2 ≤ 1/2 := by linarith only [hrg,hA,hg2]
      dsimp only [q]; nlinarith only [hx0,hx1]
    have h3 : 8*rr/c = 8*rr*g^2 := by rw [hG]; ring
    linarith only [h1,h2,h3,hg2]
  have hlogb : Real.log b = -Real.log c := by
    dsimp only [b]; rw [hG,one_div,Real.log_inv]
  have hgainpos : 0 < gain t := by rw [hgain]; positivity
  have hloggain : -(Λ/24-Real.log (2048*c)) ≤ Real.log (gain t) := by
    have e : Real.log (gain t) = ((P' : ℝ)+1)*((2*a+1 : ℕ) : ℝ)*Real.log q
        +(P' : ℝ)*(((2*d+1 : ℕ) : ℝ)*Real.log b) := by
      have hb' : 0 < b := hg2
      have e1 : Real.log (q^(2*a+1)) = ((2*a+1 : ℕ) : ℝ)*Real.log q := Real.log_pow _ _
      have e2 : Real.log (b^(2*d+1)) = ((2*d+1 : ℕ) : ℝ)*Real.log b := Real.log_pow _ _
      have e3 : Real.log ((q^(2*a+1)*b^(2*d+1))^P')
          = (P' : ℝ)*Real.log (q^(2*a+1)*b^(2*d+1)) := Real.log_pow _ _
      have e4 : Real.log (q^(2*a+1)*b^(2*d+1)) = Real.log (q^(2*a+1))+Real.log (b^(2*d+1)) :=
        Real.log_mul (by positivity) (by positivity)
      rw [hgain,Real.log_mul (by positivity) (by positivity),e3,e4,e1,e2]
      ring
    rw [e,hlogb]
    push_cast
    have h1 : (2*(a : ℝ)+1) ≤ 3*a := by linarith only [ha']
    have hP : (P' : ℝ)+1 = rr/2 := by dsimp only [rr]; ring
    have hpos : 0 ≤ 8*rr/c := by positivity
    have h3 : ((P' : ℝ)+1)*(2*(a : ℝ)+1)*Real.log q ≥ -(rr/2*(3*a)*(8*rr/c)) := by
      rw [hP]
      have hx : rr/2*(2*(a : ℝ)+1) ≤ rr/2*(3*a) :=
        mul_le_mul_of_nonneg_left h1 (by linarith only [hrr0])
      have hy : 0 ≤ rr/2*(2*(a : ℝ)+1) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right hx hpos,mul_le_mul_of_nonneg_left hlogq hy]
    have h5 : rr/2*(3*(a : ℝ))*(8*rr/c) = (a : ℝ)*(24*rr^2/c)/2 := by ring
    linarith only [h3,h5,hga,hgd]
  obtain ⟨I,hI⟩ := core (N := N) hn (by omega) hN1 hg hcg (by rw [hrc]; exact hc) hγ hR hε h0 hΛ
    hC i0 t hch hnod hgainpos hloggain hE M (by rw [hrc]; exact hM)
    (2^(2*P'+1)*(a : ℝ)^(P'+1)*(d : ℝ)^P')
    (by rw [tl_length,hsz]; push_cast; exact le_of_eq (by ring)) hUM hT B hB
  exact ⟨I,fun j hj => hI j (by rw [hsz]; exact hj)⟩

noncomputable def pairsCount (p : Params) (P' : ℕ) : ℕ :=
  let c := (p.R/p.γ)^2
  let r := 2*(P' : ℝ)+2
  let Λ := Real.log (1/(2*(p.n : ℝ)*p.ε))
  let E := Λ/24-Real.log (2048*c)
  let M := ⌈(2*r+2)*c⌉₊
  let a := ⌊c*E/(24*r^2)⌋₊
  let d := ⌊E/(3*r*Real.log c)⌋₊
  if 2*P'+2 < (p.n : ℕ) ∧ 9*r^2 ≤ c ∧
      50*(M : ℝ)*Real.log (1024*M*(2^(2*P'+1)*(a : ℝ)^(P'+1)*(d : ℝ)^P'+1)) ≤ Λ then
    a^(P'+1)*d^P'
  else 0

lemma pairs_at {p : Params} (P : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (η : ℝ) (hη : 0 < η) (P' t : ℕ) (ht : t ≤ pairsCount p P') :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hzero (h : t=0) : ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) :=
    ⟨P,by simpa only [h,Function.iterate_zero_apply,loss_zero] using he⟩
  by_cases ht0 : t=0
  · exact hzero ht0
  obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P hγ
  let g := p.γ/p.R
  let c := (p.R/p.γ)^2
  let r := 2*(P' : ℝ)+2
  let Λ := Real.log (1/(2*(p.n : ℝ)*p.ε))
  let E := Λ/24-Real.log (2048*c)
  let M := ⌈(2*r+2)*c⌉₊
  let a := ⌊c*E/(24*r^2)⌋₊
  let d := ⌊E/(3*r*Real.log c)⌋₊
  change t ≤ if 2*P'+2 < (p.n : ℕ) ∧ 9*r^2 ≤ c ∧
    50*(M : ℝ)*Real.log (1024*M*(2^(2*P'+1)*(a : ℝ)^(P'+1)*(d : ℝ)^P'+1)) ≤ Λ then
    a^(P'+1)*d^P' else 0 at ht
  split at ht
  next hh =>
    obtain ⟨hn5,hc,hcond⟩ := hh
    have hr2 : 2 ≤ r := by
      have : (0:ℝ) ≤ P' := Nat.cast_nonneg _
      dsimp only [r]; linarith only [this]
    have hg : 0 < g := by dsimp only [g]; positivity
    have hcg : c*g^2 = 1 := by dsimp only [c,g]; field_simp
    have hc36 : 36 ≤ c := by nlinarith only [hc,hr2]
    have hc0 : 0 < c := by linarith only [hc36]
    have ha : 0 < a := by
      by_contra! h
      have : a=0 := by omega
      rw [this] at ht; simp at ht; omega
    have hlogc : 0 < Real.log c := Real.log_pos (by linarith only [hc36])
    have ha1 : (a : ℝ) ≤ c*E/(24*r^2) :=
      Nat.floor_le (le_trans zero_le_one (Nat.floor_pos.mp ha))
    have hE : 0 < E := by
      have h1 : (1:ℝ) ≤ c*E/(24*r^2) := Nat.floor_pos.mp ha
      rw [le_div_iff₀ (by positivity)] at h1
      by_contra! hneg
      nlinarith only [h1,hneg,hc0,hr2]
    let d₁ := max d 1
    have hd₁ : 0 < d₁ := lt_max_of_lt_right one_pos
    have hpow : d₁^P' = d^P' := by
      rcases Nat.eq_zero_or_pos P' with h | h
      · rw [h]; simp
      · have hd : 0 < d := by
          by_contra! h'
          have : d=0 := by omega
          rw [this,zero_pow (by omega)] at ht; simp at ht; omega
        rw [show d₁ = d from max_eq_left hd]
    have hpowR : (d₁ : ℝ)^P' = (d : ℝ)^P' := by exact_mod_cast hpow
    have hgd : 2*(P' : ℝ)*((2*(d₁ : ℝ)+1)*Real.log c) ≤ E := by
      rcases Nat.eq_zero_or_pos P' with h | h
      · rw [h]; simp; exact hE.le
      · have hd : 0 < d := by
          by_contra! h'
          have : d=0 := by omega
          rw [this,zero_pow (by omega)] at ht; simp at ht; omega
        rw [show d₁ = d from max_eq_left hd]
        have hd1 : (d : ℝ) ≤ E/(3*r*Real.log c) :=
          Nat.floor_le (le_trans zero_le_one (Nat.floor_pos.mp hd))
        rw [le_div_iff₀ (by positivity)] at hd1
        have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
        have hP : 2*(P' : ℝ) ≤ r := by dsimp only [r]; linarith only
        have hP0 : (0:ℝ) ≤ 2*(P' : ℝ) := by positivity
        have h1 : (2*(d : ℝ)+1)*Real.log c ≤ 3*d*Real.log c :=
          mul_le_mul_of_nonneg_right (by linarith only [hd']) hlogc.le
        have h2 : 2*(P' : ℝ)*(3*d*Real.log c) ≤ r*(3*d*Real.log c) :=
          mul_le_mul_of_nonneg_right hP (by positivity)
        have h3 : r*(3*(d : ℝ)*Real.log c) = d*(3*r*Real.log c) := by ring
        nlinarith only [mul_le_mul_of_nonneg_left h1 hP0,h2,h3,hd1,hE]
    have hM : (2*r+2)*c ≤ M := Nat.le_ceil _
    have hMr : (1:ℝ) ≤ M := by nlinarith only [hM,hc36,hr2]
    let T : ℝ := 2^(2*P'+1)*(a : ℝ)^(P'+1)*(d : ℝ)^P'
    have hT0 : 0 ≤ T := by dsimp only [T]; positivity
    change 50*(M : ℝ)*Real.log (1024*M*(T+1)) ≤ Λ at hcond
    have hX : T+4 ≤ 1024*M*(T+1) := by nlinarith only [hMr,hT0]
    have hXpos : 0 < 1024*(M : ℝ)*(T+1) := by positivity
    have hlogX : 0 ≤ Real.log (1024*M*(T+1)) :=
      Real.log_nonneg (by nlinarith only [hMr,hT0])
    have hML : (M : ℝ)*Real.log (1024*M*(T+1)) ≤ Λ/50 := by linarith only [hcond]
    have hlogle : Real.log (1024*M*(T+1)) ≤ Λ/24 := by
      nlinarith only [hML,hlogX,hMr]
    have hT : T+4 ≤ Real.exp (Λ/24) := by
      apply hX.trans
      rw [← Real.exp_log hXpos]
      exact Real.exp_le_exp.mpr hlogle
    obtain ⟨N,hN⟩ : ∃ N, 2*P'+2+N = (p.n : ℕ) := ⟨(p.n : ℕ)-(2*P'+2),by omega⟩
    let B := η*p.R^2/(p.n : ℝ)
    have hnp : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
    have hBp : 0 < B := by dsimp only [B]; positivity
    have hη' : B*(p.n : ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    obtain ⟨I,hI⟩ := pairs (N := N) hN (by omega) hg hcg hc
      (by dsimp only [g]; field_simp) hR hε he (Λ := Λ) rfl a d₁ M ha hd₁
      (by
        have : (a : ℝ)*(24*r^2/c) ≤ c*E/(24*r^2)*(24*r^2/c) :=
          mul_le_mul_of_nonneg_right ha1 (by positivity)
        have e : c*E/(24*r^2)*(24*r^2/c) = E := by field_simp
        exact this.trans_eq e)
      hgd hM (by rw [hpowR]; linarith only [hML]) (by rw [hpowR]; exact hT) B hBp
    exact ⟨I,by simpa only [hη'] using hI t (by rw [hpow]; exact ht)⟩
  next _ => exact hzero (by omega)

end LongTails.Proofs.SeparableLogisticPairedRing

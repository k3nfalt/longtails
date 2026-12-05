import LongTails.Proofs.SeparableLogisticPairedRing

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticRingFiring
open LongTails.Proofs.SeparableLogisticPairedPath
open LongTails.Proofs.SeparableLogisticPairedRing

namespace LongTails.Proofs.SeparableLogisticTripleRing

def tpartner (k : ℕ) : ℕ := if k%2=1 then k+1 else k-1

def tripG {r : ℕ} (t q b : ℝ) (j i : Fin r) : ℝ :=
  if (i : ℕ)=(j : ℕ) then 1 else if (i : ℕ)<3 ∧ (j : ℕ)<3 then -t
  else if 3 ≤ (j : ℕ) ∧ (i : ℕ)=tpartner j then -q else -b

lemma trip_low {r : ℕ} {t q b : ℝ} (i k : Fin r) (hi : (i : ℕ)<3) (hk : (k : ℕ)<3)
    (hne : (i : ℕ) ≠ k) : tripG t q b k i = -t := by
  simp [tripG, hne, hi, hk]

lemma tripG_coupled {j : ℕ} {t q b s : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) (ht : t ≤ 1) (hbq : b ≤ q)
    (hq : q ≤ 1) (h3 : 1-2*t-2*(j : ℝ)*b = s) (hp : 1-q-(2*(j : ℝ)+1)*b = s) (hs : 0 ≤ s) :
    Coupled (tripG (r := 2*j+3) t q b) b (1-s) where
  diag := fun i => by simp [tripG]
  symm := fun i k => by
    unfold tripG tpartner
    split_ifs <;> first | rfl | (exfalso; omega)
  low := fun i k h => by
    have h' : (i : ℕ) ≠ k := fun h' => h (Fin.ext h')
    unfold tripG
    split_ifs <;> first | linarith | (exfalso; omega)
  bound := fun i k => by
    unfold tripG
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  sum := fun k => by
    have hk := k.isLt
    by_cases h : (k : ℕ)<3
    · have hcard : ∑ i : Fin (2*j+3), (if (i : ℕ)<3 then (b-t) else 0) = 3*(b-t) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i<3 then (b-t) else 0) (2*j+3)]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
        have : (Finset.range (2*j+3)).filter (fun i => i<3) = Finset.range 3 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [this]; simp
      have e : ∀ i, tripG t q b k i
          = -b+(if i=k then 1+t else 0)+(if (i : ℕ)<3 then b-t else 0) := by
        intro i
        have hik : i = k ↔ (i : ℕ) = k := Fin.ext_iff
        unfold tripG
        simp only [hik]
        split_ifs <;> first | ring1 | (exfalso; omega)
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
      push_cast; linarith
    · have hp' : tpartner k < 2*j+3 := by unfold tpartner; split_ifs <;> omega
      let pp : Fin (2*j+3) := ⟨tpartner k, hp'⟩
      have e : ∀ i, tripG t q b k i
          = -b+(if i=k then 1+b else 0)+(if i=pp then b-q else 0) := by
        intro i
        have hik : i = k ↔ (i : ℕ) = k := Fin.ext_iff
        have hip : i = pp ↔ (i : ℕ) = tpartner k := Fin.ext_iff
        unfold tripG
        simp only [hik, hip]
        unfold tpartner
        split_ifs <;> first | ring1 | (exfalso; omega)
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; linarith
  pos := hb
  cap := by linarith

lemma chained_tl3 {r : ℕ} (hr : 0 < r) {t q b : ℝ} {a d : ℕ} (hb0 : 0 ≤ b) (hbq : b ≤ q)
    (hq1 : q ≤ 1) (ha : 0 < a) (hd : 0 < d) : ∀ n k (i : Fin r), (i : ℕ)+1 = k → 3 ≤ k →
    k+n ≤ r → chained (tripG t q b) i (tl hr b q d a k n)
  | 0, _, _, _, _, _ => trivial
  | n+1, k, i, hi, h3, hk => by
    have hkr : k%r = k := Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, ?_, ?_, ?_, chained_tl3 hr hb0 hbq hq1 ha hd n (k+1) ⟨k%r, Nat.mod_lt _ hr⟩
      (by simp [hkr]) (by omega) (by omega)⟩
    · unfold tripG tpartner
      simp only [hkr]
      split_ifs <;> first | linarith | (exfalso; omega)
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · split_ifs <;> assumption

lemma triples {p : Params} {j N : ℕ} (hn : 2*j+3+N=(p.n : ℕ)) (hN1 : 1 ≤ N)
    {g c Λ : ℝ} (hg : 0 < g) (hcg : c*g^2 = 1) (hc : 9*(2*(j : ℝ)+3)^2 ≤ c)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hΛ : Λ = Real.log (1/(2*(p.n : ℝ)*p.ε)))
    (e a d M : ℕ) (he : 0 < e) (ha : 0 < a) (hd : 0 < d)
    (hge : 54*(e : ℝ) ≤ Λ/24-Real.log (2048*c))
    (hga : 3*(j : ℝ)*((2*(a : ℝ)+1)*(8*(2*(j : ℝ)+3)/c)) ≤ Λ/24-Real.log (2048*c))
    (hgd : 3*(j : ℝ)*((2*(d : ℝ)+1)*Real.log c) ≤ Λ/24-Real.log (2048*c))
    (hM : (2*(2*(j : ℝ)+3)+2)*c ≤ M)
    (hUM : 25*(M : ℝ)*Real.log (1024*M*(2^(2*j+2)*(e : ℝ)^2*(a : ℝ)^j*(d : ℝ)^j+1)) ≤ Λ/2)
    (hT : 2^(2*j+2)*(e : ℝ)^2*(a : ℝ)^j*(d : ℝ)^j+4 ≤ Real.exp (Λ/24)) (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ i ≤ e^2*a^j*d^j,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[i] 0) := by
  let rr : ℝ := 2*(j : ℝ)+3
  have hrc : ((2*j+3 : ℕ) : ℝ) = rr := by push_cast; rfl
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hrr2 : 2 ≤ rr := by dsimp only [rr]; linarith only [hj0]
  have hrr0 : 0 < rr := by linarith only [hrr2]
  change 9*rr^2 ≤ c at hc
  change 3*(j : ℝ)*((2*(a : ℝ)+1)*(8*rr/c)) ≤ Λ/24-Real.log (2048*c) at hga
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
  let tt := (1-(4*rr-3)*g^2)/2
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have hq0 : 1/2 ≤ q := by dsimp only [q]; linarith only [hrg,hA,hg2]
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith only [hC2,hg2]
  have hbq : b ≤ q := by dsimp only [b,q]; linarith only [hrg,hA,hB4,hg2]
  have ht0 : 1/4 ≤ tt := by dsimp only [tt]; linarith only [hrg,hA,hg2]
  have ht1 : tt ≤ 1 := by dsimp only [tt]; linarith only [hC2,hg2]
  have hbt : b ≤ tt := by dsimp only [b]; linarith only [ht0,hrg,hB4]
  have hC := tripG_coupled (j := j) (s := 3*((2*j+3 : ℕ) : ℝ)*g^2) hg2.le hbt ht1 hbq hq1
    (by rw [hrc]; dsimp only [tt,b,rr]; ring) (by rw [hrc]; dsimp only [q,b,rr]; ring)
    (by positivity)
  have hrpos : 0 < 2*j+3 := by omega
  have hm1 : 1%(2*j+3) = 1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : 2%(2*j+3) = 2 := Nat.mod_eq_of_lt (by omega)
  let i0 : Fin (2*j+3) := ⟨0, hrpos⟩
  let i1 : Fin (2*j+3) := ⟨1%(2*j+3), Nat.mod_lt _ hrpos⟩
  let i2 : Fin (2*j+3) := ⟨2%(2*j+3), Nat.mod_lt _ hrpos⟩
  have hv0 : (i0 : ℕ) = 0 := rfl
  have hv1 : (i1 : ℕ) = 1 := hm1
  have hv2 : (i2 : ℕ) = 2 := hm2
  let t3 : List (ℝ × ℕ × Fin (2*j+3)) := (tt, e, i1) :: (tt, e, i2) :: tl hrpos b q d a 3 (2*j)
  have hch : chained (tripG tt q b) i0 t3 :=
    ⟨(trip_low i0 i1 (by omega) (by omega) (by omega)).le, by linarith only [ht0], ht1, he,
      (trip_low i1 i2 (by omega) (by omega) (by omega)).le, by linarith only [ht0], ht1, he,
      chained_tl3 hrpos hg2.le hbq hq1 ha hd (2*j) 3 i2 (by omega) le_rfl (by omega)⟩
  have hrows : rows t3 = rows (tl hrpos b q d a 1 (2*j+2)) := rfl
  have hnod : (i0 :: rows t3).Nodup := by
    rw [hrows]
    refine List.nodup_cons.mpr ⟨fun h => ?_, rows_tl_nodup hrpos b q d a _ 1 (by omega)⟩
    have := rows_tl_ge hrpos b q d a _ 1 i0 (by omega) h
    omega
  have hsz : size t3 = e^2*a^j*d^j := by
    change e*(e*size (tl hrpos b q d a 3 (2*j))) = _
    rw [size_tl]; ring
  have hgain : gain t3 = tt^(2*e+1)*(tt^(2*e+1)*(b^(2*d+1)*q^(2*a+1))^j) := by
    change tt^(2*e+1)*(tt^(2*e+1)*gain (tl hrpos b q d a 3 (2*j))) = _
    rw [gain_tl]
  have hlen3 : t3.length = 2*j+2 := by
    change (tl hrpos b q d a 3 (2*j)).length+1+1 = _
    rw [tl_length]
  have hE : 0 < Λ/24-Real.log (2048*c) := by linarith only [hge,he']
  have hlogc : 0 < Real.log c := Real.log_pos (by linarith only [hc36])
  have hq' : 0 < q := by linarith only [hq0]
  have ht' : 0 < tt := by linarith only [ht0]
  have hb' : 0 < b := hg2
  have hlogq : -(8*rr/c) ≤ Real.log q := by
    have h1 := Real.one_sub_inv_le_log_of_pos hq'
    have h2 : q⁻¹ ≤ 1+2*((4*rr-2)*g^2) := by
      rw [inv_le_iff_one_le_mul₀ hq']
      have hx0 : 0 ≤ (4*rr-2)*g^2 := by nlinarith only [hrr2,hg2]
      have hx1 : (4*rr-2)*g^2 ≤ 1/2 := by linarith only [hrg,hA,hg2]
      dsimp only [q]; nlinarith only [hx0,hx1]
    have h3 : 8*rr/c = 8*rr*g^2 := by rw [hG]; ring
    linarith only [h1,h2,h3,hg2]
  have hlogt : -3 ≤ Real.log tt := by
    have h1 := Real.one_sub_inv_le_log_of_pos ht'
    have h2 : tt⁻¹ ≤ 4 := by
      rw [inv_le_iff_one_le_mul₀ ht']
      linarith only [ht0]
    linarith only [h1,h2]
  have hlogb : Real.log b = -Real.log c := by
    dsimp only [b]; rw [hG,one_div,Real.log_inv]
  have hgainpos : 0 < gain t3 := by rw [hgain]; positivity
  have hloggain : -(Λ/24-Real.log (2048*c)) ≤ Real.log (gain t3) := by
    have e0 : Real.log (tt^(2*e+1)) = ((2*e+1 : ℕ) : ℝ)*Real.log tt := Real.log_pow _ _
    have e1 : Real.log (q^(2*a+1)) = ((2*a+1 : ℕ) : ℝ)*Real.log q := Real.log_pow _ _
    have e2 : Real.log (b^(2*d+1)) = ((2*d+1 : ℕ) : ℝ)*Real.log b := Real.log_pow _ _
    have e3 : Real.log ((b^(2*d+1)*q^(2*a+1))^j)
        = (j : ℝ)*Real.log (b^(2*d+1)*q^(2*a+1)) := Real.log_pow _ _
    have e4 : Real.log (b^(2*d+1)*q^(2*a+1)) = Real.log (b^(2*d+1))+Real.log (q^(2*a+1)) :=
      Real.log_mul (by positivity) (by positivity)
    have e5 : Real.log (tt^(2*e+1)*(b^(2*d+1)*q^(2*a+1))^j)
        = Real.log (tt^(2*e+1))+Real.log ((b^(2*d+1)*q^(2*a+1))^j) :=
      Real.log_mul (by positivity) (by positivity)
    have e6 : Real.log (gain t3)
        = Real.log (tt^(2*e+1))+Real.log (tt^(2*e+1)*(b^(2*d+1)*q^(2*a+1))^j) := by
      rw [hgain]; exact Real.log_mul (by positivity) (by positivity)
    rw [e6,e5,e3,e4,e0,e1,e2,hlogb]
    push_cast
    have k1 : -(18*(e : ℝ)) ≤ 2*((2*(e : ℝ)+1)*Real.log tt) := by
      nlinarith only [mul_nonneg (by linarith only [he'] : (0:ℝ) ≤ 2*e+1)
        (by linarith only [hlogt] : 0 ≤ Real.log tt+3),he']
    have hy : 0 ≤ (j : ℝ)*(2*(a : ℝ)+1) := by positivity
    have k2 := mul_le_mul_of_nonneg_left hlogq hy
    nlinarith only [k1,k2,hge,hga,hgd]
  obtain ⟨I,hI⟩ := core (N := N) hn (by omega) hN1 hg hcg (by rw [hrc]; exact hc) hγ hR hε h0 hΛ
    hC i0 t3 hch hnod hgainpos hloggain hE M (by rw [hrc]; exact hM)
    (2^(2*j+2)*(e : ℝ)^2*(a : ℝ)^j*(d : ℝ)^j)
    (by rw [hlen3,hsz]; push_cast; exact le_of_eq (by ring)) hUM hT B hB
  exact ⟨I,fun i hi => hI i (by rw [hsz]; exact hi)⟩

noncomputable def triplesCount (p : Params) (j : ℕ) : ℕ :=
  let c := (p.R/p.γ)^2
  let r := 2*(j : ℝ)+3
  let Λ := Real.log (1/(2*(p.n : ℝ)*p.ε))
  let E := Λ/24-Real.log (2048*c)
  let M := ⌈(2*r+2)*c⌉₊
  let e := ⌊E/54⌋₊
  let a := ⌊c*E/(72*r^2)⌋₊
  let d := ⌊E/(9*r*Real.log c)⌋₊
  if 2*j+3 < (p.n : ℕ) ∧ 9*r^2 ≤ c ∧
      50*(M : ℝ)*Real.log (1024*M*(2^(2*j+2)*(e : ℝ)^2*(a : ℝ)^j*(d : ℝ)^j+1)) ≤ Λ then
    e^2*a^j*d^j
  else 0

lemma triples_at {p : Params} (P : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε)
    (he : p.ε < Real.log 2) (η : ℝ) (hη : 0 < η) (j t : ℕ) (ht : t ≤ triplesCount p j) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hzero (h : t=0) : ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) :=
    ⟨P,by simpa only [h,Function.iterate_zero_apply,loss_zero] using he⟩
  by_cases ht0 : t=0
  · exact hzero ht0
  obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P hγ
  let g := p.γ/p.R
  let c := (p.R/p.γ)^2
  let r := 2*(j : ℝ)+3
  let Λ := Real.log (1/(2*(p.n : ℝ)*p.ε))
  let E := Λ/24-Real.log (2048*c)
  let M := ⌈(2*r+2)*c⌉₊
  let e := ⌊E/54⌋₊
  let a := ⌊c*E/(72*r^2)⌋₊
  let d := ⌊E/(9*r*Real.log c)⌋₊
  change t ≤ if 2*j+3 < (p.n : ℕ) ∧ 9*r^2 ≤ c ∧
    50*(M : ℝ)*Real.log (1024*M*(2^(2*j+2)*(e : ℝ)^2*(a : ℝ)^j*(d : ℝ)^j+1)) ≤ Λ then
    e^2*a^j*d^j else 0 at ht
  split at ht
  next hh =>
    obtain ⟨hn5,hc,hcond⟩ := hh
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have hr2 : 2 ≤ r := by dsimp only [r]; linarith only [hj0]
    have hjr : (j : ℝ) ≤ r := by dsimp only [r]; linarith only [hj0]
    have hg : 0 < g := by dsimp only [g]; positivity
    have hcg : c*g^2 = 1 := by dsimp only [c,g]; field_simp
    have hc36 : 36 ≤ c := by nlinarith only [hc,hr2]
    have hc0 : 0 < c := by linarith only [hc36]
    have hlogc : 0 < Real.log c := Real.log_pos (by linarith only [hc36])
    have hepos : 0 < e := by
      by_contra! h
      have : e=0 := by omega
      rw [this] at ht; simp at ht; omega
    have he1 : (e : ℝ) ≤ E/54 := Nat.floor_le (le_trans zero_le_one (Nat.floor_pos.mp hepos))
    have he' : (1:ℝ) ≤ e := by exact_mod_cast hepos
    have hE : 0 < E := by linarith only [he1,he']
    have hge : 54*(e : ℝ) ≤ E := by linarith only [he1]
    have hcase : j = 0 ∨ (0 < a ∧ 0 < d) := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact Or.inl h
      · right
        constructor
        · by_contra! h'
          have : a=0 := by omega
          rw [this,zero_pow (by omega)] at ht; simp at ht; omega
        · by_contra! h'
          have : d=0 := by omega
          rw [this,zero_pow (by omega)] at ht; simp at ht; omega
    let a₁ := max a 1
    let d₁ := max d 1
    have ha₁ : 0 < a₁ := lt_max_of_lt_right one_pos
    have hd₁ : 0 < d₁ := lt_max_of_lt_right one_pos
    have hpa : a₁^j = a^j := by
      rcases hcase with h | h
      · rw [h]; simp
      · rw [show a₁ = a from max_eq_left h.1]
    have hpd : d₁^j = d^j := by
      rcases hcase with h | h
      · rw [h]; simp
      · rw [show d₁ = d from max_eq_left h.2]
    have hpaR : (a₁ : ℝ)^j = (a : ℝ)^j := by exact_mod_cast hpa
    have hpdR : (d₁ : ℝ)^j = (d : ℝ)^j := by exact_mod_cast hpd
    have hga : 3*(j : ℝ)*((2*(a₁ : ℝ)+1)*(8*r/c)) ≤ E := by
      rcases hcase with h | h
      · rw [h,Nat.cast_zero,mul_zero,zero_mul]; exact hE.le
      · rw [show a₁ = a from max_eq_left h.1]
        have ha1 : (a : ℝ) ≤ c*E/(72*r^2) :=
          Nat.floor_le (le_trans zero_le_one (Nat.floor_pos.mp h.1))
        have ha' : (1:ℝ) ≤ a := by exact_mod_cast h.1
        have h1 : (2*(a : ℝ)+1)*(8*r/c) ≤ 3*a*(8*r/c) :=
          mul_le_mul_of_nonneg_right (by linarith only [ha']) (by positivity)
        have h2 : 3*(j : ℝ)*(3*a*(8*r/c)) ≤ 3*r*(3*a*(8*r/c)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hjr]) (by positivity)
        have h3 : 3*r*(3*(a : ℝ)*(8*r/c)) = a*(72*r^2/c) := by ring
        have h4 : (a : ℝ)*(72*r^2/c) ≤ E := by
          have := mul_le_mul_of_nonneg_right ha1 (by positivity : 0 ≤ 72*r^2/c)
          have e' : c*E/(72*r^2)*(72*r^2/c) = E := by field_simp
          exact this.trans_eq e'
        have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3*(j : ℝ))
        linarith only [h2,h3,h4,h5]
    have hgd : 3*(j : ℝ)*((2*(d₁ : ℝ)+1)*Real.log c) ≤ E := by
      rcases hcase with h | h
      · rw [h,Nat.cast_zero,mul_zero,zero_mul]; exact hE.le
      · rw [show d₁ = d from max_eq_left h.2]
        have hd1 : (d : ℝ) ≤ E/(9*r*Real.log c) :=
          Nat.floor_le (le_trans zero_le_one (Nat.floor_pos.mp h.2))
        have hd' : (1:ℝ) ≤ d := by exact_mod_cast h.2
        have h1 : (2*(d : ℝ)+1)*Real.log c ≤ 3*d*Real.log c :=
          mul_le_mul_of_nonneg_right (by linarith only [hd']) hlogc.le
        have h2 : 3*(j : ℝ)*(3*d*Real.log c) ≤ 3*r*(3*d*Real.log c) :=
          mul_le_mul_of_nonneg_right (by linarith only [hjr]) (by positivity)
        have h3 : 3*r*(3*(d : ℝ)*Real.log c) = d*(9*r*Real.log c) := by ring
        have h4 : (d : ℝ)*(9*r*Real.log c) ≤ E := by
          have := mul_le_mul_of_nonneg_right hd1 (by positivity : 0 ≤ 9*r*Real.log c)
          have e' : E/(9*r*Real.log c)*(9*r*Real.log c) = E := by field_simp
          exact this.trans_eq e'
        have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3*(j : ℝ))
        linarith only [h2,h3,h4,h5]
    have hM : (2*r+2)*c ≤ M := Nat.le_ceil _
    have hMr : (1:ℝ) ≤ M := by nlinarith only [hM,hc36,hr2]
    let T : ℝ := 2^(2*j+2)*(e : ℝ)^2*(a : ℝ)^j*(d : ℝ)^j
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
    obtain ⟨N,hN⟩ : ∃ N, 2*j+3+N = (p.n : ℕ) := ⟨(p.n : ℕ)-(2*j+3),by omega⟩
    let B := η*p.R^2/(p.n : ℝ)
    have hnp : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
    have hBp : 0 < B := by dsimp only [B]; positivity
    have hη' : B*(p.n : ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    obtain ⟨I,hI⟩ := triples (N := N) hN (by omega) hg hcg hc
      (by dsimp only [g]; field_simp) hR hε he (Λ := Λ) rfl e a₁ d₁ M hepos ha₁ hd₁
      hge hga hgd hM
      (by rw [hpaR,hpdR]; linarith only [hML]) (by rw [hpaR,hpdR]; exact hT) B hBp
    exact ⟨I,by simpa only [hη'] using hI t (by rw [hpa,hpd]; exact ht)⟩
  next _ => exact hzero (by omega)

end LongTails.Proofs.SeparableLogisticTripleRing

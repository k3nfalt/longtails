import LongTails.Proofs.BitBudgetLowerBound

open OracleTemplate

namespace LongTails.Proofs.RelativeBitsCounting

open BitBudgetCounting BitBudgetHard BitBudgetLowerBound BitBudgetLeaves
open BitBudgetInstance BitBudgetStationarity

variable {ι Q R P W : Type} [Fintype ι] [DecidableEq ι]
  {blk : ι → ℕ} {T : ℕ} {s : ℝ} {x0 : EuclideanSpace ℝ ι}

structure Channel (blk : ι → ℕ) (T : ℕ) (s : ℝ) (x0 : EuclideanSpace ℝ ι)
    (Q R P : Type) where
  pt : Q → P
  read : P → EuclideanSpace ℝ ι
  send : Inst ι → Q → R
  hu : ∀ j I q, qv (blockSet blk j) (I.u j) (coords s x0 (read (pt q))) ≤ 1 / 8 →
    2 ≤ nsq (workSet blk T) (coords s x0 (read (pt q)) - (2 : ℝ) • I.v j) →
    send I q = send (I.zeroU j) q
  hv : ∀ j I q, 0 < j →
    qv (blockSet blk (j - 1)) (I.u (j - 1)) (coords s x0 (read (pt q))) ≤ 1 / 8 →
    send I q = send (I.zeroV j) q

variable (C : Channel blk T s x0 Q R P) (A : Algorithm Q R P)

noncomputable def view : Model (Inst ι) Q R P where
  ora := C.send
  pt := C.pt
  cert j h x := 1 / 8 < qv (blockSet blk j) (h.u j) (coords s x0 (C.read x))
  gate j h x := nsq (workSet blk T) (coords s x0 (C.read x) - (2 : ℝ) • h.v j) < 2
  zu j h := h.zeroU j
  zv j h := h.zeroV j
  iso_u j h q hc hg := C.hu j h q (not_lt.mp hc) (not_lt.mp hg)
  iso_v j h q hn := C.hv j h q (Nat.pos_of_ne_zero (not_or.mp hn).1)
    (not_lt.mp (not_or.mp hn).2)

variable (decode : Inst ι → Q → W → R)

def replay (h : Inst ι) (u : A.State) (rs : ℕ → W) : ℕ → A.State
  | 0 => u
  | k + 1 =>
    let y := replay h u rs k
    A.update y (decode h (A.query y).2 (rs k))

def Limited (n : ℕ) : Prop :=
  ∀ j I q, 0 < n → ∃ w, C.send I q = decode (I.zeroV j) q w

omit [DecidableEq ι] in
lemma hit [Inhabited W] (z : A.Seed) (N n j : ℕ) (I : Inst ι)
    (hl : Limited C decode n) (hb : Bad2 (view C) A z N n j I) :
    ∃ τ k, τ ≤ N ∧ k ≤ n ∧ ∃ rs : Fin n → W,
      (view C).gate j I (C.pt (A.query (replay A decode (I.zeroV j)
        (st (view C) A z (I.zeroV j) τ) (ext rs) k)).2) := by
  classical
  obtain ⟨t, htN, hg, hpre⟩ := hb
  let u := st (view C) A z I
  have hst : u (t - n) = st (view C) A z (I.zeroV j) (t - n) := by
    apply st_eq_of_agree
    intro t' ht'
    have h1 := hpre t' (by omega)
    rw [probe_lt _ _ _ _ (by omega : t' < N)] at h1
    exact (view C).iso_v j I _ h1
  choose w hw using fun i : Fin n => hl j I (A.query (u (t - n + i.val))).2 (Nat.zero_lt_of_lt i.isLt)
  refine ⟨t - n, t - (t - n), by omega, by omega, w, ?_⟩
  rw [probe_lt _ _ _ _ htN] at hg
  have e (k : ℕ) (hk : k ≤ n) :
      replay A decode (I.zeroV j) (st (view C) A z (I.zeroV j) (t - n)) (ext w) k =
        u (t - n + k) := by
    induction k with
    | zero => exact hst.symm
    | succ k ih =>
      simp only [replay, ih (by omega), ext, show k < n by omega, ↓reduceDIte]
      rw [← hw ⟨k, by omega⟩]
      exact (st_succ (view C) A z I (t - n + k)).symm
  rw [e _ (by omega), show t - n + (t - (t - n)) = t by omega]
  exact hg

theorem certificate_bound (z : A.Seed) (N : ℕ) {j : ℕ} (hj : j < T) (hS : 0 < (blockSet blk j).card)
    [DecidablePred fun w : Sig T ι => Bad1 (view C) A z N j (inst blk T w)] :
    ((Finset.univ.filter fun w : Sig T ι =>
      Bad1 (view C) A z N j (inst blk T w)).card : ℝ) ≤
      (N + 1) * Real.exp (-((blockSet blk j).card / 128)) * Fintype.card (Sig T ι) := by
  classical
  let S : Sig T ι → Finset (ι → Bool) := fun w =>
    (Finset.range (N + 1)).biUnion fun t => Finset.univ.filter fun c : ι → Bool =>
      1 / 8 < qv (blockSet blk j) (uvec (blockSet blk j).card c)
        (coords s x0 (C.read <| probe (view C) A z N ((inst blk T w).zeroU j) t))
  refine fiber_count_real (Sum.inl ⟨j, hj⟩) _ S _ (by positivity) ?_ ?_ ?_
  · intro w
    have h := card_biUnion_le_mul (Finset.range (N + 1)) (fun t =>
      Finset.univ.filter fun c : ι → Bool =>
        1 / 8 < qv (blockSet blk j) (uvec (blockSet blk j).card c)
          (coords s x0 (C.read <| probe (view C) A z N ((inst blk T w).zeroU j) t)))
      (Real.exp (-((blockSet blk j).card / 128)) * Fintype.card (ι → Bool))
      (fun t _ => cert_count _ hS _)
    rw [Finset.card_range] at h
    push_cast at h
    rw [mul_assoc]
    exact h
  · intro w c
    simp only [S, inst_zeroU_update blk T w hj c]
  · intro w hb
    obtain ⟨t, ht, hc⟩ := bad1_mem (view C) A z N j _ hb
    rw [Finset.mem_biUnion]
    refine ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change 1 / 8 < qv (blockSet blk j) ((inst blk T w).u j)
      (coords s x0 (C.read <| probe (view C) A z N ((inst blk T w).zeroU j) t)) at hc
    rw [inst_u blk T w hj] at hc
    exact hc

variable [Fintype W] [Inhabited W]

theorem workspace_bound (z : A.Seed) (N n : ℕ) (hl : Limited C decode n) {j : ℕ} (hj : j < T) (hX : 0 < (workSet blk T).card)
    [DecidablePred fun w : Sig T ι => Bad2 (view C) A z N n j (inst blk T w)] :
    ((Finset.univ.filter fun w : Sig T ι =>
      Bad2 (view C) A z N n j (inst blk T w)).card : ℝ) ≤
      (N + 1) * ((n + 1) * ((Fintype.card W : ℝ) ^ n *
        Real.exp (-((workSet blk T).card / 8)))) * Fintype.card (Sig T ι) := by
  classical
  let G : Sig T ι → ℕ → ℕ → (Fin n → W) → Finset (ι → Bool) := fun w τ k rs =>
    Finset.univ.filter fun c : ι → Bool =>
      nsq (workSet blk T) (coords s x0 (C.read <| (view C).pt
        (A.query (replay A decode ((inst blk T w).zeroV j) (st (view C) A z ((inst blk T w).zeroV j) τ)
          (ext rs) k)).2) - (2 : ℝ) • uvec (workSet blk T).card c) < 2
  let S : Sig T ι → Finset (ι → Bool) := fun w =>
    (Finset.range (N + 1)).biUnion fun τ => (Finset.range (n + 1)).biUnion fun k =>
      (Finset.univ : Finset (Fin n → W)).biUnion fun rs => G w τ k rs
  refine fiber_count_real (Sum.inr ⟨j, hj⟩) _ S _ (by positivity) ?_ ?_ ?_
  · intro w
    have h3 : ∀ τ k, (((Finset.univ : Finset (Fin n → W)).biUnion fun rs => G w τ k rs).card : ℝ) ≤
        (Fintype.card W : ℝ) ^ n *
          (Real.exp (-((workSet blk T).card / 8)) * Fintype.card (ι → Bool)) := by
      intro τ k
      have h := card_biUnion_le_mul (Finset.univ : Finset (Fin n → W)) (fun rs => G w τ k rs)
        (Real.exp (-((workSet blk T).card / 8)) * Fintype.card (ι → Bool))
        (fun rs _ => gate_count _ hX _)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
      push_cast at h
      exact h
    have h2 : ∀ τ, (((Finset.range (n + 1)).biUnion fun k =>
        (Finset.univ : Finset (Fin n → W)).biUnion fun rs => G w τ k rs).card : ℝ) ≤
        (n + 1) * ((Fintype.card W : ℝ) ^ n *
          (Real.exp (-((workSet blk T).card / 8)) * Fintype.card (ι → Bool))) := by
      intro τ
      have h := card_biUnion_le_mul (Finset.range (n + 1)) (fun k =>
        (Finset.univ : Finset (Fin n → W)).biUnion fun rs => G w τ k rs) _ (fun k _ => h3 τ k)
      rw [Finset.card_range] at h
      push_cast at h
      exact h
    have h1 := card_biUnion_le_mul (Finset.range (N + 1)) (fun τ =>
      (Finset.range (n + 1)).biUnion fun k =>
        (Finset.univ : Finset (Fin n → W)).biUnion fun rs => G w τ k rs) _ (fun τ _ => h2 τ)
    rw [Finset.card_range] at h1
    push_cast at h1
    refine h1.trans (le_of_eq ?_)
    ring
  · intro w c
    simp only [S, G, inst_zeroV_update blk T w hj c]
  · intro w hb
    obtain ⟨τ, k, hτ, hk, rs, hg⟩ := hit C A decode z N n j _ hl hb
    simp only [S, G, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and,
      Finset.mem_filter]
    refine ⟨τ, by omega, k, by omega, rs, ?_⟩
    change nsq (workSet blk T) (coords s x0 (C.read <| (view C).pt
        (A.query (replay A decode ((inst blk T w).zeroV j) (st (view C) A z ((inst blk T w).zeroV j) τ)
          (ext rs) k)).2) - (2 : ℝ) • (inst blk T w).v j) < 2 at hg
    rw [inst_v blk T w hj] at hg
    exact hg

theorem joint_bound (z : A.Seed) (N n : ℕ) (hl : Limited C decode n) (D : ℝ)
    (hD : ∀ j, j < T → 0 < (blockSet blk j).card ∧ D ≤ (blockSet blk j).card)
    (hX : 0 < (workSet blk T).card)
    [DecidablePred fun w : Sig T ι => ∃ j, j < T ∧
      (Bad1 (view C) A z N j (inst blk T w) ∨
        Bad2 (view C) A z N n j (inst blk T w))] :
    ((Finset.univ.filter fun w : Sig T ι => ∃ j, j < T ∧
      (Bad1 (view C) A z N j (inst blk T w) ∨
        Bad2 (view C) A z N n j (inst blk T w))).card : ℝ) ≤
      T * ((N + 1) * Real.exp (-(D / 128)) + (N + 1) * ((n + 1) * ((Fintype.card W : ℝ) ^ n *
        Real.exp (-((workSet blk T).card / 8))))) * Fintype.card (Sig T ι) := by
  classical
  have hsub : (Finset.univ.filter fun w : Sig T ι => ∃ j, j < T ∧
      (Bad1 (view C) A z N j (inst blk T w) ∨
        Bad2 (view C) A z N n j (inst blk T w))) ⊆
      (Finset.range T).biUnion fun j =>
        (Finset.univ.filter fun w : Sig T ι =>
          Bad1 (view C) A z N j (inst blk T w)) ∪
        (Finset.univ.filter fun w : Sig T ι =>
          Bad2 (view C) A z N n j (inst blk T w)) := by
    intro w hw
    obtain ⟨j, hj, hb⟩ := (Finset.mem_filter.mp hw).2
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hb with hb | hb
    · exact Or.inl ⟨Finset.mem_univ _, hb⟩
    · exact Or.inr ⟨Finset.mem_univ _, hb⟩
  have h1 : ((Finset.univ.filter fun w : Sig T ι => ∃ j, j < T ∧
      (Bad1 (view C) A z N j (inst blk T w) ∨
        Bad2 (view C) A z N n j (inst blk T w))).card : ℝ) ≤
      (((Finset.range T).biUnion fun j =>
        (Finset.univ.filter fun w : Sig T ι =>
          Bad1 (view C) A z N j (inst blk T w)) ∪
        (Finset.univ.filter fun w : Sig T ι =>
          Bad2 (view C) A z N n j (inst blk T w))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 := card_biUnion_le_mul (Finset.range T) (fun j =>
        (Finset.univ.filter fun w : Sig T ι =>
          Bad1 (view C) A z N j (inst blk T w)) ∪
        (Finset.univ.filter fun w : Sig T ι =>
          Bad2 (view C) A z N n j (inst blk T w)))
    (((N + 1) * Real.exp (-(D / 128)) + (N + 1) * ((n + 1) * ((Fintype.card W : ℝ) ^ n *
        Real.exp (-((workSet blk T).card / 8))))) * Fintype.card (Sig T ι)) (by
      intro j hj
      have hjT := Finset.mem_range.mp hj
      have hu : (((Finset.univ.filter fun w : Sig T ι =>
          Bad1 (view C) A z N j (inst blk T w)) ∪
        (Finset.univ.filter fun w : Sig T ι =>
          Bad2 (view C) A z N n j (inst blk T w))).card : ℝ) ≤
          ((Finset.univ.filter fun w : Sig T ι =>
            Bad1 (view C) A z N j (inst blk T w)).card : ℝ) +
          ((Finset.univ.filter fun w : Sig T ι =>
            Bad2 (view C) A z N n j (inst blk T w)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hb1 := certificate_bound C A z N hjT (hD j hjT).1
      have hb2 := workspace_bound C A decode z N n hl hjT hX
      have hexp : Real.exp (-((blockSet blk j).card / 128)) ≤ Real.exp (-(D / 128)) := by
        apply Real.exp_le_exp.mpr
        have := (hD j hjT).2
        linarith
      have hW : (0 : ℝ) ≤ Fintype.card (Sig T ι) := Nat.cast_nonneg _
      have hb1' : (N + 1) * Real.exp (-((blockSet blk j).card / 128)) *
          Fintype.card (Sig T ι) ≤ (N + 1) * Real.exp (-(D / 128)) * Fintype.card (Sig T ι) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) hW
      linarith)
  rw [Finset.card_range] at h2
  refine (h1.trans h2).trans (le_of_eq ?_)
  ring


section Barrier

def layout (d : ℕ) := blkOf (512 * (Nat.log 2 d + 2)) (d := d)

variable {d B : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
  (D : Channel (layout d) T s x₀ Q R P) (dec : Inst (Fin d) → Q → Fin (2 ^ B) → R)

def Escaped (a : ℝ) (z : A.Seed) (N : ℕ) (w : Sig T (Fin d)) : Prop :=
  ∃ t, t ≤ N ∧ ((view D).cert (T - 1) (inst (layout d) T w)
    (probe (view D) A z N (inst (layout d) T w) t) ∨ ‖gradient (hardFn (layout d) T (inst (layout d) T w) a s x₀)
    (D.read (probe (view D) A z N (inst (layout d) T w) t))‖ < a / (3 * s))

open Classical in
lemma few (z : A.Seed) (N n : ℕ) (hl : Limited D dec n)
    (hT : 0 < T) (hB : 0 < B) (hdim : 2048 * T * (Nat.log 2 d + 2) ≤ d)
    (hN : N < T * (n + 2)) (hn : 32 * B * n ≤ d)
    {a : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ((Finset.univ.filter (Escaped A D a z N)).card : ℝ) ≤ Fintype.card (Sig T (Fin d)) / 4 := by
  let l := Nat.log 2 d + 2
  have hl2 : 2 ≤ l := by unfold l; omega
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hdim
  have hl' : 2 * d < 2 ^ l := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
    unfold l
    rw [pow_succ]
    omega
  have hdim' : 1024 * (2 * T) * l ≤ d := by unfold l; nlinarith
  have hpos : 0 < 512 * l := by omega
  have hblock (j : ℕ) (hj : j < T) : 512 * l ≤ (blockSet (layout d) j).card := by
    refine block_card hpos ?_
    have := Nat.mul_le_mul_right (512 * l) hj
    nlinarith
  have hw : d ≤ 2 * (workSet (layout d) T).card := by
    have h := work_card (d := d) hpos T hd
    have : 2 * (T * (512 * l)) ≤ d := by nlinarith
    change d ≤ 2 * (workSet (blkOf (512 * l) (d := d)) T).card
    omega
  have hX : 0 < (workSet (layout d) T).card := by omega
  let : Inhabited (Fin (2 ^ B)) := ⟨⟨0, Nat.two_pow_pos B⟩⟩
  have hj := joint_bound D A dec z N n hl (512 * (l : ℝ)) (fun j h =>
    ⟨hpos.trans_le (hblock j h), by exact_mod_cast hblock j h⟩) hX
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hj
  have hnum := numeric_half hl' hdim' (N := N) (by nlinarith) hn hB
    (m := (workSet (layout d) T).card) (by exact_mod_cast hw) (by omega) hl2
    (le_refl (512 * (l : ℝ)))
  push_cast at hnum
  refine le_trans ?_ (hj.trans ?_)
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro w h
    obtain ⟨_, t, ht, hsm⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra! he
    have hh := good_late (view D) A z N n T (inst (layout d) T w)
      he (T - 1) (by omega) t ht
    have hnc : ¬(view D).cert (T - 1) (inst (layout d) T w)
        (probe (view D) A z N (inst (layout d) T w) t) := by
      intro hc
      have := hh hc
      rw [show T - 1 + 1 = T by omega] at this
      omega
    have hu : ∀ j, j < T → nsq (blockSet (layout d) j) ((inst (layout d) T w).u j) = 1 := by
      intro j h
      rw [inst_u _ T w h]
      exact nsq_uvec _ (hpos.trans_le (hblock j h)) _
    exact (hsm.resolve_left hnc).not_ge (hard_large (inst_ok _ _ w) hu ha hs _ _
      ⟨T - 1, by omega, lt_of_le_of_lt (not_lt.mp hnc) (by norm_num)⟩)
  · linarith only [mul_le_mul_of_nonneg_right hnum
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Sig T (Fin d))))]

end Barrier

end LongTails.Proofs.RelativeBitsCounting

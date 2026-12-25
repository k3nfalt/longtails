import LongTails.Proofs.LogisticWordPairs
import LongTails.Proofs.LogisticWordScale
import LongTails.Proofs.LogisticWordData
import LongTails.Proofs.LogisticTargetLower
import LongTails.Proofs.SeparableLogisticWeightedHorizon

open Real
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.LogisticTargetLoss

namespace LongTails.Proofs.LogisticWord

variable {m r : ℕ} {g A B : ℝ} {p : Params}

def Plan (m J : ℕ) (A κ : ℝ) : Prop :=
  ∀ {g B δ M D : ℝ}, 1/g^2 = κ → 0 < 2*m*g^2 → 2*m*g^2 ≤ 1/4 →
    Bounds B δ M → (m:ℝ)*D ≤ M → 8*δ*A ≤ D → 8*δ ≤ D →
    ∃ (F : Frame m (2*m*g^2)), ∃ y, Walk F B δ M (fun _ => D) y J ∧
      (∀ i, 0 ≤ y i) ∧ ∑ i,y i ≤ M

lemma long_step {J : ℕ} (hm : 2 ≤ m) (hg : 0 < g)
    (hc : 64 ≤ 1/g^2) (a : 2^44 ≤ A) (b : A^40 ≤ B)
    (n : (p.n:ℝ) ≤ A^2) (c : 1/g^2 ≤ A^2)
    (size : (2*m ≤ (p.n:ℕ) ∧ 8*(m:ℝ) ≤ 1/g^2) ∨
      (m < (p.n:ℕ) ∧ 16*(p.n:ℝ)^2 ≤ 1/g^2))
    (j : (J:ℝ) ≤ A) (plan : Plan m J A (1/g^2))
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (η : ℝ) (hB : B=η*p.R^2/(p.n:ℝ))
    (he : p.ε < log 2) (lossgap : p.ε*(p.n:ℝ) < (1/A^8)/2) :
    ∃ I : Instance p, ∀ t ≤ J, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have a1 : 1 ≤ A := by linarith
  have ap : 0 < A := by linarith
  have mn : m < (p.n:ℕ) := by rcases size with h|h <;> omega
  let k := (p.n:ℕ)-m
  have kn : m+k = (p.n:ℕ) := by unfold k; omega
  have kp : 1 ≤ k := by omega
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast kp
  have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have nm : (m:ℝ) ≤ (p.n:ℝ) := by exact_mod_cast mn.le
  have g64 := (le_div_iff₀ (sq_pos_of_pos hg)).mp hc
  have fit : 8*(m:ℝ) ≤ 1/g^2 ∧ 2*g^2*(1+2*m/k)*(1+m/k) ≤ 1 := by
    rcases size with h|h
    · have mk : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
      have e := (div_le_iff₀ (by linarith : 0 < (k:ℝ))).mpr (by simpa using mk : (m:ℝ) ≤ 1*k)
      refine ⟨h.2,?_⟩
      rw [mul_div_assoc]
      calc
        _ ≤ 2*g^2*(1+2*1)*(1+1) := by gcongr
        _ ≤ 1 := by linarith [sq_nonneg g]
    · have e := (div_le_self (Nat.cast_nonneg (α:=ℝ) m) k1).trans nm
      have n2 := m2.trans nm
      refine ⟨le_trans (by nlinarith) h.2,?_⟩
      rw [mul_div_assoc]
      calc
        _ ≤ 2*g^2*(3*(p.n:ℝ))*(2*(p.n:ℝ)) := by gcongr <;> linarith
        _ ≤ 1 := by nlinarith only [(le_div_iff₀ (sq_pos_of_pos hg)).mp h.2,
          mul_nonneg (sq_nonneg g) (sq_nonneg (p.n:ℝ))]
  let ρ := 2*m*g^2
  have rp : 0 < ρ := by unfold ρ; positivity
  have ru : ρ ≤ 1/4 := by unfold ρ; linarith only [(le_div_iff₀ (sq_pos_of_pos hg)).mp fit.1]
  let δ := 1/A^8
  let d := g^2/100/m
  have dp : 0 < δ := by unfold δ; positivity
  have sd : 8*δ*A ≤ d := by
    have e : 800*(m:ℝ) ≤ A^5 := calc
      _ ≤ A*A^2 := mul_le_mul (by linarith) (nm.trans n) (by positivity) ap.le
      _ = A^3 := by ring
      _ ≤ A^5 := pow_le_pow_right₀ a1 (by decide)
    have f := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hg)).mp c)
      (show 0 ≤ A^5 by positivity)
    unfold d δ; field_simp; linarith only [e,f]
  have d8 : 8*δ ≤ d := (le_mul_of_one_le_right (by positivity) a1).trans sd
  have ds : δ ≤ g^2/100 := by
    have h : d ≤ g^2/100 := div_le_self (by positivity) (by linarith)
    linarith
  obtain ⟨pay,tail⟩ := stability (by linarith : 64 ≤ A) b j
  have dm : (m:ℝ)*d ≤ g^2/100 := by unfold d; field_simp; exact le_rfl
  obtain ⟨F,y,w,nn,sy⟩ := plan rfl rp ru ⟨dp,by linarith,tail⟩ dm sd d8
  obtain ⟨P⟩ := build_lift F hm (sq_pos_of_pos hg) rfl k1 fit.2 y nn sy
  exact realize P hg hR hγ hm kp kn η hB w nn dp ds (by linarith)
    (n.trans ((pow_le_pow_right₀ a1 (by decide : 2 ≤ 40)).trans b)) pay he lossgap

lemma plan_hard {J : ℕ} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (hm : 2 ≤ m) (a : 2^44 ≤ A) (ha : 1/sqrt p.ε = A^100) (j : (J:ℝ) ≤ A)
    (plan : Plan m J A ((p.R/p.γ)^2))
    (size : (2*m ≤ (p.n:ℕ) ∧ 8*(m:ℝ) ≤ (p.R/p.γ)^2) ∨
      (m < (p.n:ℕ) ∧ 16*(p.n:ℝ)^2 ≤ (p.R/p.γ)^2))
    {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : t ≤ J) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨I⟩ := instance_exists hp
  have ⟨n5,hc,ep,eu,gp,gR⟩ := hp
  let H := 1/sqrt p.ε
  let c := (p.R/p.γ)^2
  change 64 ≤ c at hc
  have cp : 0 < c := by linarith
  have np : 0 < (p.n:ℝ) := by exact_mod_cast p.n.pos
  have n1 : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have H0 : 0 < H := by unfold H; positivity
  have scale : p.ε*H^2=1 := by unfold H; rw [div_pow,one_pow,sq_sqrt ep.le]; field_simp
  change H = A^100 at ha
  have a1 : 1 ≤ A := by linarith
  have ap : 0 < A := by linarith
  have tj := ht
  have ta : (t:ℝ) ≤ A := (Nat.cast_le.mpr tj).trans j
  by_cases room : (p.n:ℝ) ≤ A^2 ∧ c ≤ A^2
  · let g := p.γ/p.R
    have rp := gp.trans_le gR
    have gg : 0 < g := div_pos gp rp
    have eq : 1/g^2 = c := by unfold c g; field_simp
    have hγ : p.R*g=p.γ := by unfold g; field_simp
    have high : A^2 ≤ H := ha.symm ▸ (pow_le_pow_right₀ a1 (by decide : 2 ≤ 100))
    by_cases early : η*p.R^2 ≤ H
    · have g8 : g ≤ 1/8 := by
        rw [← eq] at hc
        nlinarith [(le_div_iff₀ (sq_pos_of_pos gg)).mp hc]
      obtain ⟨D,hD⟩ := SeparableLogisticShortStep.below I gg g8 rp hγ hη
        (by nlinarith : 16 ≤ H) (by omega) fine.le ep eu scale le_rfl early
      refine ⟨D,hD t (Nat.le_floor (ta.trans ?_))⟩
      rw [le_div_iff₀ (by positivity)]
      have q : 4096*A ≤ H := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul q
        (show g^2 ≤ 1 by nlinarith) (sq_nonneg _) H0.le) H0.le]
    have b : A^40 ≤ η*p.R^2/(p.n:ℝ) := by
      rw [le_div_iff₀ np]
      calc
        _ ≤ A^40*A^2 := by gcongr; exact room.1
        _ = A^42 := by ring
        _ ≤ H := by rw [ha]; exact pow_le_pow_right₀ a1 (by decide)
        _ ≤ _ := le_of_not_ge early
    have gap : p.ε*(p.n:ℝ) < (1/A^8)/2 := by
      field_simp
      have l : 2*A^2*A^8 < H^2 := calc
        _ < A*A^2*A^8 := by gcongr; linarith
        _ = A^11 := by ring
        _ ≤ H^2 := by rw [ha,← pow_mul]; exact pow_le_pow_right₀ a1 (by decide)
      nlinarith only [mul_lt_mul_of_pos_left l ep,scale,mul_le_mul_of_nonneg_right room.1
        (show 0 ≤ 2*p.ε*A^8 by positivity)]
    rw [← eq] at hc
    obtain ⟨D,hD⟩ := long_step hm gg hc a b room.1 (eq.trans_le room.2)
      (by rw [eq]; exact size) j (by rw [eq]; exact plan) rp hγ η rfl eu gap
    exact ⟨D,hD t tj⟩
  · apply practical hp hη t
    apply Nat.le_floor
    obtain ⟨_,acc,hM⟩ := precision ep n5 fine
    rw [min_eq_left hM]
    have big : A^2 ≤ c*(p.n:ℝ) := by
      by_cases h : (p.n:ℝ) ≤ A^2
      · exact (le_of_not_ge fun z => room ⟨h,z⟩).trans (le_mul_of_one_le_right cp.le n1)
      · exact (le_of_not_ge h).trans (le_mul_of_one_le_left np.le (by linarith))
    apply ta.trans
    change A ≤ c*(log 2-p.ε)*(p.n:ℝ)/2^42
    nlinarith only [big,mul_le_mul_of_nonneg_right a ap.le,mul_le_mul_of_nonneg_right
      (show 1/2 ≤ log 2-p.ε by linarith only [acc,log_two_gt_d9]) (mul_pos cp np).le]

lemma word_hard (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (hm : 2 ≤ m) (hr : 2 ≤ r) (hl : 2000*(m:ℝ)*r ≤ log (1/sqrt p.ε))
    (size : (2*m ≤ (p.n:ℕ) ∧ 8*(m:ℝ) ≤ (p.R/p.γ)^2) ∨
      (m < (p.n:ℕ) ∧ 16*(p.n:ℝ)^2 ≤ (p.R/p.γ)^2))
    {η : ℝ} (hη : 0 < η) (t : ℕ) (ht : t ≤ r^(m-1)) :
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨A,a,ha,j,cap⟩ := scales hm hr
    (show 0 < 1/sqrt p.ε by have ep : 0 < p.ε := hp.2.2.1; positivity) hl
  apply plan_hard hp fine hm a ha j _ size hη t (ht.trans (visits_bounds hr (m-1)).1)
  intro g B δ M D _ rp ru h dm sd d8
  obtain ⟨F,edges⟩ := cycle hm rp ru
  let i : Fin m := ⟨0,by omega⟩
  have ready : Ready F δ M i (fun _ => D) := by
    have := h.pos
    refine ⟨fun _ => by linarith,?_,fun _ _ => .inl (by linarith)⟩
    simpa using dm
  obtain ⟨y,w,sy,_⟩ := block F edges h r (m-1) i (by simp [i]; omega)
    (fun _ => D) ready ((mul_le_mul_of_nonneg_left cap
      (by have := h.pos; positivity : 0 ≤ 8*δ)).trans sd)
  exact ⟨F,y,w,sy.1,sy.2.1⟩

lemma combined (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {η : ℝ} (hη : 0 < η) (t base : ℕ)
    (old : t ≤ base → ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0)) :
    let κ := (p.R/p.γ)^2
    let m := if 16*(p.n:ℝ)^2 ≤ κ then (p.n:ℕ)-1 else min ((p.n:ℕ)/2) ⌊κ/8⌋₊
    let r := ⌊log (1/sqrt p.ε)/(2000*(m:ℝ))⌋₊
    let low := ⌊κ*(log 2-p.ε)*min (p.n:ℝ) (log (2/p.ε)/p.ε)/2^42⌋₊
    t ≤ max base (max low (if 2 ≤ r then r^(m-1) else 0)) →
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  intro κ m r low ht
  rcases le_max_iff.mp ht with h|h
  · exact old h
  rcases le_max_iff.mp h with h|h
  · exact practical hp hη t h
  split at h
  · rename_i hr
    have hc : 64 ≤ κ := hp.2.1
    have hn := hp.1
    have hm : 2 ≤ m := by
      unfold m; split
      · omega
      · exact le_min (by omega) (Nat.le_floor (by push_cast; linarith))
    apply word_hard hp fine hm hr _ _ hη t h
    · have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
      have l := (precision hp.2.2.1 hn fine).1
      rw [mul_comm,← le_div_iff₀ (by positivity)]
      exact Nat.floor_le (div_nonneg (zero_le_one.trans l) (by positivity))
    · unfold m; split
      · exact .inr ⟨by omega,by assumption⟩
      · left
        refine ⟨by omega,?_⟩
        have lim : ((min ((p.n:ℕ)/2) ⌊κ/8⌋₊ : ℕ):ℝ) ≤ κ/8 :=
          (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith : 0 ≤ κ/8))
        change _ ≤ κ; linarith only [lim]
  · exact old (h.trans (Nat.zero_le _))

end LongTails.Proofs.LogisticWord

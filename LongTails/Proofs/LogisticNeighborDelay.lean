import LongTails.Proofs.LogisticNeighborCount
import LongTails.Proofs.LogisticNeighborScale
import LongTails.Proofs.LogisticNeighborRealization
import LongTails.Proofs.LogisticNeighborShort

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open Real SeparableLogisticExecution LongTails.Setups.SeparableLogisticLossGD

variable {p : Params}

lemma delay (hp : spec.valid p) {H L κ : ℝ} (hH : 0 < H) (hlog : L = log H)
    (hκ : κ = (p.R/p.γ)^2) (hL : 128 ≤ L) (hn : 512*L ≤ (p.n:ℝ)) (hnH : (p.n:ℝ) < H)
    (hk : 2^32*L ≤ κ) (hkH : κ ≤ H) (risk : p.ε * H^2 ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ I : Instance p, ∀ t ≤ ⌊κ*H/(2^64*sqrt L*exp (attenuation L κ))⌋₊,
      p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have ep : 0 < p.ε := hp.2.2.1
  have gp : 0 < p.γ := hp.2.2.2.2.1
  have rp : 0 < p.R := gp.trans_le hp.2.2.2.2.2
  have kp : 0 < κ := by linarith
  have lp : 0 < L := by linarith
  have h5 : 5 ≤ H := by linarith only [hL,hn,hnH]
  have eH : p.ε*H ≤ 1/5 := by
    nlinarith only [risk,mul_le_mul_of_nonneg_left h5 (mul_pos ep hH).le]
  obtain ⟨x0,xL,xd⟩ := attenuation_bounds hL hk
  by_cases small : η*p.R^2 ≤ H*sqrt L
  · have en : (p.n:ℝ)*p.ε ≤ 1/5 := by
      linarith only [eH,mul_le_mul_of_nonneg_right hnH.le ep.le]
    apply short hp hη en
    rw [← hκ]
    have ht := Nat.floor_le (show 0 ≤ κ*H/(2^64*sqrt L*exp (attenuation L κ)) by positivity)
    calc
      _ ≤ κ*H/(2^64*sqrt L*exp (attenuation L κ)) * (H*sqrt L) * p.ε := by gcongr
      _ = κ*(p.ε*H^2)/(2^64*exp (attenuation L κ)) := by field_simp
      _ ≤ κ*1/4096 := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left risk kp.le) (by positivity)
        (by linarith only [one_le_exp x0])
      _ = κ/4096 := by ring
  obtain ⟨d,C,copies,b,hh,hs,hb,hc,card,hm,blo,bhi,hd,hπ,smallB⟩ :=
    make_chain (n := (p.n:ℕ)) hH hlog hL hn hk hkH (lt_of_not_ge small)
  obtain ⟨J,⟨P⟩⟩ := reachable C blo bhi
  rw [← hh] at hb
  have threshold : p.ε < C.B/(100*C.h) := by
    have hr : 1 ≤ sqrt L := by simpa only [sqrt_one] using sqrt_le_sqrt (by linarith : 1 ≤ L)
    have hp' := C.h_pos
    rw [hb,lt_div_iff₀ (by positivity),lt_div_iff₀ hH]
    nlinarith only [mul_le_mul_of_nonneg_right eH hp'.le,
      mul_le_mul_of_nonneg_right hr hp'.le,hp']
  obtain ⟨I,fail⟩ := realize C copies b hc card hm blo bhi P hh (hs.trans (by rw [hκ])) rp gp threshold
  refine ⟨I,fun t ht => fail t (ht.trans ?_)⟩
  apply Nat.floor_le_of_le
  apply P.count.duration hH hL kp hs hb x0 xL hd hπ smallB
  rwa [hs]

lemma theorem_E1 (hp : spec.valid p)
    (hL : 128 ≤ log (1/sqrt p.ε)) (hn : 512*log (1/sqrt p.ε) ≤ (p.n:ℝ))
    (hnH : (p.n:ℝ) < 1/sqrt p.ε)
    (hk : 2^32*log (1/sqrt p.ε) ≤ (p.R/p.γ)^2) (hkH : (p.R/p.γ)^2 ≤ 1/sqrt p.ε)
    {η : ℝ} (hη : 0 < η) :
    let H := 1/sqrt p.ε
    let L := log H
    let κ := (p.R/p.γ)^2
    let X := 500*L*sqrt L/sqrt κ
    ∃ I : Instance p, ∀ t ≤ ⌊κ*H/(2^64*sqrt L*exp X)⌋₊,
      p.ε < loss I.val ((step I.val η)^[t] 0) := by
  have ep := hp.2.2.1
  have eq : p.ε*(1/sqrt p.ε)^2 = 1 := by rw [div_pow,one_pow,sq_sqrt ep.le]; field_simp
  obtain ⟨I,fail⟩ := delay hp (by positivity) rfl rfl hL hn hnH hk hkH eq.le hη
  refine ⟨I,fun t ht => ?_⟩
  exact lt_of_not_ge (fun hit => (fail t ht).not_ge (stopped_reaches I.val η le_rfl hit))

end LongTails.Proofs.LogisticNeighbor

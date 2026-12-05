import LongTails.Proofs.SeparableLogisticTripleRing

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticRingFiring
open LongTails.Proofs.SeparableLogisticRingPath (above)
open LongTails.Proofs.SeparableLogisticPairedPath
open LongTails.Proofs.SeparableLogisticPairedRing

namespace LongTails.Proofs.SeparableLogisticMixedRing

def mixG {r : ℕ} (m : ℕ) (q β b : ℝ) (k i : Fin r) : ℝ :=
  if (i : ℕ)=(k : ℕ) then 1 else if (i : ℕ)=m ∨ (k : ℕ)=m then -β
  else if (i : ℕ)/2=(k : ℕ)/2 then -q else -b

def mate (i : ℕ) : ℕ := if i%2=0 then i+1 else i-1

lemma mix_col {k : ℕ} {q β b : ℝ} (t : Fin (2*k+3) → ℝ) (i : Fin (2*k+3))
    (hi : (i : ℕ)<2*k+2) :
    ∑ j, t j*mixG (2*k+2) q β b j i = -b*(∑ j, t j)+t i*(1+b)
      +t ⟨mate i, by unfold mate; split_ifs <;> omega⟩*(b-q)+t ⟨2*k+2, by omega⟩*(b-β) := by
  have hp : mate i < 2*k+3 := by unfold mate; split_ifs <;> omega
  let pp : Fin (2*k+3) := ⟨mate i, hp⟩
  let la : Fin (2*k+3) := ⟨2*k+2, by omega⟩
  have e : ∀ j, mixG (2*k+2) q β b j i
      = -b+(if j=i then 1+b else 0)+(if j=pp then b-q else 0)+(if j=la then b-β else 0) := by
    intro j
    have h1 : j = i ↔ (j : ℕ) = i := Fin.ext_iff
    have h2 : j = pp ↔ (j : ℕ) = mate i := Fin.ext_iff
    have h3 : j = la ↔ (j : ℕ) = 2*k+2 := Fin.ext_iff
    unfold mixG
    simp only [h1, h2, h3]
    unfold mate
    split_ifs <;> first | ring1 | (exfalso; omega)
  simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.sum_mul]
  ring

lemma mix_last {k : ℕ} {q β b : ℝ} (t : Fin (2*k+3) → ℝ) (i : Fin (2*k+3))
    (hi : (i : ℕ)=2*k+2) :
    ∑ j, t j*mixG (2*k+2) q β b j i = -β*(∑ j, t j)+t i*(1+β) := by
  have e : ∀ j, mixG (2*k+2) q β b j i = -β+(if j=i then 1+β else 0) := by
    intro j
    have h1 : j = i ↔ (j : ℕ) = i := Fin.ext_iff
    unfold mixG
    simp only [h1]
    split_ifs <;> first | ring1 | (exfalso; omega)
  simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.sum_mul]
  ring

lemma split_sum {k : ℕ} (A C : ℝ) :
    ∑ j : Fin (2*k+3), (if (j : ℕ)=2*k+2 then A else C) = A+(2*(k : ℝ)+2)*C := by
  have e : ∀ j : Fin (2*k+3), (if (j : ℕ)=2*k+2 then A else C)
      = C+(if j=(⟨2*k+2, by omega⟩ : Fin (2*k+3)) then A-C else 0) := by
    intro j
    have h1 : j = (⟨2*k+2, by omega⟩ : Fin (2*k+3)) ↔ (j : ℕ) = 2*k+2 := Fin.ext_iff
    simp only [h1]
    split_ifs <;> ring1
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma mix_sum {k : ℕ} {q β b : ℝ} (i : Fin (2*k+3)) :
    ∑ j, mixG (2*k+2) q β b j i
      = if (i : ℕ)=2*k+2 then 1-(2*(k : ℝ)+2)*β else 1-q-β-2*(k : ℝ)*b := by
  have hc : ∑ _j : Fin (2*k+3), (1:ℝ) = 2*(k : ℝ)+3 := by simp
  have h1 : ∑ j, mixG (2*k+2) q β b j i = ∑ j, (fun _ => (1:ℝ)) j*mixG (2*k+2) q β b j i := by
    simp
  rw [h1]
  split_ifs with h
  · rw [mix_last _ i h, hc]; ring
  · rw [mix_col _ i (by omega), hc]; ring

lemma mix_base {k : ℕ} {q β b x τ ρ : ℝ} (i : Fin (2*k+3)) :
    ∑ j : Fin (2*k+3), (if (j : ℕ)=2*k+2 then ρ else τ)*(mixG (2*k+2) q β b j i-x)
      = if (i : ℕ)=2*k+2 then ρ*(1+β)-(β+x)*(ρ+(2*(k : ℝ)+2)*τ)
        else τ*(1+b)+τ*(b-q)+ρ*(b-β)-(b+x)*(ρ+(2*(k : ℝ)+2)*τ) := by
  have hs := split_sum (k := k) ρ τ
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  split_ifs with h
  · rw [mix_last _ i h, hs, ite_eq_left h]; ring
  · have hm : ¬ mate i = 2*k+2 := by unfold mate; split_ifs <;> omega
    rw [mix_col _ i (by omega), hs]
    simp only [h, hm, ite_false, ite_true]
    ring

lemma mix_linked {k : ℕ} {q β b s : ℝ} (hb : 0 ≤ b) (hbq : b ≤ q) (hq : q ≤ 1) (hbβ : b ≤ β)
    (hβ : β ≤ 1) (h1 : s ≤ 1-(2*(k : ℝ)+2)*β) (h2 : s ≤ 1-q-β-2*(k : ℝ)*b) (hs : 0 ≤ s) :
    Linked (mixG (r := 2*k+3) (2*k+2) q β b) b (1-s) where
  diag := fun i => by simp [mixG]
  symm := fun i j => by
    unfold mixG
    split_ifs <;> first | rfl | (exfalso; omega)
  low := fun i j h => by
    have h' : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    unfold mixG
    split_ifs <;> first | linarith | (exfalso; omega)
  bound := fun i j => by
    unfold mixG
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  sum := fun j => by
    have : ∑ i, mixG (2*k+2) q β b j i = ∑ i, mixG (2*k+2) q β b i j :=
      Finset.sum_congr rfl fun i _ => by
        unfold mixG
        split_ifs <;> first | rfl | (exfalso; omega)
    rw [this, mix_sum]
    split_ifs <;> linarith
  pos := hb
  cap := by linarith

lemma chained_mix {k : ℕ} {q β b : ℝ} {a d : ℕ} (hb0 : 0 ≤ b) (hbq : b ≤ q)
    (hq1 : q ≤ 1) (hbβ : b ≤ β) (ha : 0 < a) (hd : 0 < d) :
    ∀ n l (i : Fin (2*k+3)), ((i : ℕ)+1 = l ∨ (l = 0 ∧ (i : ℕ) = 2*k+2)) →
    l+n ≤ 2*k+2 → chained (mixG (2*k+2) q β b) i (tl (by omega : 0 < 2*k+3) q b a d l n)
  | 0, _, _, _, _ => trivial
  | n+1, l, i, hi, hl => by
    have hlr : l%(2*k+3) = l := Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, ?_, ?_, ?_, chained_mix hb0 hbq hq1 hbβ ha hd n (l+1)
      ⟨l%(2*k+3), Nat.mod_lt _ (by omega)⟩ (by left; simp [hlr]) (by omega)⟩
    · unfold mixG
      simp only [hlr]
      split_ifs <;> first | linarith | (exfalso; omega)
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · split_ifs <;> assumption

lemma mix_numbers {J x y e V β sp D : ℝ} (hJ : 1 ≤ J) (hx : 0 < x) (hP : 4000*(J+1)^2*x ≤ 1)
    (hy : y*(1-x) = (7/2*J^2+6*J+2)*x) (he0 : 0 ≤ e) (he : e ≤ x/4) (hV : V ≤ x/8)
    (hβ : β = (7*J+7)*x) (hsp : sp = 4*(x+(1+y)*(β+x))-5*β+10*J*x) (hD : D = x^2/8) :
    0 ≤ y ∧ (3*J+1)*x ≤ sp ∧ sp ≤ (3*J+1)*x+(J+1)*x/10 ∧
    x+((1+y+e)*(x+(1-2*J*β))+2*J*((5/4+e)*(x+sp))) ≤ 1 ∧
    2*(V+6*D)+((1-2*J*β)+2*J*sp) ≤
      x+((1+y-e)*(x+(1-2*J*β)-2*D)+2*J*((5/4-e)*(x+sp-2*D))) := by
  subst hβ hD
  have hJ0 : 0 ≤ J := by linarith only [hJ]
  have hJx0 : 0 ≤ J*x := by positivity
  have hJx : x ≤ J*x := by nlinarith only [hJ,hx]
  have hJ2x : J*x ≤ J^2*x := by nlinarith only [hJ,hJx0]
  have hPl : 4000*(J^2*x+2*(J*x)+x) ≤ 1 := by linarith only [hP]
  have hxs : x ≤ 1/16000 := by linarith only [hPl,hJx,hJ2x]
  have hy0 : 0 ≤ y := by
    have h : 0 ≤ y*(1-x) := by rw [hy]; positivity
    exact nonneg_of_mul_nonneg_left h (by linarith only [hxs])
  have hyh := mul_nonneg hy0 (by linarith only [hxs] : 0 ≤ 1/2-x)
  have hy2 : y ≤ 7/4000 := by linarith only [hyh,hy,hPl,hJx0,hx]
  have hyx : y*x ≤ 7/4000*x := mul_le_mul_of_nonneg_right hy2 hx.le
  have hz0 : 0 ≤ y*((7*J+8)*x) := by positivity
  have hz : y*((7*J+8)*x) ≤ 7/4000*((7*J+8)*x) :=
    mul_le_mul_of_nonneg_right hy2 (by positivity)
  have hspe : sp = (3*J+1)*x+4*(y*((7*J+8)*x)) := by rw [hsp]; ring
  have hsp1 : (3*J+1)*x ≤ sp := by linarith only [hspe,hz0]
  have hsp2 : sp ≤ (3*J+1)*x+(J+1)*x/10 := by linarith only [hspe,hz,hJx0,hx]
  have hx2 : x*x ≤ 1/16000*x := mul_le_mul_of_nonneg_right hxs hx.le
  have hJx2 : J*x*x ≤ J*x*(1/16000) := mul_le_mul_of_nonneg_left hxs hJx0
  obtain ⟨A,hA⟩ : ∃ A : ℝ, A = x+(1-2*J*((7*J+7)*x)) := ⟨_,rfl⟩
  obtain ⟨W,hW⟩ : ∃ W : ℝ, W = x+sp := ⟨_,rfl⟩
  have hAe : A = 1+x-14*(J^2*x)-14*(J*x) := by rw [hA]; ring
  have hA0 : 0 ≤ A-2*(x^2/8) := by nlinarith only [hAe,hPl,hx2,hx,hJx0]
  have hA1 : A ≤ 1 := by linarith only [hAe,hJx,hJ2x,hJx0]
  have hW0 : 0 ≤ W-2*(x^2/8) := by nlinarith only [hW,hsp1,hx2,hx,hJx0]
  have hWle : W ≤ (3*J+2)*x+(J+1)*x/10 := by linarith only [hW,hsp2]
  have hJW0 : 0 ≤ J*W := mul_nonneg hJ0 (by nlinarith only [hW0,sq_nonneg x])
  have hJW := mul_le_mul_of_nonneg_left hWle hJ0
  have hJWs : J*W ≤ 1/1000 := by nlinarith only [hJW,hPl,hJx0,hx,hJ2x]
  have heJW : e*(J*W) ≤ x/4*(J*W) := mul_le_mul_of_nonneg_right he hJW0
  have hxJW : x*(J*W) ≤ x*(1/1000) := mul_le_mul_of_nonneg_left hJWs hx.le
  have hyb : y ≤ (7/2*J^2+6*J+2)*x+7/4000*x := by linarith only [hy,hyx]
  refine ⟨hy0,hsp1,hsp2,?_,?_⟩
  · rw [← hA,← hW]
    have h1 := mul_nonneg (add_nonneg hy0 he0) (sub_nonneg.mpr hA1)
    nlinarith only [h1,hJW,heJW,hxJW,hyb,he,hAe,hJx,hJ2x,hx]
  · rw [show x+(1-2*J*((7*J+7)*x))-2*(x^2/8) = A-2*(x^2/8) by rw [hA],
      show x+sp-2*(x^2/8) = W-2*(x^2/8) by rw [hW]]
    have h1 := mul_nonneg hy0 hA0
    have h2 := mul_nonneg he0 (by linarith only [hA1,sq_nonneg x] : 0 ≤ 1-(A-2*(x^2/8)))
    have h3 := mul_nonneg (by linarith only [he,hxs] : 0 ≤ 1/4-e) (mul_nonneg hJ0 hW0)
    nlinarith only [h1,h2,h3,hA,hW,hV,he,hx2,hJx2,hJx,hx]

set_option maxHeartbeats 3200000 in
lemma mixed {p : Params} {k : ℕ} (hn : 2*k+3+1=(p.n : ℕ))
    {g c Λ : ℝ} (hg : 0 < g) (hcg : c*g^2 = 1) (hc : 4000*((k : ℝ)+2)^2 ≤ c)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hΛ : Λ = Real.log (1/(2*(p.n : ℝ)*p.ε)))
    (a d M : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hga : 2*((k : ℝ)+1)*((2*(a : ℝ)+1)*(52*((k : ℝ)+1)/c)) ≤ Λ/24-Real.log (256*c^2))
    (hgd : 2*((k : ℝ)+1)*((2*(d : ℝ)+1)*Real.log c) ≤ Λ/24-Real.log (256*c^2))
    (hM : (2*(2*(k : ℝ)+3)+2)*c ≤ M)
    (hUM : 25*(M : ℝ)*Real.log (1024*M*(2^(2*k+2)*(a : ℝ)^(k+1)*(d : ℝ)^(k+1)+1)) ≤ Λ/2)
    (hT : 2^(2*k+2)*(a : ℝ)^(k+1)*(d : ℝ)^(k+1)+4 ≤ Real.exp (Λ/24)) (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ i ≤ a^(k+1)*d^(k+1),
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[i] 0) := by
  obtain ⟨J,hJd⟩ : ∃ J : ℝ, J = (k : ℝ)+1 := ⟨_,rfl⟩
  have hk : (k : ℝ) = J-1 := by rw [hJd]; ring
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hJ : 1 ≤ J := by linarith only [hk,hk0]
  have hJ0 : 0 ≤ J := by linarith only [hJ]
  rw [← hJd] at hga hgd
  have hx : 0 < g^2 := by positivity
  have hc0 : 0 < c := by nlinarith only [hc,hk0]
  have hc16 : 16000 ≤ c := by nlinarith only [hc,hk0]
  have hxc : g^2 = 1/c := by rw [eq_div_iff hc0.ne']; linarith only [hcg]
  have hP : 4000*(J+1)^2*g^2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hc hx.le
    rw [hcg,hk] at this
    linarith only [this]
  have hJx0 : 0 ≤ J*g^2 := by positivity
  have hJx : g^2 ≤ J*g^2 := by nlinarith only [hJ,hx]
  have hJ2x : J*g^2 ≤ J^2*g^2 := by nlinarith only [hJ,hJx0]
  have hPl : 4000*(J^2*g^2+2*(J*g^2)+g^2) ≤ 1 := by linarith only [hP]
  have hxs : g^2 ≤ 1/16000 := by linarith only [hPl,hJx,hJ2x]
  have hx2 : g^2*g^2 ≤ 1/16000*g^2 := mul_le_mul_of_nonneg_right hxs hx.le
  obtain ⟨Q,hQd⟩ : ∃ Q : ℝ, Q = Real.exp (Λ/24) := ⟨_,rfl⟩
  rw [← hQd] at hT
  have hQpos : 0 < Q := by rw [hQd]; exact Real.exp_pos _
  have hlogc : 0 < Real.log c := Real.log_pos (by linarith only [hc16])
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hE2 : 0 < Λ/24-Real.log (256*c^2) := by
    have : 0 < 2*J*((2*(d : ℝ)+1)*Real.log c) := by positivity
    linarith only [this,hgd]
  have hQc : 256*c^2 ≤ Q := by
    have h1 : Real.exp (Real.log (256*c^2)) ≤ Real.exp (Λ/24) :=
      Real.exp_le_exp.mpr (by linarith only [hE2])
    rwa [Real.exp_log (by positivity),← hQd] at h1
  have hcc : 16000*c ≤ c^2 := by nlinarith only [hc16]
  have hQ1 : 1 ≤ Q := by nlinarith only [hQc,hcc,hc16]
  have hQ2 : 8*c ≤ Q^2 := by nlinarith only [hQc,hcc,hc16,hQ1]
  have hΛ0 : 0 < Λ := by
    have : 0 ≤ Real.log (256*c^2) := Real.log_nonneg (by nlinarith only [hcc,hc16])
    linarith only [hE2,this]
  obtain ⟨D,hDd⟩ : ∃ D : ℝ, D = (g^2)^2/8 := ⟨_,rfl⟩
  obtain ⟨V,hVd⟩ : ∃ V : ℝ, V = 1/Q^2 := ⟨_,rfl⟩
  obtain ⟨e,hed⟩ : ∃ e : ℝ, e = 2*D/(J*g^2) := ⟨_,rfl⟩
  have hee : e = g^2/4/J := by rw [hed,hDd]; field_simp; ring
  have he0 : 0 ≤ e := by rw [hee]; positivity
  have he : e ≤ g^2/4 := by rw [hee]; exact div_le_self (by positivity) hJ
  have hV : V ≤ g^2/8 := by
    rw [hVd,hxc,div_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hQ2])
  have hDpos : 0 < D := by rw [hDd]; positivity
  have hD1 : D ≤ g^2/128000 := by rw [hDd]; nlinarith only [hx2]
  obtain ⟨y,hyd⟩ : ∃ y : ℝ, y = (7/2*J^2+6*J+2)*g^2/(1-g^2) := ⟨_,rfl⟩
  have hy : y*(1-g^2) = (7/2*J^2+6*J+2)*g^2 := by
    rw [hyd]; exact div_mul_cancel₀ _ (by linarith only [hxs])
  obtain ⟨β,hβd⟩ : ∃ β : ℝ, β = (7*J+7)*g^2 := ⟨_,rfl⟩
  obtain ⟨sp,hspd⟩ : ∃ sp : ℝ, sp = 4*(g^2+(1+y)*(β+g^2))-5*β+10*J*g^2 := ⟨_,rfl⟩
  obtain ⟨hy0,hsp1,hsp2,hfitN,hbigN⟩ := mix_numbers hJ hx hP hy he0 he hV hβd hspd hDd
  obtain ⟨q,hqd⟩ : ∃ q : ℝ, q = 1-sp-β-2*(k : ℝ)*g^2 := ⟨_,rfl⟩
  have hβ0 : g^2 ≤ β := by rw [hβd]; linarith only [hJx,hx]
  have hβ1 : β ≤ 7/4000 := by rw [hβd]; linarith only [hPl,hJx0,hx,hJ2x]
  have hJβ : J*β ≤ 7/4000 := by rw [hβd]; linarith only [hPl,hJx0,hx,hJ2x]
  have hJβ0 : 0 ≤ J*β := mul_nonneg hJ0 (by linarith only [hβ0,hx])
  have hsp3 : sp ≤ 5/4000 := by linarith only [hsp2,hPl,hJx0,hx,hJ2x]
  have h1q : 1-q ≤ 13*(J+1)*g^2 := by
    rw [hqd,hβd,hk]; linarith only [hsp2,hJx0,hx]
  have hq0 : 1/2 ≤ q := by linarith only [h1q,hPl,hJx0,hx,hJ2x]
  have hq2 : q ≤ 1-2*g^2 := by rw [hqd,hk]; linarith only [hsp1,hβ0,hJx,hx]
  have hq' : 0 < q := by linarith only [hq0]
  have hlogq : -(52*J/c) ≤ Real.log q := by
    have h1 := Real.one_sub_inv_le_log_of_pos hq'
    have h2 : q⁻¹ ≤ 1+2*(1-q) := by
      rw [inv_le_iff_one_le_mul₀ hq']
      nlinarith only [mul_nonneg (by linarith only [hq2,hx] : 0 ≤ 1-q)
        (by linarith only [hq0] : 0 ≤ 2*q-1)]
    have h3 : 52*J/c = 52*(J*g^2) := by rw [hxc]; ring
    linarith only [h1,h2,h3,h1q,hJx]
  have hsrow : sp = 1-q-β-2*(k : ℝ)*g^2 := by rw [hqd]; ring
  have hL : Linked (mixG (r := 2*k+3) (2*k+2) q β (g^2)) (g^2) (1-3*J*g^2) :=
    mix_linked hx.le (by linarith only [hq0,hxs]) (by linarith only [hq2,hx]) hβ0
      (by linarith only [hβ1])
      (by rw [hk]; linarith only [hJβ,hPl,hJx0,hx,hJ2x])
      (by rw [← hsrow]; linarith only [hsp1,hx]) (by positivity)
  have hrpos : 0 < 2*k+3 := by omega
  let i0 : Fin (2*k+3) := ⟨2*k+2, by omega⟩
  have hv0 : (i0 : ℕ) = 2*k+2 := rfl
  let t := tl hrpos q (g^2) a d 0 (2*(k+1))
  have hch : chained (mixG (2*k+2) q β (g^2)) i0 t :=
    chained_mix hx.le (by linarith only [hq0,hxs]) (by linarith only [hq2,hx]) hβ0 ha hd
      (2*(k+1)) 0 i0 (Or.inr ⟨rfl,rfl⟩) (by omega)
  have hnod : (i0 :: rows t).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_,rows_tl_nodup hrpos q (g^2) a d _ 0 (by omega)⟩
    have := rows_tl_lt hrpos q (g^2) a d _ 0 i0 (by omega) h
    omega
  have hsz : size t = a^(k+1)*d^(k+1) := by
    change size (tl hrpos q (g^2) a d 0 (2*(k+1))) = _
    rw [size_tl,mul_pow]
  have hgain : gain t = (q^(2*a+1)*(g^2)^(2*d+1))^(k+1) := gain_tl hrpos q (g^2) a d (k+1) 0
  have hlen3 : t.length = 2*k+2 := by
    change (tl hrpos q (g^2) a d 0 (2*(k+1))).length = _
    rw [tl_length]; ring
  let l := nest i0 t
  obtain ⟨T,hTd⟩ : ∃ T : ℝ, T = 2^(2*k+2)*(a : ℝ)^(k+1)*(d : ℝ)^(k+1) := ⟨_,rfl⟩
  rw [← hTd] at hT hUM
  have hlen4 : (l.length : ℝ) ≤ T := by
    refine le_trans (Nat.cast_le.mpr (nest_length_le i0 t hch)) (le_of_eq ?_)
    rw [hlen3,hsz,hTd]; push_cast; ring
  have hsize : size t ≤ l.length := size_le i0 t
  have hgainpos : 0 < gain t := by rw [hgain]; positivity
  have hlogb : Real.log (g^2) = -Real.log c := by rw [hxc,one_div,Real.log_inv]
  have hloggain : -(Λ/24-Real.log (256*c^2)) ≤ Real.log (gain t) := by
    have e1 : Real.log (q^(2*a+1)) = ((2*a+1 : ℕ) : ℝ)*Real.log q := Real.log_pow _ _
    have e2 : Real.log ((g^2)^(2*d+1)) = ((2*d+1 : ℕ) : ℝ)*Real.log (g^2) := Real.log_pow _ _
    have e3 : Real.log ((q^(2*a+1)*(g^2)^(2*d+1))^(k+1))
        = ((k+1 : ℕ) : ℝ)*Real.log (q^(2*a+1)*(g^2)^(2*d+1)) := Real.log_pow _ _
    have e4 : Real.log (q^(2*a+1)*(g^2)^(2*d+1))
        = Real.log (q^(2*a+1))+Real.log ((g^2)^(2*d+1)) :=
      Real.log_mul (by positivity) (by positivity)
    rw [hgain,e3,e4,e1,e2,hlogb]
    push_cast
    rw [← hJd]
    have hy' : 0 ≤ J*(2*(a : ℝ)+1) := by positivity
    have k2 := mul_le_mul_of_nonneg_left hlogq hy'
    nlinarith only [k2,hga,hgd]
  have hgQ : 256*c^2 ≤ gain t*Q := by
    have h1 : Real.log (256*c^2) ≤ Real.log (gain t*Q) := by
      rw [Real.log_mul hgainpos.ne' hQpos.ne',hQd,Real.log_exp]
      linarith only [hloggain]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
  have hcx2 : c^2*(g^2)^2 = 1 := by rw [← mul_pow,hcg,one_pow]
  have hab : above (mixG (2*k+2) q β (g^2)) (16/Q) l (fun j => if j=i0 then D/2 else 0) := by
    have hz (j : Fin (2*k+3)) : 0 ≤ (fun j : Fin (2*k+3) => if j=i0 then D/2 else 0) j := by
      dsimp only; split <;> positivity
    refine LongTails.Proofs.SeparableLogisticRingPath.above_mono _ ?_ _ _
      (nest_above hL i0 t hnod hch _ hz)
    simp only [ite_true]
    rw [div_le_iff₀ hQpos]
    have e' : gain t*(D/2)*Q = gain t*Q*(g^2)^2/16 := by rw [hDd]; ring
    rw [e']
    have := mul_le_mul_of_nonneg_right hgQ (by positivity : 0 ≤ (g^2)^2)
    rw [mul_assoc,hcx2] at this
    linarith only [this]
  have hnp : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hexpΛ : Real.exp Λ = 1/(2*(p.n : ℝ)*p.ε) := by
    rw [hΛ,Real.exp_log]
    positivity
  have hw : (p.n : ℝ)*p.ε = 1/(2*Real.exp Λ) := by
    rw [hexpΛ]; field_simp
  have hQ12 : Q^12 = Real.exp (Λ/2) := by
    rw [hQd,← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hacc : (p.n : ℝ)*p.ε*Q^12 < 1 := by
    rw [hw,hQ12,div_mul_eq_mul_div,one_mul,div_lt_one (by positivity)]
    have : Real.exp (Λ/2) ≤ Real.exp Λ := Real.exp_le_exp.mpr (by linarith only [hΛ0])
    linarith only [this,Real.exp_pos Λ]
  have e2k : 2*(k : ℝ)+2 = 2*J := by rw [hk]; ring
  have hsumF (F : ℝ → ℝ → ℝ) : ∑ i : Fin (2*k+3), F (if (i : ℕ)=2*k+2 then 1+y else 5/4) (if (i : ℕ)=2*k+2 then 1-(2*(k : ℝ)+2)*β else sp)
      = F (1+y) (1-(2*(k : ℝ)+2)*β)+(2*(k : ℝ)+2)*F (5/4) sp := by
    rw [← split_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  have hs (i : Fin (2*k+3)) : ∑ j, mixG (2*k+2) q β (g^2) j i = (if (i : ℕ)=2*k+2 then 1-(2*(k : ℝ)+2)*β else sp) := by
    rw [mix_sum,← hsrow]
  have hbase (i : Fin (2*k+3)) :
      ∑ j : Fin (2*k+3), (if (j : ℕ)=2*k+2 then 1+y else 5/4)*(mixG (2*k+2) q β (g^2) j i-g^2)
        = g^2+(if (i : ℕ)=2*k+2 then 1-(2*(k : ℝ)+2)*β else sp) := by
    rw [mix_base]
    split_ifs
    · rw [hβd,hk]; linear_combination hy
    · rw [hqd,hspd,hk]; ring
  have hfit : g^2+∑ i : Fin (2*k+3), ((if (i : ℕ)=2*k+2 then 1+y else 5/4)+2*D/(J*g^2))*(g^2+(if (i : ℕ)=2*k+2 then 1-(2*(k : ℝ)+2)*β else sp)) ≤ 1 := by
    rw [← hed,show (∑ i : Fin (2*k+3), ((if (i : ℕ)=2*k+2 then 1+y else 5/4)+e)*(g^2+(if (i : ℕ)=2*k+2 then 1-(2*(k : ℝ)+2)*β else sp))) = _ from
      hsumF (fun t s => (t+e)*(g^2+s)),e2k]
    linarith only [hfitN]
  have hbig : 2*(V+6*D)+∑ i : Fin (2*k+3), (if (i : ℕ)=2*k+2 then 1-(2*(k : ℝ)+2)*β else sp)
      ≤ g^2+∑ i : Fin (2*k+3), ((if (i : ℕ)=2*k+2 then 1+y else 5/4)-2*D/(J*g^2))*(g^2+(if (i : ℕ)=2*k+2 then 1-(2*(k : ℝ)+2)*β else sp)-2*D) := by
    rw [← hed,show (∑ i : Fin (2*k+3), ((if (i : ℕ)=2*k+2 then 1+y else 5/4)-e)*(g^2+(if (i : ℕ)=2*k+2 then 1-(2*(k : ℝ)+2)*β else sp)-2*D)) = _ from
      hsumF (fun t s => (t-e)*(g^2+s-2*D)),
      show (∑ i : Fin (2*k+3), (if (i : ℕ)=2*k+2 then 1-(2*(k : ℝ)+2)*β else sp)) = _ from hsumF (fun _ s => s),e2k]
    linarith only [hbigN]
  have hhot (hlarge : Q^8 ≤ B) : ∃ I : Instance p, ∀ j ≤ l.length,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
    refine SeparableLogisticRingBudget.hot_list (N := 1) hn (by omega) le_rfl i0 l hL hab hg
      (by push_cast; rw [hk]; linarith only [hJx,hx]) ?_
      (by linarith only [hD1,hxs]) hDpos hγ hR hε h0
      (by nlinarith only [hQc,hcc,hc16])
      (by push_cast; rw [hk]; nlinarith only [hQc,hcc,hc,hk,hJ])
      (by
        have := mul_le_mul_of_nonneg_right hQc hx.le
        rw [show 256*c^2*g^2 = 256*c*(c*g^2) by ring,hcg] at this
        linarith only [this,hc16])
      (by
        have := mul_le_mul_of_nonneg_right hQc (by positivity : 0 ≤ (g^2)^2)
        rw [mul_assoc,hcx2] at this
        rw [hDd]; linarith only [this])
      (by linarith only [hlen4,hT]) hacc B hlarge
    intro u v w hu ho hv hwp hw
    obtain ⟨t',d',h1,h2,h3,h4,h5,h6,h7⟩ :=
      LongTails.Proofs.SeparableLogisticRingHelper.weighted_helper (ρ := J*g^2) (V := V) hL
        (by linarith only [hJx,hx]) (by linarith only [hD1,hJx,hx]) (by linarith only [hxs])
        (fun i j _ => by
          unfold mixG
          split_ifs <;> linarith only [hq2,hβ1,hxs])
        (fun i : Fin (2*k+3) => (if (i : ℕ)=2*k+2 then 1-(2*(k : ℝ)+2)*β else sp)) (fun i : Fin (2*k+3) => (if (i : ℕ)=2*k+2 then 1+y else 5/4)) hs
        (fun i => by
          split_ifs
          · rw [e2k]; linarith only [hJβ0]
          · linarith only [hsp3])
        (by positivity)
        (fun i => by
          simp only [Fintype.card_fin]; push_cast; split_ifs
          · rw [e2k,hk]; linarith only [hJβ,hPl,hJx0,hx,hJ2x]
          · rw [hk]; linarith only [hsp1])
        u v w hu ho hv hwp hw
        (fun i => by
          split_ifs
          · rw [e2k]; linarith only [hJβ,hD1,hxs]
          · linarith only [hsp1,hD1,hJx0,hx])
        hbase
        (fun i => by
          rw [← hed]; split_ifs
          · linarith only [he,hxs,hy0]
          · linarith only [he,hxs])
        hfit hbig
    rw [hVd] at h5
    exact ⟨t',d',h1,h2,by simpa using h3,by simpa using h4,by simpa using h5,
      by simpa using h6,h7⟩
  have hkx : (2*(k : ℝ)+3)*g^2 ≤ 1/2000 := by rw [hk]; linarith only [hPl,hJx0,hx,hJ2x]
  have hkx0 : 0 ≤ (k : ℝ)*g^2 := by positivity
  have hC := LongTails.Proofs.SeparableLogisticTripleRing.tripG_coupled (j := k)
    (t := (1-(4*(2*(k : ℝ)+3)-3)*g^2)/2) (q := 1-(4*(2*(k : ℝ)+3)-2)*g^2) (b := g^2)
    (s := 3*((2*k+3 : ℕ) : ℝ)*g^2) hx.le (by linarith only [hkx,hxs,hx]) (by linarith only [hkx0,hx])
    (by linarith only [hkx,hxs,hx]) (by linarith only [hkx0,hx]) (by push_cast; ring)
    (by push_cast; ring) (by positivity)
  obtain ⟨I,hI⟩ := core_mod (N := 1) hn (by omega) le_rfl hg hcg
    (by push_cast; nlinarith only [hc,hk0]) hγ hR hε h0 hΛ hC l.length
    (by
      have : Real.log (2048*c) ≤ Real.log (256*c^2) :=
        Real.log_le_log (by positivity) (by nlinarith only [hc16])
      linarith only [this,hE2])
    M (by push_cast; exact hM) T hlen4 hUM (by rw [← hQd]; exact hT) B hB
    (fun hlarge => hhot (by rw [hQd]; exact hlarge))
  exact ⟨I,fun i hi => hI i (by rw [hsz] at hsize; exact hi.trans hsize)⟩

noncomputable def mixedCount (p : Params) (k : ℕ) : ℕ :=
  let c := (p.R/p.γ)^2
  let J := (k : ℝ)+1
  let Λ := Real.log (1/(2*(p.n : ℝ)*p.ε))
  let E := Λ/24-Real.log (256*c^2)
  let M := ⌈(4*J+4)*c⌉₊
  let a := ⌊c*E/(312*J^2)⌋₊
  let d := ⌊E/(6*J*Real.log c)⌋₊
  if 2*k+4 = (p.n : ℕ) ∧ 4000*(J+1)^2 ≤ c ∧
      50*(M : ℝ)*Real.log (1024*M*(2^(2*k+2)*(a : ℝ)^(k+1)*(d : ℝ)^(k+1)+1)) ≤ Λ then
    a^(k+1)*d^(k+1)
  else 0

lemma mixed_at {p : Params} (P : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε)
    (he : p.ε < Real.log 2) (η : ℝ) (hη : 0 < η) (k t : ℕ) (ht : t ≤ mixedCount p k) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hzero (h : t=0) : ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) :=
    ⟨P,by simpa only [h,Function.iterate_zero_apply,loss_zero] using he⟩
  by_cases ht0 : t=0
  · exact hzero ht0
  obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P hγ
  let g := p.γ/p.R
  let c := (p.R/p.γ)^2
  let J := (k : ℝ)+1
  let Λ := Real.log (1/(2*(p.n : ℝ)*p.ε))
  let E := Λ/24-Real.log (256*c^2)
  let M := ⌈(4*J+4)*c⌉₊
  let a := ⌊c*E/(312*J^2)⌋₊
  let d := ⌊E/(6*J*Real.log c)⌋₊
  change t ≤ if 2*k+4 = (p.n : ℕ) ∧ 4000*(J+1)^2 ≤ c ∧
      50*(M : ℝ)*Real.log (1024*M*(2^(2*k+2)*(a : ℝ)^(k+1)*(d : ℝ)^(k+1)+1)) ≤ Λ then
    a^(k+1)*d^(k+1) else 0 at ht
  split at ht
  next hh =>
    obtain ⟨hn4,hc,hcond⟩ := hh
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have hJ1 : 1 ≤ J := by dsimp only [J]; linarith only [hk0]
    have hg : 0 < g := by dsimp only [g]; positivity
    have hcg : c*g^2 = 1 := by dsimp only [c,g]; field_simp
    have hc16 : 16000 ≤ c := by nlinarith only [hc,hJ1]
    have hc0 : 0 < c := by linarith only [hc16]
    have hlogc : 0 < Real.log c := Real.log_pos (by linarith only [hc16])
    have hapos : 0 < a := by
      by_contra! h
      have : a=0 := by omega
      rw [this,zero_pow (by omega)] at ht; simp at ht; omega
    have hdpos : 0 < d := by
      by_contra! h
      have : d=0 := by omega
      rw [this,zero_pow (by omega)] at ht; simp at ht; omega
    have ha1 : (a : ℝ) ≤ c*E/(312*J^2) :=
      Nat.floor_le (le_trans zero_le_one (Nat.floor_pos.mp hapos))
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast hapos
    have hd1 : (d : ℝ) ≤ E/(6*J*Real.log c) :=
      Nat.floor_le (le_trans zero_le_one (Nat.floor_pos.mp hdpos))
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hdpos
    have hga : 2*J*((2*(a : ℝ)+1)*(52*J/c)) ≤ E := by
      have h1 : (2*(a : ℝ)+1)*(52*J/c) ≤ 3*a*(52*J/c) :=
        mul_le_mul_of_nonneg_right (by linarith only [ha']) (by positivity)
      have h3 : 2*J*(3*(a : ℝ)*(52*J/c)) = a*(312*J^2/c) := by ring
      have h4 : (a : ℝ)*(312*J^2/c) ≤ E := by
        have := mul_le_mul_of_nonneg_right ha1 (by positivity : 0 ≤ 312*J^2/c)
        have e' : c*E/(312*J^2)*(312*J^2/c) = E := by field_simp
        exact this.trans_eq e'
      have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*J)
      linarith only [h3,h4,h5]
    have hgd : 2*J*((2*(d : ℝ)+1)*Real.log c) ≤ E := by
      have h1 : (2*(d : ℝ)+1)*Real.log c ≤ 3*d*Real.log c :=
        mul_le_mul_of_nonneg_right (by linarith only [hd']) hlogc.le
      have h3 : 2*J*(3*(d : ℝ)*Real.log c) = d*(6*J*Real.log c) := by ring
      have h4 : (d : ℝ)*(6*J*Real.log c) ≤ E := by
        have := mul_le_mul_of_nonneg_right hd1 (by positivity : 0 ≤ 6*J*Real.log c)
        have e' : E/(6*J*Real.log c)*(6*J*Real.log c) = E := by field_simp
        exact this.trans_eq e'
      have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*J)
      linarith only [h3,h4,h5]
    have hM : (4*J+4)*c ≤ M := Nat.le_ceil _
    have hMr : (1:ℝ) ≤ M := by nlinarith only [hM,hc16,hJ1]
    let T : ℝ := 2^(2*k+2)*(a : ℝ)^(k+1)*(d : ℝ)^(k+1)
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
    let B := η*p.R^2/(p.n : ℝ)
    have hnp : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
    have hBp : 0 < B := by dsimp only [B]; positivity
    have hη' : B*(p.n : ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    have e1 : (k : ℝ)+2 = J+1 := by dsimp only [J]; ring
    have e2 : 2*(2*(k : ℝ)+3)+2 = 4*J+4 := by dsimp only [J]; ring
    obtain ⟨I,hI⟩ := mixed (k := k) (by omega) hg hcg (by rw [e1]; exact hc)
      (by dsimp only [g]; field_simp) hR hε he (Λ := Λ) rfl a d M hapos hdpos
      hga hgd (by rw [e2]; exact hM)
      (by linarith only [hML]) hT B hBp
    exact ⟨I,by simpa only [hη'] using hI t ht⟩
  next _ => exact hzero (by omega)

end LongTails.Proofs.SeparableLogisticMixedRing

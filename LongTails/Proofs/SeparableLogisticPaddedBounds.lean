import LongTails.Proofs.SeparableLogisticPaddedExecution
import LongTails.Proofs.SeparableLogisticPlanarBudget
import LongTails.Proofs.SeparableLogisticFiniteBudget

namespace LongTails.Proofs.SeparableLogisticPaddedBounds

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticInstances
open scoped RealInnerProductSpace

noncomputable def active (p : Params) (d : ℕ+) : Params :=
  ⟨d,2*p.ε,p.γ/Real.sqrt (1-(p.γ/p.R)^2),p.R⟩

lemma inhabited (p : Params) (hn : 2 ≤ (p.n:ℕ)) (hγ : 0 < p.γ) (hR : p.γ ≤ p.R) :
    Nonempty (Instance p) := by
  let u := base (0 : Fin p.n)
  let v := fun i : Fin p.n => (if i=0 then p.R else p.γ) • u
  let D : Data p := ⟨v,fun _ => true⟩
  let j : Fin p.n := ⟨1,by omega⟩
  have hj : j≠0 := by intro h; have := congrArg Fin.val h; simp [j] at this
  have hu : ‖u‖=1 := by simp [u,base]
  have hs : ⟪u,u⟫=1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have hv (i : Fin p.n) : signed D i=v i := rfl
  refine ⟨⟨D,margin_of_barycenter D u (fun _ : Unit => j) (fun _ => 1) hγ.le hu ?_
    (by intro; norm_num) (by simp) ?_,radius_of_witness D ?_ 0 ?_⟩⟩
  · intro i; rw [hv]; unfold v; rw [real_inner_smul_right,hs,mul_one]
    split <;> first | exact hR | exact le_rfl
  · simp [hv,v,hj]
  · intro i; change ‖v i‖ ≤ p.R
    dsimp only [v]; split <;> simp [norm_smul,hu,abs_of_pos hγ,abs_of_pos (hγ.trans_le hR),hR]
  · change p.R ≤ ‖v 0‖; simp [v,norm_smul,hu,abs_of_pos (hγ.trans_le hR)]

lemma packing {d n : ℕ} (hd : 0 < d) (hn : d<n) :
    ∃ k r : ℕ,0 < k ∧ 0 < r ∧ d*k+r=n ∧ n ≤ 2*(d*k) := by
  let k := (n-1)/d
  let r := (n-1)%d+1
  have he := Nat.mod_add_div (n-1) d
  have hr := Nat.mod_lt (n-1) hd
  have hk : 0 < k := Nat.div_pos (by omega) hd
  have hdk : d ≤ d*k := by simpa using Nat.mul_le_mul_left d (show 1≤k by omega)
  refine ⟨k,r,hk,by dsimp [r]; omega,?_,?_⟩
  · dsimp [k,r]; omega
  · change n ≤ 2*(d*((n-1)/d)); dsimp [k] at hdk; omega

lemma realize {p : Params} (d : ℕ+) (hd : 2 ≤ (d:ℕ)) (hn : (d:ℕ)<p.n)
    (hR : 0 < p.R) (hγ : 0 < p.γ) (hg : p.γ/p.R ≤ 1/2) (hε : 0 < p.ε)
    (η : ℝ) (hη : 0 < η) (t : ℕ)
    (hard : ∀ _P : Instance (active p d),∀ α : ℝ,0<α →
      ∃ D : Instance (active p d),(active p d).ε <
        loss D.val ((stoppedStep D.val α)^[t] 0)) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let g := p.γ/p.R
  let a := Real.sqrt (1-g^2)
  let q := active p d
  have hgp : 0<g := div_pos hγ hR
  have hg' : g^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hgp.le hg 2
  have ha : 0<a := Real.sqrt_pos.mpr (by nlinarith only [hg'])
  have has : a^2=1-g^2 := Real.sq_sqrt (by nlinarith only [hg'])
  have hga : g ≤ a := by nlinarith only [has,hg',ha,hgp]
  have hγq : 0<q.γ := div_pos hγ ha
  have h₂ : g*p.R=p.γ := div_mul_cancel₀ _ hR.ne'
  have h₁ : a*q.γ=p.γ := by change a*(p.γ/a)=_; field_simp
  have hRq : q.γ ≤ q.R := by
    change p.γ/a ≤ p.R; rw [div_le_iff₀ ha]
    nlinarith only [mul_le_mul_of_nonneg_right hga hR.le,h₂]
  obtain ⟨P⟩ := inhabited q hd hγq hRq
  obtain ⟨k,r,hk,hr,hcard,hhalf⟩ := packing d.pos hn
  have hdq : (q.n:ℕ)=(d:ℕ) := rfl
  let f : Fin q.n × Fin k ⊕ Fin r ≃ Fin p.n := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hdq,hcard])
  let e : Fin q.n ↪ Fin p.n := Fin.castLEEmb hn.le
  let b : Fin p.n := ⟨d,hn⟩
  have hb (i : Fin q.n) : e i ≠ b := by
    intro he; have hh := congrArg Fin.val he
    exact (Nat.ne_of_lt i.isLt) hh
  let μ := (k:ℝ)*(q.n:ℝ)/(p.n:ℝ)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  obtain ⟨D,hD⟩ := hard P (η*μ) (mul_pos hη hμ)
  have hμ' : 1/2 ≤ μ := by
    dsimp only [μ]; rw [le_div_iff₀ (by exact_mod_cast p.n.pos : 0 < (p.n:ℝ))]
    have h' : (p.n:ℝ) ≤ 2*((q.n:ℝ)*k) := by exact_mod_cast hhalf
    linarith
  apply SeparableLogisticPaddedExecution.lift D e b hb f hk hr ha hgp hγq hR (by linarith only [has])
    h₁ h₂ rfl η t _ hD
  change p.ε ≤ μ*(2*p.ε)
  nlinarith only [mul_le_mul_of_nonneg_right hμ' hε.le]

lemma profile {p : Params} (d : ℕ+) (hR : 0 < p.R) (hγ : 0 < p.γ) (hg : p.γ/p.R ≤ 1/2) :
    0 < (active p d).γ ∧ ((active p d).R/(active p d).γ)^2=(p.R/p.γ)^2-1 := by
  let g := p.γ/p.R
  have hgp : 0<g := div_pos hγ hR
  have hsq : g^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hgp.le hg 2
  have hx : 0 < 1-g^2 := by nlinarith only [hsq]
  refine ⟨div_pos hγ (Real.sqrt_pos.mpr hx),?_⟩
  change (p.R/(p.γ/Real.sqrt (1-g^2)))^2=_
  rw [div_div_eq_mul_div,div_pow,mul_pow,Real.sq_sqrt hx.le,div_pow]
  field_simp

lemma planar {p : Params} (hn : 2<(p.n:ℕ)) (hR : 0 < p.R) (hγ : 0 < p.γ)
    (hg : p.γ/p.R ≤ 1/2) (hε : 0 < p.ε) (he : p.ε ≤ 1/8)
    (η : ℝ) (hη : 0 < η) (j : ℕ)
    (hj : j ≤ ⌊(p.R/p.γ)^2*(1+Real.log (min ((p.R/p.γ)^2) (1/p.ε)))/2^40⌋₊) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let c := (p.R/p.γ)^2
  let q := active p 2
  obtain ⟨hγq,hc'⟩ := profile (p:=p) 2 hR hγ hg
  change (q.R/q.γ)^2=c-1 at hc'
  have hc : 4 ≤ c := by
    have hg' := (div_le_iff₀ hR).mp hg
    have hratio : 2 ≤ p.R/p.γ := (le_div_iff₀ hγ).mpr (by linarith only [hg'])
    change 4 ≤ (p.R/p.γ)^2; nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hratio 2]
  have hδ : 1/4 ≤ Real.log 2-q.ε := by change 1/4 ≤ Real.log 2-2*p.ε; linarith [Real.log_two_gt_d9]
  have hlog : 1+Real.log (min c (1/p.ε)) ≤ 4*(1+Real.log (min (c-1) (1/q.ε))) := by
    have hm : min c (1/p.ε) ≤ 2*(min (c-1) (1/q.ε)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
      apply le_min
      · exact (min_le_left _ _).trans (by linarith only [hc])
      · apply (min_le_right _ _).trans_eq
        change 1/p.ε=2*(1/(2*p.ε)); field_simp
    have hpos : 0 < min (c-1) (1/q.ε) := lt_min (by linarith) (one_div_pos.mpr (mul_pos (by norm_num) hε))
    have hmin : 1 ≤ min (c-1) (1/q.ε) := by
      apply le_min (by linarith) ((le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hε)).mpr ?_)
      change 1*(2*p.ε) ≤ 1; linarith
    have hl := Real.log_le_log (lt_min (by linarith) (one_div_pos.mpr hε)) hm
    rw [Real.log_mul (by norm_num) hpos.ne'] at hl
    linarith [Real.log_nonneg hmin,Real.log_two_lt_d9]
  apply realize 2 (by decide) hn hR hγ hg hε η hη j
  intro P α hα
  apply SeparableLogisticPlanarBudget.hard P rfl hR hγq (mul_pos (by norm_num) hε) (by linarith only [hδ]) α hα j
  apply hj.trans
  apply Nat.floor_mono
  change c*(1+Real.log (min c (1/p.ε)))/2^40 ≤
    (Real.log 2-q.ε)*(q.R/q.γ)^2*(1+Real.log (min ((q.R/q.γ)^2) (1/q.ε)))/2^34
  rw [hc']
  let L := 1+Real.log (min (c-1) (1/q.ε))
  have hL : 0 ≤ L := by
    have hm : 1 ≤ min (c-1) (1/q.ε) := by
      apply le_min (by linarith only [hc]) ((le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hε)).mpr ?_)
      change 1*(2*p.ε) ≤ 1; linarith
    dsimp only [L]; linarith [Real.log_nonneg hm]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ (show 0≤c-1 by linarith)) hL
  have hl := mul_le_mul_of_nonneg_left hlog (show 0 ≤ c by linarith)
  change c*(1+Real.log (min c (1/p.ε)))/2^40 ≤ (Real.log 2-q.ε)*(c-1)*L/2^34
  change c*(1+Real.log (min c (1/p.ε))) ≤ c*(4*L) at hl
  nlinarith only [hh,hl,mul_le_mul_of_nonneg_right hc hL,hL]

end LongTails.Proofs.SeparableLogisticPaddedBounds

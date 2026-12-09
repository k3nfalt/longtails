import LongTails.Proofs.SeparableLogisticPlane
import LongTails.Proofs.SeparableLogisticHardInstance

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticRareGeometry
open LongTails.Proofs.SeparableLogisticRareDynamics
open LongTails.Proofs.SeparableLogisticPlane
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticMinority

lemma readings {p : Params} {k r : ℕ} (e : Groups k r ≃ Fin p.n)
    (y z : Point p) (η R β : ℝ) (hy : ⟪y,y⟫=R^2) (hz : ⟪z,z⟫=R^2) (hyz : ⟪y,z⟫= -β*R^2)
    (w : Point p) :
    let D := data e y y z
    let u := 2*(k:ℝ)/p.n
    let v := (r:ℝ)/p.n
    let h := η*R^2
    let a := ⟪w,y⟫
    let b := ⟪w,z⟫
    ⟪step D η w,y⟫=a+h*(u*Real.sigmoid (-a)-β*v*Real.sigmoid (-b)) ∧
    ⟪step D η w,z⟫=b+h*(v*Real.sigmoid (-b)-β*u*Real.sigmoid (-a)) ∧
    loss D w=u*softplus a+v*softplus b := by
  have hzy := (real_inner_comm y z).trans hyz
  dsimp only
  constructor
  · rw [step,gradient,sum_rows e y y z (fun x => Real.sigmoid (-⟪w,x⟫) • x)]
    simp only [inner_sub_left,real_inner_smul_left,inner_neg_left,inner_add_left,← Nat.cast_smul_eq_nsmul ℝ,hy,hzy]
    ring
  constructor
  · rw [step,gradient,sum_rows e y y z (fun x => Real.sigmoid (-⟪w,x⟫) • x)]
    simp only [inner_sub_left,real_inner_smul_left,inner_neg_left,inner_add_left,← Nat.cast_smul_eq_nsmul ℝ,hz,hyz]
    ring
  · rw [loss,sum_rows e y y z (fun x => Real.log (1+Real.exp (-⟪w,x⟫)))]
    simp only [nsmul_eq_mul,softplus]; ring

lemma geometry {p : Params} {k r : ℕ} (e : Groups k r ≃ Fin p.n) (i : Fin 2 ↪ Fin p.n)
    (hk : 0 < k) (hr : 0 < r) {g b : ℝ} (hg : 0 < g) (hR : 0 < p.R)
    (hγ : p.R*g=p.γ) (hb : g^2+b^2=1) :
    let y := plane i (p.R*g) (p.R*b)
    let z := plane i (p.R*g) (-(p.R*b))
    let D := data e y y z
    (margin D=p.γ ∧ radius D=p.R) ∧
      ⟪y,y⟫=p.R^2 ∧ ⟪z,z⟫=p.R^2 ∧ ⟪y,z⟫= -(1-2*g^2)*p.R^2 := by
  let y := plane i (p.R*g) (p.R*b)
  let z := plane i (p.R*g) (-(p.R*b))
  let D := data e y y z
  let u := plane i 1 0
  have hy : ⟪y,y⟫=p.R^2 := by dsimp only [y]; rw [inner_plane]; nlinarith only [congrArg (fun a : ℝ => p.R^2*a) hb]
  have hz : ⟪z,z⟫=p.R^2 := by dsimp only [z]; rw [inner_plane]; nlinarith only [congrArg (fun a : ℝ => p.R^2*a) hb]
  have hnorm {v : Point p} (hh : ⟪v,v⟫=p.R^2) : ‖v‖=p.R := by
    rw [real_inner_self_eq_norm_sq] at hh; exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp hh
  have hu : ‖u‖=1 := by
    have hh := real_inner_self_eq_norm_sq u
    dsimp only [u] at hh; rw [inner_plane] at hh
    nlinarith only [hh,norm_nonneg u]
  let j : Bool → Fin p.n := fun b => if b then e (.inl ⟨0,hk⟩) else e (.inr (.inr ⟨0,hr⟩))
  have hm : margin D=p.γ := by
    rw [← hγ]; apply margin_of_barycenter D u j (fun _ => 1/2) (mul_nonneg hR.le hg.le) hu
    · intro l; obtain ⟨l,rfl⟩ := e.surjective l
      rcases l with l|(l|l) <;> simp [D,signed_at,row,y,z,u,inner_plane]
    · intro _; norm_num
    · norm_num [Fintype.sum_bool]
    · simp [j,D,signed_at,row,y,z,u,plane_smul,plane_add]
      congr 1; ring
  have hrad : radius D=p.R := by
    apply radius_of_witness D _ (e (.inl ⟨0,hk⟩)) _
    · intro l; obtain ⟨l,rfl⟩ := e.surjective l
      rcases l with l|(l|l) <;> simp [D,data,row,hnorm hy,hnorm hz]
    · simp [D,data,row,hnorm hy]
  refine ⟨⟨hm,hrad⟩,hy,hz,?_⟩
  rw [inner_plane]; nlinarith only [congrArg (fun a : ℝ => p.R^2*a) hb]

lemma score_bounds (Y Z : ℕ → ℝ) {h u v β : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : 0 ≤ β) (hY : Y 0=0) (hZ : Z 0=0)
    (rise : ∀ j,Y (j+1)=Y j+h*(u*Real.sigmoid (-Y j)-β*v*Real.sigmoid (-Z j)) ∧
      Z (j+1)=Z j+h*(v*Real.sigmoid (-Z j)-β*u*Real.sigmoid (-Y j))) (j : ℕ) :
    Z j+β*Y j ≤ h*v*j ∧ (0 < j → Z j ≤ h*v*j-h*β*u/2) := by
  have inc (i : ℕ) : Z (i+1) ≤ Z i+h*v := by
    rw [(rise i).2]
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hh hb) hu) (Real.sigmoid_nonneg (-Y i)),
      mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-Z i)) (mul_nonneg hh hv)]
  induction j with
  | zero => simp [hY,hZ]
  | succ j ih =>
    rw [Nat.cast_succ]
    have hq := mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-Z j)) (mul_nonneg hh hv)
    constructor
    · rw [(rise j).1,(rise j).2]
      nlinarith only [ih.1,hq,mul_nonneg (mul_nonneg (mul_nonneg hh hv) (sq_nonneg β)) (Real.sigmoid_nonneg (-Z j))]
    · intro _
      rcases Nat.eq_zero_or_pos j with hj|hj
      · subst j; rw [(rise 0).2,hY,hZ,neg_zero,Real.sigmoid_zero]
        norm_num; nlinarith only [mul_nonneg hh hv]
      · linarith only [inc j,ih.2 hj]


lemma two_type {p : Params} {k r : ℕ} (e : Groups k r ≃ Fin p.n) (i : Fin 2 ↪ Fin p.n)
    {g η α u β L : ℝ} (hk : 0 < k) (hr : 0 < r) (hg : 0 < g) (hR : 0 < p.R) (hγ : p.R*g=p.γ)
    (hη : 0 < η) (hε : 0 < p.ε) (he : p.ε < Real.log 2) (hL : 0 ≤ L)
    (hβ : β=1-2*g^2) (hb : 0 < β) (hu : u=2*(k:ℝ)/p.n) (hα : α=(r:ℝ)/p.n)
    (hμ : 3/4 ≤ u) (hforce : p.ε < α*Real.log 2 ∨ 8*p.ε ≤ α*β*L) (htail : p.ε < u*(Real.exp (-L)/2))
    (T : ℕ) (hT : α*T ≤ β/8) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[T] 0) := by
  let b := Real.sqrt (1-g^2)
  let y := plane i (p.R*g) (p.R*b)
  let z := plane i (p.R*g) (-(p.R*b))
  let D := data e y y z
  have hb' : g^2+b^2=1 := by
    dsimp only [b]; rw [Real.sq_sqrt (by linarith only [hβ,hb])]; ring
  obtain ⟨hparam,hy,hz,hyz⟩ := geometry e i hk hr hg hR hγ hb'
  let w := fun j => (step D η)^[j] 0
  let Y := fun j => ⟪w j,y⟫
  let Z := fun j => ⟪w j,z⟫
  let h := η*p.R^2
  have hhp : 0 < h := by dsimp only [h]; positivity
  have hup : 0 ≤ u := by linarith only [hμ]
  have hap : 0 ≤ α := by rw [hα]; positivity
  have hbp : 0 ≤ β := by linarith only [hb]
  have hread j := readings e y z η p.R β hy hz (by rwa [hβ]) (w j)
  have hY : Y 0=0 := by simp [Y,w]
  have hZ : Z 0=0 := by simp [Z,w]
  have hrec j : Y (j+1)=Y j+h*(u*Real.sigmoid (-Y j)-β*α*Real.sigmoid (-Z j)) ∧
      Z (j+1)=Z j+h*(α*Real.sigmoid (-Z j)-β*u*Real.sigmoid (-Y j)) := by
    simpa only [Y,Z,w,Function.iterate_succ_apply',D,h,hu,hα] using And.intro (hread j).1 (hread j).2.1
  have hmiss (j : ℕ) (hj : j ≤ T) : p.ε < loss D (w j) := by
    rcases Nat.eq_zero_or_pos j with rfl|hj'
    · simpa [w,loss_zero] using he
    have ht := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hap).trans hT
    obtain ⟨hjoint,hrare⟩ := score_bounds Y Z hhp.le hup hap hbp hY hZ hrec j
    have hcost : h*α*j ≤ h*β/8 := by linarith only [mul_le_mul_of_nonneg_left ht hhp.le]
    have hval : loss D (w j)=u*softplus (Y j)+α*softplus (Z j) := by simpa only [hu,hα] using (hread j).2.2
    rw [hval]
    have hnegative : Z j ≤ -(h*β/4) := by
      nlinarith only [hrare hj',hcost,mul_le_mul_of_nonneg_left hμ (mul_nonneg hhp.le hbp)]
    rcases hforce with easy|hforce
    · have ht := mul_le_mul_of_nonneg_left (softplus_anti (show Z j ≤ 0 by nlinarith only [hnegative,mul_pos hhp hb])) hap
      rw [show softplus 0=Real.log 2 by norm_num [softplus]] at ht
      linarith only [easy,ht,mul_nonneg hup (softplus_nonneg (Y j))]
    by_cases hfar : Y j ≤ L
    · have hm := mul_le_mul_of_nonneg_left ((softplus_tail hL).trans (softplus_anti hfar)) hup
      linarith only [htail,hm,mul_nonneg hap (softplus_nonneg (Z j))]
    have hneg : Z j ≤ -β*L/4 := by
      by_cases hl : L ≤ h
      · nlinarith only [hrare hj',hcost,mul_le_mul_of_nonneg_left hl hbp,
          mul_le_mul_of_nonneg_left hμ (mul_nonneg hhp.le hbp)]
      · nlinarith only [hjoint,hcost,mul_le_mul_of_nonneg_left (le_of_not_ge hl) hbp,
          mul_le_mul_of_nonneg_left (le_of_not_ge hfar) hbp,mul_nonneg hbp hL]
    have hrare' := mul_le_mul_of_nonneg_left (neg_le_softplus (Z j)) hap
    have hA := mul_le_mul_of_nonneg_left hneg hap
    nlinarith only [hrare',hA,hforce,hε,mul_nonneg hup (softplus_nonneg (Y j))]
  refine ⟨⟨D,hparam⟩,?_⟩
  change p.ε < loss D ((stoppedStep D η)^[T] 0)
  rw [stopped_of_miss D η T (fun j hj => hmiss j hj.le)]
  exact hmiss T le_rfl

lemma choose {n : ℕ} {ε β : ℝ} (hn : 512 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/2^22) :
    let L := Real.log (1/(16*ε))
    let d := max 1 (β*L)
    ∃ k r : ℕ, 0 < k ∧ 0 < r ∧ k+k+r=n ∧
      let α := (r:ℝ)/n
      0 < α ∧ α ≤ 1/64 ∧ (ε < α*Real.log 2 ∨ 8*ε ≤ α*β*L) ∧
      α ≤ 16*ε/d+2/n ∧ ε < (1-α)*(Real.exp (-L)/2) := by
  let L := Real.log (1/(16*ε))
  let d := max 1 (β*L)
  have hi : 0 < 1/(16*ε) := by positivity
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le hi).mpr
    apply le_trans (le_of_lt (Real.exp_one_lt_three : Real.exp 1 < (3:ℝ)))
    rw [le_div_iff₀ (by positivity)]; linarith
  have hl : 0 < L := by linarith
  have hd : 1 ≤ d := le_max_left _ _
  have hp : 0 < d := by linarith
  let v := Real.sqrt (1/(16*ε))
  have hv : 0 < v := Real.sqrt_pos.mpr hi
  have hv2 : v^2=1/(16*ε) := Real.sq_sqrt hi.le
  have hsq : 16*ε*v^2=1 := by rw [hv2]; field_simp
  have hlog : L ≤ 2*v := by
    dsimp only [L]; rw [← hv2,Real.log_pow]; norm_num
    linarith only [Real.log_le_sub_one_of_pos hv]
  have hsv : ε*v ≤ 1/4096 := by
    have : (ε*v)^2=ε/16 := by nlinarith only [congrArg (fun x : ℝ => ε*x) hsq]
    nlinarith only [this,he',sq_nonneg (ε*v-1/4096)]
  let η := 4*ε*L/d
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη' : η ≤ 1/512 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlog he.le,hsv,hd]
  obtain ⟨k,r,hk,hr,hs,_hm,_hm',hα',hforce,hround⟩ :=
    LongTails.Proofs.SeparableLogisticMultiplicities.choose_counts n hn hη hL hη'
  let α := (r:ℝ)/n
  have hα : 0 < α := div_pos (by exact_mod_cast hr) (by exact_mod_cast (by omega : 0 < n))
  change α ≤ 1/64 at hα'
  have eq : 4*η/L=16*ε/d := by dsimp only [η]; field_simp; ring
  rw [eq] at hround
  have hforce' : 16*ε ≤ α*d := by
    change 4*η ≤ α*L at hforce
    have hh := (div_le_iff₀ hl).mpr hforce
    rw [eq] at hh
    exact (div_le_iff₀ hp).mp hh
  refine ⟨k,r,hk,hr,hs,hα,hα',?_,hround,?_⟩
  · by_cases h : β*L ≤ 1
    · rw [show d=1 from max_eq_left h,mul_one] at hforce'
      left
      have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
        have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
        rw [Real.log_inv] at hh; linarith
      nlinarith only [hforce',mul_le_mul_of_nonneg_left hlog2 hα.le,he]
    · rw [show d=β*L from max_eq_right (le_of_not_ge h)] at hforce'
      right; nlinarith only [hforce',he]
  · change ε < (1-α)*(Real.exp (-Real.log (1/(16*ε)))/2)
    rw [Real.exp_neg,Real.exp_log hi,one_div,inv_inv]
    nlinarith only [mul_le_mul_of_nonneg_right hα' he.le,he]

lemma mass_budget {n : ℕ} {ε d α β t : ℝ} (hn : (0:ℝ) < n) (he : 0 < ε)
    (hd : 0 < d) (hβ : 0 < β) (hα : 0 ≤ α) (hround : α ≤ 16*ε/d+2/n)
    (ht : t ≤ β*min (n:ℝ) (d/ε)/256) : t*α ≤ β/8 := by
  let M := min (n:ℝ) (d/ε)
  have hM : 0 ≤ M := le_min hn.le (div_pos hd he).le
  have hs : M*ε ≤ d := (le_div_iff₀ he).mp (min_le_right _ _)
  have hn' : M ≤ n := min_le_left _ _
  have h₁ : M*(16*ε/d) ≤ 16 := by rw [← mul_div_assoc,div_le_iff₀ hd]; linarith
  have h₂ : M*(2/n) ≤ 2 := by rw [← mul_div_assoc,div_le_iff₀ hn]; linarith
  have ha : M*α ≤ 18 := by nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left hround hM]
  have ht' : 256*t ≤ β*M := by change t ≤ β*M/_ at ht; linarith
  nlinarith only [mul_le_mul_of_nonneg_right ht' hα,mul_le_mul_of_nonneg_left ha hβ.le,hβ]

lemma angular {p : Params} (P : Instance p) {η : ℝ}
    (he : 0 < p.ε) (he' : p.ε < Real.log 2) (hγ : 0 < p.γ) (hR : 0 < p.R)
    (hη : 0 < η) {β : ℝ} (hβ : β=1-2*(p.γ/p.R)^2) (hb : 0 < β) (t : ℕ)
    (ht : (t:ℝ) ≤ β*min (p.n:ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)/512)
    (hs : 512 ≤ (p.n:ℕ) ∧ p.ε ≤ 1/2^22 ∨ t=0) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  rcases hs with ⟨hn,heps⟩|rfl
  · let L := Real.log (1/(16*p.ε))
    have hL : 0 < L := Real.log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith only [heps]))
    have hl : Real.log (2/p.ε) ≤ 2*L := by
      change Real.log (2/p.ε) ≤ ((2:ℕ):ℝ)*Real.log _
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      rw [div_pow,one_pow]; field_simp
      nlinarith only [mul_le_mul_of_nonneg_right heps he.le,he]
    let m := min (p.n:ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)
    have hm : m/2 ≤ min (p.n:ℝ) (max 1 (β*L)/p.ε) := by
      apply le_min
      · linarith only [min_le_left (p.n:ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε),show 0 ≤ (p.n:ℝ) by positivity]
      · rw [le_div_iff₀ he]
        have hh := (le_div_iff₀ he).mp (min_le_right (p.n:ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε))
        change m*p.ε ≤ _ at hh
        have hcut : max 1 (β*Real.log (2/p.ε)) ≤ 2*max 1 (β*L) := by
          apply max_le <;> nlinarith only [le_max_left (1:ℝ) (β*L),le_max_right (1:ℝ) (β*L),mul_le_mul_of_nonneg_left hl hb.le]
        linarith only [hh,hcut]
    obtain ⟨k,r,hk,hr,hs,hα,hα',hf,hround,hrest⟩ := choose (β := β) hn he heps
    let α := (r:ℝ)/p.n
    let u := 2*(k:ℝ)/p.n
    have hsum : u+α=1 := by dsimp only [u,α]; field_simp; exact_mod_cast (show 2*k+r=(p.n:ℕ) by omega)
    let i : Fin 2 ↪ Fin p.n := Fin.castLEEmb (by omega)
    let e : Groups k r ≃ Fin p.n := Fintype.equivOfCardEq (by simp [Groups]; omega)
    apply two_type e i hk hr (div_pos hγ hR) hR (by field_simp) hη he he' hL.le hβ hb
      (u := u) (α := α) rfl rfl (by linarith only [hsum,hα']) hf (by rw [show u=1-α by linarith only [hsum]]; exact hrest)
    rw [mul_comm]
    apply mass_budget (by exact_mod_cast p.n.pos) he (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hb hα.le hround
    change (t:ℝ) ≤ β*m/512 at ht
    nlinarith only [mul_le_mul_of_nonneg_left hm hb.le,ht]
  · exact ⟨P,by simpa only [Function.iterate_zero_apply,loss_zero] using he'⟩

lemma at_budget {p : Params} (P : Instance p) {η : ℝ} (hn : 512 ≤ (p.n:ℕ))
    (hε : 0 < p.ε) (he : p.ε < Real.log 2) (hγ : 0 < p.γ) (hR : 0 < p.R)
    (hg : 1/8 ≤ p.γ/p.R) (hg' : p.γ/p.R ≤ 7/10) (hη : 0 < η) (t : ℕ)
    (ht : t ≤ ⌊(p.R/p.γ)^2*min (p.n:ℝ) (Real.log (2/p.ε)/p.ε)/2^35⌋₊) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let g := p.γ/p.R
  let β := 1-2*g^2
  let c := (p.R/p.γ)^2
  let D := Real.log (2/p.ε)/p.ε
  let m := min (p.n:ℝ) D
  have hgpos : 0 < g := div_pos hγ hR
  have hc : 0 ≤ c := sq_nonneg _
  have hc' : c ≤ 64 := by
    have hh : p.R/p.γ ≤ 8 := by rw [div_le_iff₀ hγ]; linarith only [(le_div_iff₀ hR).mp hg]
    exact (pow_le_pow_left₀ (div_nonneg hR.le hγ.le) hh 2).trans_eq (by norm_num)
  have hβ : 1/50 ≤ β := by
    have hh := pow_le_pow_left₀ hgpos.le hg' 2; change g^2 ≤ _ at hh; dsimp only [β]; linarith only [hh]
  have hlp : 0 < Real.log (2/p.ε) := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [he,Real.log_two_lt_d9]))
  have hD : 0 < D := div_pos hlp hε
  have hm : 0 ≤ m := le_min (by positivity) hD.le
  have ht' := ((Nat.cast_le (α := ℝ)).mpr ht).trans (Nat.floor_le (div_nonneg (mul_nonneg hc hm) (by norm_num)))
  change (t:ℝ) ≤ c*m/2^35 at ht'
  apply angular P hε he hγ hR hη rfl (by linarith only [hβ] : 0 < β) t
  · let d := max 1 (β*Real.log (2/p.ε))/p.ε
    have hcut : m/50 ≤ min (p.n:ℝ) d := by
      apply le_min
      · linarith only [min_le_left (p.n:ℝ) D,hm]
      · rw [le_div_iff₀ hε]
        have hh := (le_div_iff₀ hε).mp (min_le_right (p.n:ℝ) D)
        nlinarith only [hh,mul_le_mul_of_nonneg_right hβ hlp.le,le_max_right (1:ℝ) (β*Real.log (2/p.ε))]
    have hh := mul_le_mul hβ hcut (by positivity) (by linarith only [hβ])
    nlinarith only [hh,ht',mul_le_mul_of_nonneg_right hc' hm,hm]
  · by_cases hsmall : p.ε ≤ 1/2^22
    · exact Or.inl ⟨hn,hsmall⟩
    · have hε' := le_of_not_ge hsmall
      have hlog : Real.log (2/p.ε) ≤ 23*Real.log 2 := by
        change _ ≤ ((23:ℕ):ℝ)*Real.log 2
        rw [← Real.log_pow]; apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ hε]; linarith only [hε']
      have hD' : D ≤ 2^27 := (div_le_iff₀ hε).mpr (by linarith only [hlog,hε',Real.log_two_lt_d9])
      have ht₀ : (t:ℝ) < 1 := by
        have hh := mul_le_mul hc' ((min_le_right _ _).trans hD') hm (by norm_num)
        change c*m ≤ _ at hh
        linarith only [hh,ht']
      exact Or.inr (Nat.lt_one_iff.mp (by exact_mod_cast ht₀))

lemma critical_at_budget {p : Params} (P : Instance p) {η : ℝ}
    (he : 0 < p.ε) (he' : p.ε < Real.log 2) (hγ : 0 < p.γ) (hR : 0 < p.R)
    (hη : 0 < η) (hhigh : 7*p.R ≤ 10*p.γ) (t : ℕ)
    (ht : let β := 1-2*(p.γ/p.R)^2
      t ≤ ⌊β*min (p.n:ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)/2^17⌋₊) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let β := 1-2*(p.γ/p.R)^2
  let d := max 1 (β*Real.log (2/p.ε))
  let m := min (p.n:ℝ) (d/p.ε)
  change t ≤ ⌊β*m/2^17⌋₊ at ht
  have hd : 1 ≤ d := le_max_left _ _
  have hm : 0 ≤ m := le_min (by positivity) (div_nonneg (by linarith only [hd]) he.le)
  have hb' : β ≤ 1/50 := by
    have hh : 7/10 ≤ p.γ/p.R := (le_div_iff₀ hR).mpr (by linarith only [hhigh])
    dsimp only [β]; nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤7/10) hh 2]
  by_cases hb : 0 < β
  · have ht' := ((Nat.cast_le (α := ℝ)).mpr ht).trans (Nat.floor_le (div_nonneg (mul_nonneg hb.le hm) (by norm_num)))
    apply angular P he he' hγ hR hη rfl hb t (by linarith only [ht',mul_nonneg hb.le hm])
    by_cases hs : 512 ≤ (p.n:ℕ) ∧ p.ε ≤ 1/2^22
    · exact Or.inl hs
    · right
      have hbnd : β*m < 2^17 := by
        by_cases hn : 512 ≤ (p.n:ℕ)
        · have ha : 1/2^22 ≤ p.ε := le_of_not_ge (fun hh => hs ⟨hn,hh⟩)
          have hl : Real.log (2/p.ε) ≤ 23*Real.log 2 := by
            change _ ≤ ((23:ℕ):ℝ)*Real.log 2
            rw [← Real.log_pow]
            apply Real.log_le_log (by positivity)
            rw [div_le_iff₀ he]; linarith only [ha]
          have hd' : d=1 := max_eq_left (by
            nlinarith only [mul_le_mul_of_nonneg_left (show Real.log (2/p.ε) ≤ 23 by linarith only [hl,Real.log_two_lt_d9]) hb.le,hb'])
          have hm' := (min_le_right (p.n:ℝ) (d/p.ε))
          change m ≤ _ at hm'; rw [hd'] at hm'
          have hεinv : 1/p.ε ≤ 2^22 := (div_le_iff₀ he).mpr (by linarith only [ha])
          nlinarith only [mul_le_mul hb' (hm'.trans hεinv) hm (by norm_num)]
        · have hn' : (p.n:ℝ) < 512 := by exact_mod_cast (lt_of_not_ge hn)
          have hm' : m ≤ (p.n:ℝ) := min_le_left _ _
          nlinarith only [mul_le_mul hb' (hm'.trans hn'.le) hm (by norm_num)]
      exact Nat.lt_one_iff.mp (by exact_mod_cast (show (t:ℝ) < 1 by linarith only [hbnd,ht']))
  · rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hb) hm) (by norm_num))] at ht
    obtain rfl : t=0 := by omega
    exact ⟨P,by simpa only [Function.iterate_zero_apply,loss_zero] using he'⟩

end LongTails.Proofs.SeparableLogisticMinority

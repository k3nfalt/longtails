import LongTails.Proofs.SeparableLogisticTimerGeometry
import LongTails.Proofs.SeparableLogisticTimerDataset
import LongTails.Proofs.SeparableLogisticTimerDynamics

namespace LongTails.Proofs.SeparableLogisticTimerParameters

set_option exponentiation.threshold 8192

lemma short_room {H g : ℝ} {n : ℕ} (hH : 16 ≤ H) (hg : 0 < g) (hg' : g ≤ 1/8)
    (hn : 128*(1+Real.log H)^2 ≤ n) :
    16*(6+Real.log (1+H/(4096*g^2)))*g^2 ≤ (n:ℝ)-1 := by
  have hp : 0 < H := by linarith
  have hl := Real.log_nonneg (show 1 ≤ H by linarith)
  have hs := pow_le_pow_left₀ hg.le hg' 2
  have hs' : 0 < g^2 := sq_pos_of_pos hg
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hs')
  have hrev := mul_le_mul_of_nonneg_right hi hs'.le
  rw [sub_mul,inv_mul_cancel₀ hs'.ne',one_mul] at hrev
  have hdiv : 1+H/(4096*g^2) ≤ (2*H)*(g^2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hs']; field_simp; nlinarith only [hs,hH]
  have hh := Real.log_le_log (show 0 < 1+H/(4096*g^2) by positivity) hdiv
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hp.ne'] at hh
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h₃ := mul_le_mul_of_nonneg_right hh hs'.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ hs'.le
  nlinarith only [h₃,h₄,hs,hrev,mul_le_mul_of_nonneg_left hs hl,hl,sq_nonneg (Real.log H),hn]

lemma level_room (k : ℕ) (hk : 512 ≤ k) : (2:ℝ)^120*((k:ℝ)+1)^4 ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have ha : (k:ℝ)+2 ≤ (17/16)*((k:ℝ)+1) := by
      have hx : (512:ℝ) ≤ k := by exact_mod_cast hk
      linarith only [hx]
    have hb := pow_le_pow_left₀ (show 0 ≤ (k:ℝ)+2 by positivity) ha 4
    rw [mul_pow] at hb
    rw [Nat.cast_succ,pow_succ (2:ℝ) k]
    nlinarith only [ih,hb,pow_nonneg (by positivity : 0 ≤ (k:ℝ)+1) 4]

lemma levels_large {k : ℕ} {H : ℝ} (hH : 2^4096 ≤ H) (hcap : H ≤ (2:ℝ)^404*16^k) :
    512 ≤ k := by
  by_contra! hh
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤16) (show k ≤ 512 by omega)
  norm_num at h hH hcap ⊢; linarith only [hH,hcap,h]

lemma log_small {h H : ℝ} {k : ℕ} (hH : (2:ℝ)^400*16^k ≤ H) (hh : H ≤ h) :
    Real.log h ≤ h/(2^40*2^k) := by
  have h16 : 1 ≤ (16:ℝ)^k := one_le_pow₀ (by norm_num)
  have hp : 0 < h := by linarith only [hH,hh,h16]
  have h4 : (4:ℝ)^k=(2^k:ℝ)^2 := by rw [pow_right_comm]; norm_num
  have h16' : (16:ℝ)^k=(4^k:ℝ)^2 := by rw [pow_right_comm]; norm_num
  have h2 : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have ht : 2^41*2^k ≤ Real.sqrt h := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hp.le,mul_pow,← h4]
    nlinarith only [hH,hh,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) (by norm_num : (4:ℝ)≤16) k,pow_nonneg (by norm_num : (0:ℝ)≤4) k]
  have hlog : Real.log h ≤ 2*Real.sqrt h := by
    conv_lhs => rw [← Real.sq_sqrt hp.le,Real.log_pow]
    norm_num; linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)]
  rw [le_div_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hlog (show 0 ≤ (2:ℝ)^40*2^k by positivity)
  have h₂ := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg h)
  nlinarith only [h₁,h₂,Real.sq_sqrt hp.le]

end LongTails.Proofs.SeparableLogisticTimerParameters

namespace LongTails.Proofs.SeparableLogisticTimerInstance

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticLevelWeights
open LongTails.Proofs.SeparableLogisticSampleCounts
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerParameters

set_option exponentiation.threshold 8192
variable {k n : ℕ}

structure Inputs (G : Frame k) (H : ℝ) (n : ℕ) : Prop where
  horizon : 2^4096 ≤ H
  large : H ≤ G.clock.h
  count : k+1 ≤ n/128
  samples : 256 ≤ n
  dimension : Fintype.card (Index k ⊕ Fin 3) ≤ n
  priors : G.F.π=prob k (n/128)
  rows : ∀ i,G.clock.h*freq G i=G.clock.h*((fixedCount k n i:ℝ)/n)
  calibrator : G.ν=ν k n
  imbalance : |G.clock.P-G.clock.N| ≤ 1/32
  beta : G.F.b=1/2^40
  root : G.F.w 0=G.clock.h/(2^40*2^k)
  minM : 2^360*G.clock.h/H ≤ G.F.M
  maxM : G.F.M ≤ 2^364*G.clock.h/H
  kpow : 2^400*(16:ℝ)^k ≤ H
  kcap : H ≤ 2^404*(16:ℝ)^k
  coef : 96+(G.clock.h/2^20)/G.F.w 0 ≤ G.F.B
  discount : G.F.B*(1/2:ℝ)^k ≤ 2^31
  room : 40*(4*((2*k+1:ℕ):ℝ)/((1/(20*((k:ℝ)+1)))^2*G.F.b/8))*G.F.s ≤ 1
  units : ∀ i,2*G.F.s*G.F.w i ≤ G.F.π i*(G.F.π 0*(G.clock.h/2^20))
  small : H*G.g^2 ≤ 1

lemma choose {h H g : ℝ} (hn : 256*(1+Real.log H)^2 ≤ n) (hH : 2^4096 ≤ H) (hh : H ≤ h)
    (hg : 0 < g) (hsmall : H*g^2 ≤ 1) (hr : 2^76*g^2*(1+Real.log H)^3 ≤ 1) :
    ∃ k : ℕ,∃ G : Frame k,G.clock.h=h ∧ G.g=g ∧ Inputs G H n := by
  obtain ⟨k,M,hk,hpow,hcap,hlo,hhi,hw,hdis⟩ := SeparableLogisticTimerCore.levels (show 2^400 ≤ H by linarith only [hH]) hh
  have hl : 128*(1+Real.log H)^2 ≤ n := by nlinarith only [hn,sq_nonneg (1+Real.log H)]
  have lpos : 0 ≤ Real.log H := Real.log_nonneg (by linarith only [hH])
  have hdim : 256*(k+1)^2 ≤ n := by
    have hs := pow_le_pow_left₀ (show 0 ≤ (k:ℝ)+1 by positivity) (show (k:ℝ)+1 ≤ 1+Real.log H by linarith only [hk]) 2
    exact_mod_cast (show 256*((k:ℝ)+1)^2 ≤ n by linarith only [hs,hn])
  have hlower : 256*(k+1) ≤ n := le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)) hdim
  have hn' : 256 ≤ n := by omega
  have hN : k+1 ≤ n/128 := by omega
  have hd : Fintype.card (Index k ⊕ Fin 3) ≤ n := by
    simp only [Index,Site,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_unique]
    nlinarith only [hdim,Nat.zero_le k]
  have hp : 0 < h := by linarith only [hH,hh]
  have hHp : 0 < H := by linarith only [hH]
  have hM : 2^360 ≤ M := by
    apply le_trans _ hlo; rw [le_div_iff₀ hHp]; linarith only [hh]
  obtain ⟨hg',hsc,hroom⟩ := SeparableLogisticReservoirRoom.regularity hk hg hr
  let r := scale k n
  let s := (g/r)^2
  have hrng : r ∈ Set.Icc (7/8:ℝ) 1 := (amplitude hN hn').2.2.2
  have rp : 0 < r := by linarith only [hrng.1]
  have rs : (7/8:ℝ)^2 ≤ r^2 := pow_le_pow_left₀ (by norm_num) hrng.1 2
  have sg : s ≤ 4*g^2 := by
    dsimp only [s]; rw [div_pow,div_le_iff₀ (sq_pos_of_pos rp)]
    nlinarith only [mul_le_mul_of_nonneg_left rs (sq_nonneg g)]
  have hsr : 80*((k:ℝ)+1)*s ≤ 1 := (mul_le_mul_of_nonneg_left sg (by positivity)).trans hsc
  have h2k : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hw' : size M (0:Fin (k+1)) ≤ h/2^40 := by
    rw [hw,div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [mul_le_mul_of_nonneg_left h2k hp.le]
  have hcount : 256*(96*size M (0:Fin (k+1))+h/2^20) ≤ (2*h*r^2)*((n/128:ℕ):ℝ)/n := by
    have hfloor : (n:ℝ) ≤ 256*((n/128:ℕ):ℝ) := by exact_mod_cast (show n ≤ 256*(n/128) by omega)
    have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [le_div_iff₀ hnp]
    have h₁ := mul_le_mul_of_nonneg_right hw' hnp.le
    have h₂ := mul_le_mul_of_nonneg_left hfloor hp.le
    have h₃ := mul_le_mul_of_nonneg_right rs (mul_nonneg hp.le (Nat.cast_nonneg (n/128)))
    nlinarith only [h₁,h₂,h₃,mul_nonneg hp.le (Nat.cast_nonneg (n/128) (α := ℝ))]
  let F := SeparableLogisticSampledChain.model (2*h*r^2) (h/2^20) M (1/2^40) s (show 0 < n by omega) hN
    (by positivity) (by positivity) (by norm_num) le_rfl (by linarith only [hM]) (by norm_num; linarith only [hM])
    (by norm_num; linarith only [hM]) (sq_pos_of_pos (div_pos hg rp)) hsr hcount
  let G := SeparableLogisticTimerEmpirical.make F h g hN hn' (by linarith only [hH,hh]) hg rfl rfl (fun _ => rfl)
  refine ⟨k,G,rfl,rfl,hH,hh,hN,hn',hd,rfl,?_,rfl,?_,rfl,hw,hlo,hhi,hpow,hcap,le_rfl,hdis,?_,?_,hsmall⟩
  · intro i
    rw [SeparableLogisticTimerEmpirical.representation G hN rfl rfl rfl rfl]
  · obtain ⟨_,_,_,_,p',q',_⟩ := statistics hN hn'
    change |p n/4-q n/4| ≤ 1/32
    apply abs_le.mpr; constructor <;> linarith only [p'.1,p'.2,q'.1,q'.2]
  · change 40*(4*((2*k+1:ℕ):ℝ)/((1/(20*((k:ℝ)+1)))^2*(1/2^40)/8))*s ≤ 1
    apply le_trans (mul_le_mul_of_nonneg_left sg (by positivity)) _
    apply le_trans _ hroom
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have ht : 0 ≤ (1/(20*((k:ℝ)+1)))^2 := sq_nonneg _
    nlinarith only [ht]
  · intro i; apply SeparableLogisticReservoirRoom.units hN (by linarith only [hM] : 0 < M) (by positivity) (sq_nonneg (g/r))
    change 800*s*size M (0:Fin (k+1)) ≤ h/2^20
    have hs' : s ≤ 1 := by nlinarith only [sg,pow_le_pow_left₀ hg.le hg' 2]
    nlinarith only [mul_le_mul hs' hw' (show 0 ≤ size M (0:Fin (k+1)) from (by dsimp [size]; positivity)) zero_le_one,hp.le]

end LongTails.Proofs.SeparableLogisticTimerInstance

namespace LongTails.Proofs.SeparableLogisticTimerSpread

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerHelper
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerStates
open LongTails.Proofs.SeparableLogisticTimerInstance
open LongTails.Proofs.SeparableLogisticTimerParameters
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift

set_option exponentiation.threshold 8192

variable {k n : ℕ} {G : Frame k} {H : ℝ}
noncomputable def P (k : ℕ) : ℝ := 2^40*((k:ℝ)+1)^2

lemma bound (I : Inputs G H n) (x : Node G.F) {B : ℝ} (z : ℝ) (hh : ∀ i,score G.F x i ∈ Set.Icc 0 B) :
    ‖centeredAt G (corePt G x z)‖ ≤ P k*B := by
  let f := score G.F x
  let Z := 1/(20*((k:ℝ)+1))
  let R := 4*((2*k+1:ℕ):ℝ)/(Z^2*G.F.b/8)
  have hB : 0 ≤ B := (hh (0,true)).1.trans (hh (0,true)).2
  have hz : 0 < Z := by dsimp [Z]; positivity
  have hmin (l) : Z ≤ G.F.π l := by rw [I.priors]; exact SeparableLogisticSampleCounts.floor I.count l
  have hm := (SeparableLogisticTimerLift.range G.F G.prob f hh).2
  have hcenter := centered G.F G.prob f hz hmin hB hm
  have hr : 0 < G.ρ := by linarith only [G.hρ.1]
  have hs := Real.sqrt_pos.mpr G.F.hs
  have hax := inner_axis G.F G.prob (point G.F f)
  rw [SeparableLogisticTimerRealise.prescribed] at hax
  have haxis : ⟪point G.F f,axis G.F⟫=massMean G.F f/Real.sqrt G.F.s := (eq_div_iff hs.ne').mpr (by linarith only [hax])
  have he : centeredAt G (corePt G x z)=(1/G.ρ) • (point G.F f-(massMean G.F f/Real.sqrt G.F.s) • axis G.F) := by
    dsimp only [centeredAt,corePt,put,core_join,SeparableLogisticTimerLift.w]; change
      (1/G.ρ) • point G.F f-⟪(1/G.ρ) • point G.F f,axis G.F⟫ • axis G.F=_
    rw [real_inner_smul_left,haxis,smul_sub,smul_smul]
  have hP : Real.sqrt (2*R) ≤ P k/2 := by
    have hR : 0 ≤ R := by dsimp only [R]; positivity [G.F.hb]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by dsimp [P]; positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    dsimp only [R,Z,P]; rw [I.beta]; push_cast
    field_simp
    nlinarith only [Nat.cast_nonneg k (α := ℝ),sq_nonneg (k:ℝ),pow_nonneg (Nat.cast_nonneg k (α := ℝ)) 3,pow_nonneg (Nat.cast_nonneg k (α := ℝ)) 4]
  have hir : 1/G.ρ ≤ 2 := (div_le_iff₀ hr).mpr (by linarith only [G.hρ.1])
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := mul_le_mul hir (hcenter.trans (mul_le_mul_of_nonneg_right hP hB)) (norm_nonneg _) (by norm_num)
  linarith only [h]

lemma scale (I : Inputs G H n) : 1 ≤ P k ∧ P k ≤ H ∧ P k^2*G.F.w 0 ≤ G.clock.h/2^60 := by
  have hk := levels_large I.horizon I.kcap
  have hroom := level_room k hk
  have hp : 0 < G.clock.h := by linarith only [G.clock.huge]
  have hP : 1 ≤ P k := by dsimp only [P]; nlinarith only [Nat.cast_nonneg k (α := ℝ),sq_nonneg (k:ℝ)]
  have hpow : P k^2 ≤ (2:ℝ)^k/2^32 := by dsimp only [P]; nlinarith only [hroom,pow_nonneg (by positivity : 0 ≤ (k:ℝ)+1) 4]
  have h₂ : (2:ℝ)^k ≤ H := by
    nlinarith only [I.kpow,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤16) k,pow_nonneg (by norm_num : (0:ℝ)≤16) k]
  refine ⟨hP,by nlinarith only [hP,hpow,h₂,mul_le_mul_of_nonneg_left hP (show 0 ≤ P k by linarith only [hP])],?_⟩
  rw [I.root,mul_div_assoc',div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hpow hp.le,mul_nonneg hp.le (pow_nonneg (by norm_num : (0:ℝ)≤2) k)]

lemma product {u v : E k} (I : Inputs G H n) (hs : ‖centeredAt G u‖ ≤ 2*P k*G.F.w 0)
    (hw : ‖centeredAt G v‖ ≤ P k*G.clock.h) :
    ‖centeredAt G u‖ ≤ G.clock.h/128 ∧
    ‖centeredAt G (helper G u)‖*‖centeredAt G v‖ ≤ G.clock.h/128 := by
  have h := scale I
  have hp : 0 < G.clock.h := by linarith only [G.clock.huge]
  have hn : 0 < G.ν := by linarith only [G.hν.1]
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 (show 0 ≤ P k by linarith only [h.1])) (G.F.wp 0).le
  refine ⟨by nlinarith only [h.2.2,hc,hs,hp.le],?_⟩
  rw [(coordinate G u).2.1,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (mul_pos hp hn)]
  have hv := mul_le_mul hs hw (norm_nonneg _) (by positivity [h.1,G.F.wp 0])
  have hq := mul_le_mul_of_nonneg_right h.2.2 hp.le
  have hn' := mul_le_mul_of_nonneg_left G.hν.1 (sq_nonneg G.clock.h)
  nlinarith only [hv,hq,hn',sq_nonneg G.clock.h]

end LongTails.Proofs.SeparableLogisticTimerSpread

namespace LongTails.Proofs.SeparableLogisticTimerMajorant

set_option exponentiation.threshold 8192

noncomputable def L (h g : ℝ) := 2^12*Real.exp (2^182)*h^2/g^4

lemma size {h H g : ℝ} {T U : ℕ} (hh : 4 ≤ h) (hH : H ≤ h) (hg : 0 < g) (hg' : g ≤ 1)
    (hT : (T:ℝ)*g^2 ≤ H) (hU : (U:ℝ)*g^2 ≤ 256) :
    32 ≤ L h g ∧ h ≤ L h g ∧ (h+H+1/g+2)*h ≤ L h g ∧
    64*Real.exp (2^182)*((T:ℝ)+U+1) ≤ L h g*g := by
  have hp : 0 < h := by linarith only [hh]
  have hExp : 1 ≤ Real.exp (2^182) := Real.one_le_exp (by positivity)
  have g₄ : g^4 ≤ 1 := pow_le_one₀ hg.le hg'
  have hmon : h ≤ h^2 := by nlinarith only [mul_le_mul_of_nonneg_right hh hp.le]
  have hh₁ : 2^12*h^2 ≤ L h g := by
    dsimp only [L]; rw [le_div_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left g₄ (show 0 ≤ (2:ℝ)^12*h^2 by positivity)
    nlinarith only [h₁,mul_le_mul_of_nonneg_right hExp (sq_nonneg h)]
  refine ⟨by nlinarith only [hh₁,hmon,hh],by nlinarith only [hh₁,hmon,hp.le],?_,?_⟩
  · dsimp only [L]; rw [le_div_iff₀ (by positivity)]
    have inv : 1/g*g^4=g^3 := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left g₄ (show 0 ≤ h^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ hg.le hg' (n := 3)) hp.le
    have hh' : (h+H+1/g+2)*h*g^4 ≤ (h+h+1/g+2)*h*g^4 := by gcongr
    have hinv := congrArg (fun z : ℝ => z*h) inv
    have h₃ := mul_le_mul_of_nonneg_left g₄ hp.le
    have split : (h+h+1/g+2)*h*g^4=2*(h^2*g^4)+2*(h*g^4)+g^3*h := by field_simp; ring
    apply le_trans hh'; rw [split]
    nlinarith only [h₁,h₂,h₃,hmon,hp.le,mul_le_mul_of_nonneg_right hExp (sq_nonneg h)]
  · dsimp only [L]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have ht := add_le_add hT hU
    have hg₁ := pow_le_one₀ hg.le hg' (n := 2)
    have h₁ : ((T:ℝ)+U+1)*g^2 ≤ h+257 := by nlinarith only [ht,hH,hg₁]
    have gg : g^2 ≤ g := by nlinarith only [mul_le_mul_of_nonneg_right hg' hg.le]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg g)
    have h₃ := mul_le_mul_of_nonneg_left gg (show 0 ≤ h+257 by linarith only [hp.le])
    have halg : 64*((T:ℝ)+U+1)*g^4 ≤ 2^12*h^2*g := by
      have h₄ : h+257 ≤ 64*h^2 := by nlinarith only [hh,mul_le_mul_of_nonneg_right hh hp.le,sq_nonneg (h-2)]
      nlinarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ hg.le]
    nlinarith only [mul_le_mul_of_nonneg_left halg (Real.exp_pos (2^182)).le]

lemma quiet {k : ℕ} {H h g : ℝ} (hpow : (2:ℝ)^400*16^k ≤ H) (hh : H ≤ h)
    (hg : 0 < g) (hg' : g ≤ 1) (hγ : (2:ℝ)^64*Real.log (1/g^2) ≤ H^(3/4:ℝ)) :
    Real.exp (-(h/(2^40*2^k)/2^100)) ≤ 1/(2^16*(L h g)^4) := by
  have h2 : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have h16 : 1 ≤ (16:ℝ)^k := one_le_pow₀ (by norm_num)
  have hH : 0 < H := by nlinarith only [hpow,h16]
  have hp := hH.trans_le hh
  have hglog : 0 ≤ Real.log (1/g) := Real.log_nonneg ((one_le_div hg).mpr hg')
  have base : ((2:ℝ)^100*2^k)^4 ≤ H := by
    rw [mul_pow,pow_right_comm (2:ℝ) k 4]; norm_num at hpow ⊢; exact hpow
  have qrt := Real.rpow_le_rpow (pow_nonneg (by positivity : 0 ≤ (2:ℝ)^100*2^k) 4) base (by norm_num : 0 ≤ (1/4:ℝ))
  rw [← Real.rpow_natCast_mul (by positivity)] at qrt
  norm_num1 at qrt
  rw [Real.rpow_one] at qrt
  have haa := mul_le_mul hγ qrt (by positivity) (Real.rpow_nonneg hH.le _)
  rw [← Real.rpow_add hH,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one] at haa
  rw [show 1/g^2=(1/g)^2 by ring,Real.log_pow] at haa
  let Z := h/(2^40*2^k)
  have Zdef : Z*(2^40*2^k)=h := div_mul_cancel₀ _ (by positivity)
  have hlogg : Real.log (1/g) ≤ Z/2^120 := by
    apply le_of_mul_le_mul_right (a := (2:ℝ)^40*2^k) _ (by positivity)
    nlinarith only [haa,hh,Zdef,mul_nonneg hglog (pow_nonneg (by norm_num : 0≤ (2:ℝ)) k)]
  have hlogh : Real.log h ≤ Z/2^115 := by
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) (by norm_num : (4:ℝ)≤16) k
    rw [show (4:ℝ)^k=((2:ℝ)^k)^2 by rw [pow_right_comm]; norm_num] at h4
    have ht : 2^156*2^k ≤ Real.sqrt h := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [mul_pow,Real.sq_sqrt hp.le]; nlinarith only [h4,hpow,hh,sq_nonneg ((2:ℝ)^k)]
    have hl : Real.log h ≤ 2*Real.sqrt h := by
      conv_lhs => rw [← Real.sq_sqrt hp.le,Real.log_pow]
      norm_num; linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)]
    apply le_of_mul_le_mul_right (a := (2:ℝ)^40*2^k) _ (by positivity)
    have h₁ := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg h)
    have h₂ := mul_le_mul_of_nonneg_right hl (show 0 ≤ (2:ℝ)^40*2^k by positivity)
    nlinarith only [h₁,h₂,Zdef,Real.sq_sqrt hp.le]
  have Zmin : 2^360 ≤ Z := by
    dsimp only [Z]; rw [le_div_iff₀ (by positivity)]
    nlinarith only [hpow,hh,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤16) k]
  have lp : 0 < L h g := by dsimp [L]; positivity
  have lh : Real.log (L h g)=12*Real.log 2+2^182+2*Real.log h+4*Real.log (1/g) := by
    dsimp only [L]; rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,Real.log_pow,Real.log_pow,one_div,Real.log_inv]; norm_num
    ring
  have hex : Real.log ((2:ℝ)^16*(L h g)^4) ≤ Z/2^100 := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,lh]
    norm_num only [Nat.cast_ofNat]; nlinarith only [hlogg,hlogh,Zmin,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have H := Real.exp_le_exp.mpr hex; rw [Real.exp_log (by positivity)] at H
  change Real.exp (-(Z/2^100)) ≤ _
  rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by positivity)]
  exact H

end LongTails.Proofs.SeparableLogisticTimerMajorant

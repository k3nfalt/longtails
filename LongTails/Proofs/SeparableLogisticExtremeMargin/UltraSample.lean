import LongTails.Proofs.SeparableLogisticExtremeMargin.GroupedWeights
import LongTails.Proofs.SeparableLogisticTimerHorizon

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Ultra
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticGeometricSites LongTails.Proofs.SeparableLogisticLevelWeights
open LongTails.Proofs.SeparableLogisticSampleCounts
open LongTails.Proofs LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts
set_option exponentiation.threshold 8192
variable {k n : ℕ}

noncomputable def ρ : ℝ := Real.sqrt (1-2*(1/128:ℝ)^2)
noncomputable def r : ℝ := Real.sqrt (127/128)
noncomputable def z (k : ℕ) : ℝ := 1/(20*((k:ℝ)+1))
lemma roots : ρ^2=1-2*(1/128:ℝ)^2 ∧ r^2=127/128 ∧ ρ∈Set.Icc (7/8:ℝ) 1 ∧ r∈Set.Icc (7/8:ℝ) 1 := by
  have a : ρ^2=1-2*(1/128:ℝ)^2 := Real.sq_sqrt (by norm_num)
  have b : r^2=127/128 := Real.sq_sqrt (by norm_num)
  have c : 0≤ρ := Real.sqrt_nonneg _
  have d : 0≤r := Real.sqrt_nonneg _
  exact ⟨a,b,⟨by nlinarith only [a,c,sq_nonneg (ρ-7/8)],by nlinarith only [a,sq_nonneg (ρ-1)]⟩,
    ⟨by nlinarith only [b,d,sq_nonneg (r-7/8)],by nlinarith only [b,sq_nonneg (r-1)]⟩⟩

structure Inputs (F : Model k) (h H g : ℝ) (n : ℕ) : Prop where
  count : k+1≤n/256
  samples : 512≤n
  priors : F.π=prob k (n/256)
  masses : ∀ i,F.m i=2*h*ρ^2*((copiesCore k n:ℝ)/n)*F.π i.1
  scale : F.s*ρ^2=(g/r)^2
  below : g^2≤F.s
  above : F.s≤4*g^2
  beta : F.b=1/2^40
  start : F.w 0=h/(2^40*SeparableLogisticTimerCore.scale H)
  minM : 2^360*h/H≤F.M
  maxM : F.M≤2^364*h/H
  levels : (k:ℝ)≤Real.log H
  coef : 96+(h/2^20)/F.w 0≤F.B
  discount : F.B*(1/2:ℝ)^k≤2^31
  room : 40*(4*((2*k+1:ℕ):ℝ)/((z k)^2*F.b/8))*F.s≤1
  units : ∀ i,2*F.s*F.w i≤F.π i*(F.π 0*(h/2^20))

lemma depth {k : ℕ} {H h M : ℝ} (hH : 2^4096≤H) (hh : H≤h)
    (hlo : 2^360*h/H≤M) (hw : size M (0 : Fin (k+1))=h/(2^40*SeparableLogisticTimerCore.scale H)) :
    2*((k:ℝ)+1)≤1+Real.log H := by
  have Hp : 0<H := by linarith only [hH]
  have hp := Hp.trans_le hh
  have M0 := (div_le_iff₀ Hp).mp hlo
  have d1 := (SeparableLogisticTimerCore.scale_room hH).1
  have wm : M*8^k≤h/2^40 := by
    have a := hw.le.trans (div_le_div_of_nonneg_left hp.le (by norm_num : (0:ℝ)<2^40) (by linarith only [d1]))
    simpa only [size,Fin.val_zero,Nat.sub_zero] using a
  have ep : (0:ℝ)<8^k := by positivity
  have room : 4*(8:ℝ)^k≤H := by
    apply le_of_mul_le_mul_right (a:=h) _ hp
    nlinarith only [mul_le_mul_of_nonneg_right M0 ep.le,mul_le_mul_of_nonneg_right wm Hp.le,mul_nonneg ep.le hp.le,mul_nonneg hp.le Hp.le]
  have lt := Real.log_le_log (show 0<4*(8:ℝ)^k by positivity) room
  rw [Real.log_mul (by norm_num) ep.ne',Real.log_pow] at lt
  have L8 : 2≤Real.log 8 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow];norm_num only [Nat.cast_ofNat];linarith only [Real.log_two_gt_d9]
  have L4 : 1≤Real.log 4 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num only [Nat.cast_ofNat];linarith only [Real.log_two_gt_d9]
  nlinarith only [lt,L4,mul_le_mul_of_nonneg_left L8 (Nat.cast_nonneg k (α:=ℝ))]

lemma choose {h H g : ℝ} (hn : 128*(1+Real.log H)≤n) (hH : 2^4096≤H) (hh : H≤h)
    (hg : 0<g) (hsmall : H*g^2≤1) :
    ∃ k : ℕ,∃ F : Model k,Inputs F h H g n := by
  obtain ⟨k,M,hk,hlo,hhi,hw,hd⟩ := SeparableLogisticTimerCore.levels hH hh
  have hnc : 256*(k+1)≤n := by exact_mod_cast (show 256*((k:ℝ)+1)≤n by linarith only [depth hH hh hlo hw,hn])
  have hl : 3≤Real.log H := by
    have v := Real.log_le_log (show 0<(2:ℝ)^4096 by positivity) hH
    rw [Real.log_pow] at v;norm_num only [Nat.cast_ofNat] at v;linarith only [v,Real.log_two_gt_d9]
  have hnp : 512≤n := by exact_mod_cast (show (512:ℝ)≤n by linarith only [hl,hn])
  have hN : k+1≤n/256 := by omega
  have hp : 0<h := by linarith only [hH,hh]
  have hHp : 0<H := by linarith only [hH]
  have hM : 2^360≤M := by apply le_trans _ hlo;rw [le_div_iff₀ hHp];linarith only [hh]
  obtain ⟨hg',hsc,hroom⟩ := SeparableLogisticReservoirRoom.regularity hk hg (SeparableLogisticTimerHorizon.regular hH hsmall)
  let s := ((g/r)/ρ)^2
  obtain ⟨unit,unit',rr,rr'⟩ := roots
  have rp : 0<r := by linarith only [rr'.1]
  have ρp : 0<ρ := by linarith only [rr.1]
  have es : s*ρ^2=(g/r)^2 := by dsimp only [s];field_simp [ρp.ne']
  have ss : s*(r^2*ρ^2)=g^2 := by dsimp only [s];field_simp [ρp.ne',rp.ne']
  have coef : 1/4≤r^2*ρ^2 ∧ r^2*ρ^2≤1 := by rw [unit,unit'];norm_num
  have sp : 0<s := sq_pos_of_pos (div_pos (div_pos hg rp) ρp)
  have sg : s≤4*g^2 := by nlinarith only [mul_le_mul_of_nonneg_left coef.1 sp.le,ss]
  have gs : g^2≤s := by nlinarith only [mul_le_mul_of_nonneg_left coef.2 sp.le,ss]
  have hsr : 80*((k:ℝ)+1)*s≤1 := (mul_le_mul_of_nonneg_left sg (by positivity)).trans hsc
  have h2k := (SeparableLogisticTimerCore.scale_room hH).1
  have hw' : size M (0:Fin (k+1))≤h/2^40 := by exact hw.le.trans (div_le_div_of_nonneg_left hp.le (by norm_num : (0:ℝ)<2^40) (by linarith only [h2k]))
  have hcount : 256*(96*size M (0:Fin (k+1))+h/2^20)≤(4*h*ρ^2)*((n/256:ℕ):ℝ)/n := by
    have hfloor : (n:ℝ)≤512*((n/256:ℕ):ℝ) := by exact_mod_cast (show n≤512*(n/256) by omega)
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    rw [le_div_iff₀ np,unit]
    nlinarith only [mul_le_mul_of_nonneg_right hw' np.le,mul_le_mul_of_nonneg_left hfloor hp.le,mul_nonneg hp.le (Nat.cast_nonneg (n/256) (α:=ℝ))]
  let F := SeparableLogisticSampledChain.model (4*h*ρ^2) (h/2^20) M (1/2^40) s (show 0<n by omega) hN
    (by positivity) (by positivity) (by norm_num) le_rfl (by linarith only [hM]) (by norm_num;linarith only [hM])
    (by norm_num;linarith only [hM]) sp hsr hcount
  refine ⟨k,F,hN,hnp,rfl,?_,es,gs,sg,rfl,hw,hlo,hhi,hk,le_rfl,hd,?_,?_⟩
  · have sc : 0<(sumCount k (n/256):ℝ) := (show (0:ℝ)<(n/256:ℕ) by exact_mod_cast (show 0<n/256 by omega)).trans_le (total hN).1
    intro i;change 4*h*ρ^2*(copies k (n/256) i.1:ℝ)/n=2*h*ρ^2*((copiesCore k n:ℝ)/n)*prob k (n/256) i.1
    simp [copiesCore,prob];field_simp
  · change 40*(4*((2*k+1:ℕ):ℝ)/((z k)^2*(1/2^40)/8))*s≤1
    apply le_trans (mul_le_mul_of_nonneg_left sg (by positivity)) _
    apply le_trans _ hroom
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have ht : 0≤(z k)^2 := sq_nonneg _;simp only [z] at ht ⊢;nlinarith only [ht]
  · intro i;apply SeparableLogisticReservoirRoom.units hN (by linarith only [hM] : 0<M) (by positivity) sp.le

    have sh : s≤1 := by nlinarith only [sg,pow_le_pow_left₀ hg.le hg' 2]
    nlinarith only [mul_le_mul sh hw' (show 0≤size M (0:Fin (k+1)) by dsimp [size];positivity) zero_le_one,hp.le]
end LongTails.Proofs.SeparableLogisticExtremeMargin.Ultra

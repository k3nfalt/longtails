import LongTails.Proofs.SeparableLogisticIntervals.Displacement
import LongTails.Algorithms.SeparableLogisticIntervalChoice
namespace LongTails.Proofs.SeparableLogisticIntervals

structure Label where
  level : ℕ
  fee : ℕ
  slot : ℕ
deriving DecidableEq
noncomputable section

export LongTails.Algorithms.SeparableLogisticIntervalChoice (level)

def unit (m:ℝ)(j:ℕ):ℝ:=m*2^j

def feeOf (b:ℝ):ℕ:=2^(level 1 b+1)

def label (m M b:ℝ):Label:=
  let j:=level m M
  let f:=feeOf b
  ⟨j,f,⌊32*(f:ℝ)*M/unit m j⌋₊⟩

lemma level_mono {m M N:ℝ}(mp:0<m)(le:M≤N):level m M≤level m N:=
by
  have cmp:=Nat.floor_le_floor (div_le_div_of_nonneg_right le mp.le)
  by_cases h:⌊M/m⌋₊=0
  · simp [level,h]
  · exact (Nat.le_log2 (by omega:⌊N/m⌋₊≠0)).mpr ((Nat.log2_self_le h).trans cmp)

lemma band {m M:ℝ}(mp:0<m)(mm:m≤M):
    unit m (level m M)≤M ∧ M<2*unit m (level m M):=by
  let w:=⌊M/m⌋₊
  have wp:1≤w:=Nat.le_floor (by simpa using (one_le_div mp).mpr mm)
  have lo:2^w.log2≤w:=(Nat.le_log2 (by omega:w≠0)).mp le_rfl
  have hi:w+1≤2^(w.log2+1):=(Nat.log2_lt (by omega:w≠0)).mp (Nat.lt_succ_self _)
  have lr:(2:ℝ)^w.log2≤w:=by exact_mod_cast lo
  have hr:(w:ℝ)+1≤(2:ℝ)^(w.log2+1):=by exact_mod_cast hi
  rw [pow_succ] at hr
  have lower:= (le_div_iff₀ mp).mp (lr.trans (Nat.floor_le (div_nonneg (mp.le.trans mm) mp.le)))
  have upper:=(div_lt_iff₀ mp).mp ((Nat.lt_floor_add_one (M/m)).trans_le hr)
  dsimp only [level,unit]
  exact ⟨by simpa [w,mul_comm] using lower,by dsimp only [w] at upper;linarith only [upper]⟩

lemma roundFee {b:ℝ}(hb:1≤b): b≤(feeOf b:ℝ) ∧ (feeOf b:ℝ)≤2*b:=by
  have h:=band (by norm_num : (0:ℝ)<1) hb
  dsimp only [unit,one_mul] at h
  dsimp only [feeOf]
  push_cast
  rw [pow_succ]
  constructor <;>linarith only [h.1,h.2]

def recoverFee (h:ℕ):ℕ:=if h=0 then 0 else 2^(h.log2-5)

lemma slot_band {m M b:ℝ}(mp:0<m)(mm:m≤M)(hb:1≤b):
    32*feeOf b≤(label m M b).slot ∧ (label m M b).slot<64*feeOf b:=by
  let U:=unit m (level m M)
  have up:0<U:=mul_pos mp (by positivity)
  have fp:0<(feeOf b:ℝ):=(zero_lt_one.trans_le hb).trans_le (roundFee hb).1
  have bd:=band mp mm
  change U≤M ∧ M<2*U at bd
  have low:(32:ℝ)*(feeOf b:ℝ)≤32*(feeOf b:ℝ)*M/U:=(le_div_iff₀ up).mpr (mul_le_mul_of_nonneg_left bd.1 (by positivity))
  have hi:32*(feeOf b:ℝ)*M/U<64*(feeOf b:ℝ):=(div_lt_iff₀ up).mpr (by
    nlinarith only [mul_lt_mul_of_pos_left bd.2 (show 0<32*(feeOf b:ℝ) by positivity)])
  change 32*feeOf b≤⌊32*(feeOf b:ℝ)*M/U⌋₊ ∧ ⌊32*(feeOf b:ℝ)*M/U⌋₊<64*feeOf b
  refine ⟨Nat.le_floor (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using low),?_⟩
  exact_mod_cast (Nat.floor_le (show 0≤32*(feeOf b:ℝ)*M/U by have:=mp.trans_le mm;positivity)).trans_lt hi

lemma slot_fee {m M b:ℝ}(mp:0<m)(mm:m≤M)(hb:1≤b):
    recoverFee (label m M b).slot=(label m M b).fee:=by
  let h:=(label m M b).slot
  let j:=level 1 b+1
  have bd:=slot_band mp mm hb
  change 32*2^j≤h ∧ h<64*2^j at bd
  have hp:h≠0:=by
    have z:0<(2:ℕ)^j:=by positivity
    omega
  have lo:5+j≤h.log2:=(Nat.le_log2 hp).mpr (by rw [pow_add];exact bd.1)
  have hi:h.log2<6+j:=(Nat.log2_lt hp).mpr (by rw [pow_add];exact bd.2)
  change recoverFee h=2^j
  rw [recoverFee,ite_eq_right hp,show h.log2-5=j by omega]

lemma width {m P Q a b:ℝ}(mp:0<m)(pm:m≤P)(qm:m≤Q)(one:1≤a)
    (eq:label m P a=label m Q b):
    32*((label m P a).fee:ℝ)*(Q-P)≤Q:=by
  have jl:=congrArg Label.level eq
  have fee:=congrArg Label.fee eq
  have h:=congrArg Label.slot eq
  change level m P=level m Q at jl
  change feeOf a=feeOf b at fee
  let U:=unit m (level m Q)
  let F:ℝ:=feeOf a
  have up:0<U:=mul_pos mp (by positivity)
  have fp:0<F:=(zero_lt_one.trans_le one).trans_le (roundFee one).1
  change ⌊32*(feeOf a:ℝ)*P/unit m (level m P)⌋₊=⌊32*(feeOf b:ℝ)*Q/unit m (level m Q)⌋₊ at h
  rw [jl,←fee] at h
  change ⌊32*F*P/U⌋₊=⌊32*F*Q/U⌋₊ at h
  have lb:=Nat.floor_le (show 0≤32*F*P/U by have:=mp.trans_le pm;positivity)
  have ub:=Nat.lt_floor_add_one (32*F*Q/U)
  rw [←h] at ub
  have cmp:32*F*Q/U-32*F*P/U≤1:=by linarith only [ub,lb]
  rw [←sub_div] at cmp
  have rate:=(div_le_iff₀ up).mp cmp
  have floorU:U≤Q:=(band mp qm).1
  change 32*F*(Q-P)≤Q
  linarith only [rate,floorU]
end
end LongTails.Proofs.SeparableLogisticIntervals

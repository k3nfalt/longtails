import LongTails.Proofs.SeparableLogisticNestedPair.PairSweep

namespace LongTails.Proofs.SeparableLogisticNestedPair

noncomputable section

def avg (x : Scores) := (x.p + x.m) / 2
def skew (x : Scores) := (x.p - x.m) / 2

def resetMass (K b g h t : ℝ) (out target : Scores) : Scores :=
  let a := (avg out + 2*b - g*t - avg target) / (2*K)
  let d := (skew out - h*t - skew target) / (2*(1-K))
  ⟨a+d,a-d⟩

def middle (K b g h t : ℝ) (v s : Scores) : Scores :=
  ⟨s.p + v.p - (1-2*K)*v.m - b + (g+h)*t,
   s.m + v.m - (1-2*K)*v.p - b + (g-h)*t⟩

lemma resetReplay {K : ℝ} (kp : 0 < K) (ku : K < 1) (b g h t u : ℝ)
    (out target : Scores) :
    let x := shift (b*u) target
    let v := resetMass K b g h t out target
    let y := shift (-(b*u)) x
    let z := middle K b g h t v y
    y = target ∧ z = shift b out ∧ shift (-b) z = out := by
  intro x v y z
  have hk : K ≠ 0 := ne_of_gt kp
  have hk' : 1 - K ≠ 0 := ne_of_gt (sub_pos.mpr ku)
  have hy : y = target := by
    cases target
    simp [y,x,shift]
  have hz : z = shift b out := by
    change middle K b g h t v y = _
    rw [hy]
    dsimp [middle,v,resetMass,avg,skew,shift]
    congr 1 <;> field_simp <;> ring
  refine ⟨hy,hz,?_⟩
  rw [hz]
  cases out
  simp [shift]

lemma avg_skew {w : Scores} {b : ℝ} (wp : |w.p| ≤ b) (wm : |w.m| ≤ b) :
    |avg w| ≤ b ∧ |skew w| ≤ b := by
  rcases abs_le.mp wp with ⟨p,P⟩
  rcases abs_le.mp wm with ⟨m,M⟩
  constructor <;> apply abs_le.mpr <;> dsimp [avg,skew] <;> constructor <;> linarith

lemma resetBounds {K b h t τ : ℝ} (kp : 0 < K) (ku : K ≤ 1/10)
    (bp : 0 ≤ b) (bk : 100*b ≤ K) (hb : |h| ≤ b)
    (ht : 2/5 ≤ t ∧ t ≤ 3/5) (tb : τ ≤ b) (out target : Scores)
    (op : |out.p| ≤ b) (om : |out.m| ≤ b)
    (lp : |target.p| ≤ τ) (lm : |target.m| ≤ τ) :
    let v := resetMass K b (-2*K+25*b/8) h t out target
    3/10 ≤ v.p ∧ v.p ≤ 7/10 ∧ 3/10 ≤ v.m ∧ v.m ≤ 7/10 := by
  let g := -2*K+25*b/8
  let a := (avg out+2*b-g*t-avg target)/(2*K)
  let d := (skew out-h*t-skew target)/(2*(1-K))
  have ao := avg_skew op om
  have al := avg_skew (lp.trans tb) (lm.trans tb)
  have aa := abs_le.mp ao.1
  have ab := abs_le.mp ao.2
  have ac := abs_le.mp al.1
  have ad := abs_le.mp al.2
  have hh := abs_le.mp hb
  have tn : 0 ≤ t := by linarith only [ht.1]
  have tm : t ≤ 1 := by linarith only [ht.2]
  have bt := mul_le_of_le_one_right bp tm
  have bt0 := mul_nonneg bp tn
  have hh1 := mul_le_mul_of_nonneg_right hh.2 tn
  have hh2 := mul_le_mul_of_nonneg_right hh.1 tn
  have pk : 0 < 2*K := by linarith
  have pk' : 0 < 2*(1-K) := by linarith
  have la : t-1/25 ≤ a := by
    apply (le_div_iff₀ pk).mpr
    dsimp [g]
    nlinarith only [aa.1,ac.2,bk,bt,bp]
  have ua : a ≤ t+1/25 := by
    apply (div_le_iff₀ pk).mpr
    dsimp [g]
    nlinarith only [aa.2,ac.1,bk,bt0,bp]
  have ld : -(1/25) ≤ d := by
    apply (le_div_iff₀ pk').mpr
    nlinarith only [ab.1,ad.2,hh1,bt,bk,ku]
  have ud : d ≤ 1/25 := by
    apply (div_le_iff₀ pk').mpr
    nlinarith only [ab.2,ad.1,hh2,bt,bk,ku]
  change 3/10 ≤ a+d ∧ a+d ≤ 7/10 ∧ 3/10 ≤ a-d ∧ a-d ≤ 7/10
  constructor
  · linarith only [ht.1,la,ld]
  refine ⟨?_,?_,?_⟩ <;> linarith only [ht.1,ht.2,la,ua,ld,ud]

lemma resetRead {K b h τ : ℝ} (kp : 0<K) (ku : K≤1/10)
    (bp : 0≤b) (bk : 100*b≤K) (hb : |h|≤b) (target : Scores)
    (lp : |target.p|≤τ) (lm : |target.m|≤τ) :
    |((-2*K+25*b/8)/K)*avg target + (h/(1-K))*skew target| ≤ 3*τ := by
  have al := avg_skew lp lm
  have tn := (abs_nonneg _).trans lp
  have one : 0<1-K := by linarith
  have c1 : |(-2*K+25*b/8)/K|≤2 := by
    rw [abs_div,abs_of_pos kp,div_le_iff₀ kp,abs_le]
    constructor <;> linarith
  have c2 : |h/(1-K)|≤1 := by
    rw [abs_div,abs_of_pos one,div_le_iff₀ one]
    linarith
  have a := mul_le_mul c1 al.1 (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  have d := mul_le_mul c2 al.2 (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [a,d]

end

end LongTails.Proofs.SeparableLogisticNestedPair

import LongTails.Proofs.SeparableLogisticNestedPair.PairHistory

namespace LongTails.Proofs.SeparableLogisticNestedPair
noncomputable section

def beforeFirst (q : ℝ) (s : Scores) (l : ℝ) : Scores :=
  ⟨l,s.m+q*first s l⟩

lemma pair_forward (q : ℝ) (s : Scores) (l r : ℝ) :
    let v := first s l
    let w := second q s l r
    let a := back q s l r
    let b := beforeFirst q s l
    a.m=r ∧ b.p=l ∧ a.p-q*w=b.p ∧ a.m+w=b.m ∧
    b.p+v=s.p ∧ b.m-q*v=s.m := by
  dsimp [back,beforeFirst,first,second]
  exact ⟨rfl,rfl,by ring,by ring,by ring,by ring⟩

def oldCorrection (K v h : ℝ) (s : Scores) :=
  v*avg s+h/(1-K)*skew s

lemma corrections {K : ℝ} (_kp : 0<K) (ku : K<1) (v h : ℝ) (s : Scores) (l r : ℝ) :
    let q := 1-2*K
    let a := beforeFirst q s l
    let b := back q s l r
    oldCorrection K v h a=oldCorrection K v h s-(K*v+h)*first s l ∧
    oldCorrection K v h b=oldCorrection K v h a-(K*v-h)*second q s l r := by
  intro q a b
  have h1 : 1-K ≠ 0 := (sub_pos.mpr ku).ne'
  dsimp only [a,b,q,oldCorrection,beforeFirst,back,avg,skew,first,second]
  constructor <;> field_simp <;> ring

lemma oldGuard {K v h d : ℝ} (kp : 0<K) (ku : K<1) (dn : 0≤d)
    {cross : ℝ} (cn : 0≤cross) (one : K*v+h≤ -cross) (two : K*v-h≤ -cross)
    (s : Scores) (l r : ℕ→ℝ) (J : ℕ) (raw : ℝ)
    (ok : ∀j<J,let a:=walk (1-2*K) s l r j
      d≤first a (l j) ∧ d≤second (1-2*K) a (l j) (r j)) :
    ∀j<J, let q := 1-2*K
      let a := walk q s l r j
      let base := raw+oldCorrection K v h s
      base+cross*d ≤ raw+oldCorrection K v h (beforeFirst q a (l j)) ∧
      base+cross*d ≤ raw+oldCorrection K v h (back q a (l j) (r j)) := by
  let q := 1-2*K
  let p := walk q s l r
  have step (j : ℕ) (hj : j<J) :
      let a:=p j
      oldCorrection K v h a+cross*d ≤ oldCorrection K v h (beforeFirst q a (l j)) ∧
      oldCorrection K v h (beforeFirst q a (l j)) ≤ oldCorrection K v h (p (j+1)) := by
    intro a
    have ⟨f,b⟩ := corrections kp ku v h a (l j) (r j)
    have ⟨u,w⟩ := ok j hj
    change d≤first a (l j) at u
    change d≤second q a (l j) (r j) at w
    change oldCorrection K v h (beforeFirst q a (l j))=oldCorrection K v h a-
      (K*v+h)*first a (l j) at f
    change oldCorrection K v h (p (j+1))=oldCorrection K v h (beforeFirst q a (l j))-
      (K*v-h)*second q a (l j) (r j) at b
    constructor
    · nlinarith only [f,mul_le_mul_of_nonneg_right one (dn.trans u),mul_le_mul_of_nonneg_left u cn]
    · have n := mul_nonpos_of_nonpos_of_nonneg (two.trans (neg_nonpos.mpr cn)) (dn.trans w)
      linarith only [b,n]
  have dom (j : ℕ) (hj : j≤J) : oldCorrection K v h s ≤ oldCorrection K v h (p j) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have ⟨u,v'⟩ := step j (by omega)
      linarith only [ih (by omega),u,v',mul_nonneg cn dn]
  intro j hj q' a base
  have ⟨u,v'⟩ := step j hj
  change base+cross*d ≤ raw+oldCorrection K v h (beforeFirst q (p j) (l j)) ∧
      base+cross*d ≤ raw+oldCorrection K v h (p (j+1))
  dsimp only [base]
  constructor <;> linarith only [dom j hj.le,u,v']

end
end LongTails.Proofs.SeparableLogisticNestedPair

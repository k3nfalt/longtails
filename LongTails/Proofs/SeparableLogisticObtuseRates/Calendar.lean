import Mathlib

namespace LongTails.Proofs.SeparableLogisticObtuseRates

section
open Real
namespace CreditDyadicTree
noncomputable section
def logMass (x m:ℝ):ℝ:=max 0 (log (max 1 (x/m)))

lemma massMono {x y m:ℝ}(mp:0 < m)(xy:x≤y):logMass x m≤logMass y m:=by
  apply max_le_max_left
  apply log_le_log (zero_lt_one.trans_le (le_max_left ..))
  exact max_le_max_left _ (div_le_div_of_nonneg_right xy mp.le)

lemma budgetDrop {x y m d:ℝ}(mp:0 < m)(big:2*m≤x)(_yp:0≤y)(dp:0<d)(du:d≤1/4)
    (small:y≤(1-d)*x) : logMass y m+d≤logMass x m:=by
  have xp:0<x:=by linarith
  have rat:2≤x/m:=(le_div_iff₀ mp).mpr big
  have ratp:0<x/m:=by positivity
  have two:log 2≤log (x/m):=log_le_log (by norm_num) rat
  have rhs:0≤log (x/m)-d:=by linarith only [two,du,log_two_gt_d9]
  have oned:0<1-d:=by linarith
  have ratio:y/m≤(1-d)*(x/m):=by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right small mp.le
  have bound:log (max 1 (y/m))≤log (x/m)-d:=by
    rcases le_total (y/m) 1 with h|h
    · simpa only [max_eq_left h,log_one] using rhs
    · rw [max_eq_right h]
      have r:=log_le_log (zero_lt_one.trans_le h) ratio
      rw [log_mul oned.ne' ratp.ne'] at r
      linarith only [r,log_le_sub_one_of_pos oned]
  unfold logMass
  rw [max_eq_right (show 1≤x/m by linarith only [rat])]
  have left:max 0 (log (max 1 (y/m)))≤log (x/m)-d:=max_le rhs bound
  linarith only [left,le_max_right 0 (log (x/m))]

end
end CreditDyadicTree
end

section
open Real CreditDyadicTree
noncomputable section
namespace AdaptiveClock
private lemma increment (n:ℕ) {x d:ℝ} (xp:0≤x) (dp:0≤d) :
    x^(n+1)+(n+1:ℕ)*d*x^n≤(x+d)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have pos:0≤x+d:=add_nonneg xp dp
    have v:=mul_le_mul_of_nonneg_right ih pos
    have e:0≤(n+1:ℕ)*d^2*x^n:=by positivity
    push_cast at *
    rw [pow_succ (x+d) (n+1)]
    simp only [pow_succ] at *
    nlinarith only [v,e]

private lemma layer {n:ℕ}{v p x d:ℝ}(vp:0≤v)(pp:0≤p)(xp:0≤x)(dp:0≤d)(fee:2≤d*v) :
    v*p*x^(n+1)/((n:ℝ)+1)/(n.factorial:ℝ)+2*(p*x^n/(n.factorial:ℝ))≤
      v*p*(x+d)^(n+1)/((n:ℝ)+1)/(n.factorial:ℝ):=by
  have b:=mul_le_mul_of_nonneg_left (increment n xp dp) (mul_nonneg vp pp)
  have z:=mul_le_mul_of_nonneg_right fee (show 0≤((n:ℝ)+1)*p*x^n by positivity)
  push_cast at b
  have fp:0<(n.factorial:ℝ):=by positivity
  have en:0<(n:ℝ)+1:=by positivity
  field_simp
  nlinarith only [b,z]


variable {I:Type*} [DecidableEq I]
omit [DecidableEq I] in
def bound (F:Finset I)(Q:Finset I→ℝ)(x:ℝ):ℝ := Q F*x^F.card/F.card.factorial
omit [DecidableEq I] in
lemma floorOne {F:Finset I}{Q:Finset I→ℝ}{x:ℝ}(c:1≤Q F)(xp:0≤x)(size:(F.card:ℝ)≤x):
    1≤bound F Q x:=by
  have fac:(F.card.factorial:ℝ)≤(F.card:ℝ)^F.card:=by exact_mod_cast Nat.factorial_le_pow F.card
  rw [bound,le_div_iff₀ (by positivity),one_mul]
  exact (fac.trans (pow_le_pow_left₀ (by positivity) size _)).trans (le_mul_of_one_le_left (pow_nonneg xp _) c)
lemma step {F:Finset I}{Q:Finset I→ℝ}{i:I}{x d:ℝ}(fi:i∈F)(qp:∀F,1≤Q F)(dp:0<d)(xp:0≤x)
    (size:((F.erase i).card:ℝ)≤x)(fee:2*Q (F.erase i)≤d*Q F):
    bound F Q x+1+bound (F.erase i) Q x≤bound F Q (x+d):=by
  let E:=F.erase i
  have cap:=floorOne (qp E) xp size
  have cnt:F.card=E.card+1:=by dsimp only [E];rw [Finset.card_erase_of_mem fi];have:=Finset.card_pos.mpr ⟨i,fi⟩;omega
  have pp:0<Q E:=zero_lt_one.trans_le (qp E)
  have cmp:2≤d*(Q F/Q E):=by rw [mul_div_assoc',le_div_iff₀ pp];exact fee
  have lev:=layer (n:=E.card) (div_nonneg (zero_le_one.trans (qp F)) pp.le) pp.le xp dp.le cmp
  rw [div_mul_cancel₀ _ pp.ne'] at lev
  change bound F Q x+1+bound E Q x≤bound F Q (x+d)
  apply (show bound F Q x+1+bound E Q x≤bound F Q x+2*bound E Q x by linarith only [cap]).trans
  unfold bound
  rw [cnt,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  simpa only [div_div] using lev
omit [DecidableEq I] in
lemma monoBound {F:Finset I}{Q:Finset I→ℝ}{x y:ℝ}
    (pos:1≤Q F)(xp:0≤x)(xy:x≤y):bound F Q x≤bound F Q y:=by
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp xy _)
    (zero_le_one.trans pos)) (Nat.cast_nonneg _)
lemma elapsed (n:ℕ)(M:ℕ→ℝ)(clock:ℕ→ℕ)(δ:Finset I→I→ℝ)(charge:Finset I→ℝ)(good:Finset I→ℕ→ℕ→Prop)
    (mono:Monotone M)(tick:∀t,clock (t+1)≤clock t+1)
    (dp:∀F i,0<δ F i)(du:∀F i,δ F i≤1/4)(cp:∀F,1≤charge F)(fee:∀F,∀i∈F,2*charge (F.erase i)≤δ F i*charge F)
    {m:ℝ}(mp:0 < m)(live:∀s e,s≤e→m*((clock e:ℝ)-clock s)≤M e-M s)
    (skip:∀F s e,s<e→ good F s e→ good F (s+1) e)
    (split:∀F s e,s≤e→ good F s e→clock s<clock (s+1)→clock s+2≤clock e→
      ∃i∈F,∃t,s≤t ∧ t<e ∧ M t-M s≤(1-δ F i)*(M e-M s) ∧
          M e-M (t+1)≤δ F i*(M e-M s) ∧ good F s t ∧ good (F.erase i) (t+1) e):
    ∀F s e,s≤e→ good F s e→F.card≤n→(clock e:ℝ)-clock s≤
      bound F charge ((n:ℝ)+logMass (M e-M s) m):=by
  have aux:(z:ℕ)→∀F s e,e-s=z→s≤e→ good F s e→F.card≤n→(clock e:ℝ)-clock s≤
      bound F charge ((n:ℝ)+logMass (M e-M s) m):=by
    intro z;induction z using Nat.strong_induction_on with | h z ih=>
     intro F s e len se gg sz
     have ge(x):0≤logMass x m:=le_max_left ..
     have szr:(F.card:ℝ)≤n:=by exact_mod_cast sz
     by_cases many:clock s+2≤clock e
     · by_cases first:clock s<clock (s+1)
       case neg =>
         have ss:s<e:=lt_of_le_of_ne se (fun he=>by rw [he] at many;omega)
         have sub:=ih (e-(s+1)) (by omega) F (s+1) e rfl ss (skip F s e ss gg) sz
         have ml:=massMono mp (sub_le_sub_left (mono (Nat.le_succ s)) (M e))
         have v:=sub.trans (monoBound (cp _) (add_nonneg (Nat.cast_nonneg n) (ge _)) (add_le_add_right ml (n:ℝ)))
         have c':(clock (s+1):ℝ)≤clock s:=by exact_mod_cast le_of_not_gt first
         linarith only [v,c']
       obtain ⟨i,fi,t,st,te,lft,rgt,ok1,ok2⟩:=split F s e se gg first many
       have big:2*m≤M e-M s:=by
         have two:(clock s:ℝ)+2≤clock e:=by exact_mod_cast many
         nlinarith only [live s e se,mul_le_mul_of_nonneg_left two mp.le]
       have dl:=budgetDrop mp big (sub_nonneg.mpr (mono st)) (dp F i) (du F i) lft
       have other:M e-M (t+1)≤(1-δ F i)*(M e-M s):=rgt.trans (mul_le_mul_of_nonneg_right (by linarith only [du F i]) (sub_nonneg.mpr (mono se)))
       have dr:=budgetDrop mp big (sub_nonneg.mpr (mono te)) (dp F i) (du F i) other
       let X:=(n:ℝ)+logMass (M e-M s) m-δ F i
       have nl:(n:ℝ)≤X:=by dsimp [X];linarith only [dl,ge (M t-M s)]
       have xp:0≤X:=(Nat.cast_nonneg n).trans nl
       have ll:=ih (t-s) (by omega) F s t rfl st ok1 sz
       have sz2:(F.erase i).card≤n:=(Finset.card_le_card (Finset.erase_subset ..)).trans sz
       have rr:=ih (e-(t+1)) (by omega) (F.erase i) (t+1) e rfl te ok2 sz2
       have left:=ll.trans (monoBound (cp _) (add_nonneg (Nat.cast_nonneg n) (ge _)) (show (n:ℝ)+logMass (M t-M s) m≤X by dsimp [X];linarith only [dl]))
       have right:=rr.trans (monoBound (cp _) (add_nonneg (Nat.cast_nonneg n) (ge _)) (show (n:ℝ)+logMass (M e-M (t+1)) m≤X by dsimp [X];linarith only [dr]))
       have sc:((F.erase i).card:ℝ)≤X:=(show ((F.erase i).card:ℝ)≤n by exact_mod_cast sz2).trans nl
       have pay:=step fi cp (dp F i) xp sc (fee F i fi)
       have atTime:(clock (t+1):ℝ)≤(clock t:ℝ)+1:=by exact_mod_cast tick t
       rw [show X+δ F i=(n:ℝ)+logMass (M e-M s) m by dsimp [X];ring] at pay
       linarith only [left,right,pay,atTime]
     · have tiny:(clock e:ℝ)≤(clock s:ℝ)+1:=by exact_mod_cast (show clock e≤clock s+1 by omega)
       exact (show (clock e:ℝ)-clock s≤1 by linarith only [tiny]).trans (floorOne (cp _) (add_nonneg (Nat.cast_nonneg n) (ge _)) (by linarith only [szr,ge (M e-M s)]))
  exact fun F s e se gg sz=>aux (e-s) F s e rfl se gg sz
end AdaptiveClock
end
end

end LongTails.Proofs.SeparableLogisticObtuseRates

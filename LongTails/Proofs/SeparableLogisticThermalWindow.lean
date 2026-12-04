import LongTails.Proofs.SeparableLogisticThermalContact
import LongTails.Proofs.SeparableLogisticTriplePair

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalWindow

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B m b : ℝ}

lemma contact (z : Rows x g) (e : Fin 3≃ι) (bp : 0<B) (gp : 0≤g) (mp : 0<m) (lo : 0<b)
    (short : b≤z.l (e 0) ∧ b≤z.l (e 1)) (s k : ℕ)
    (clean : ∀ j<k,0≤z.score B (s+j) (e 0))
    (active : ∀ j<k,m≤∑ i,weight x B (s+j) i)
    (cold : ∀ j<k,weight x B (s+j) (e 2)≤b*m/16)
    (long : 1+8/(m*B*b^2)<(k:ℝ)) :
    ∃ j<k,b*m/16≤z.l (e 1)*weight x B (s+j) (e 1) := by
  by_contra! none
  let a := z.l (e 0)
  let v (j : ℕ) := B*a*z.score B (s+j) (e 0)
  let q (j : ℕ) (i : Fin 3) := weight x B (s+j) (e i)
  have ap : 0<a := lo.trans_le short.1
  have bm : b≤1 := short.1.trans (z.len _).2
  have qn (j : ℕ) (i : Fin 3) : 0≤q j i := Real.sigmoid_nonneg _
  have ident (j : ℕ) : Real.sigmoid (-(v j))=q j 0 := by
    dsimp only [v,q,a,Rows.score,weight]
    rw [z.decomp (e 0),real_inner_smul_right,mul_assoc]
  have first (j : ℕ) (hj : j<k) : m/2≤q j 0 := by
    have one : q j 1≤m/16 := by
      have under := mul_le_mul_of_nonneg_right short.2 (qn j 1)
      apply (le_of_mul_le_mul_left _ lo)
      change b*q j 1≤b*(m/16)
      linarith only [under,none j hj]
    have all := active j hj
    rw [sum_three e] at all
    change m≤q j 0+q j 1+q j 2 at all
    have two := cold j hj
    change q j 2≤b*m/16 at two
    nlinarith only [all,one,two,mul_le_mul_of_nonneg_right bm mp.le,mp]
  have moves (j : ℕ) (hj : j<k) : B*a^2*q j 0/2≤v (j+1)-v j := by
    let t := s+j
    have move := score_change z B t (t+1) (e 0)
    rw [sum_three e,real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at move
    have equation (i : Fin 3) : mass z B t (t+1) (e i)=z.l (e i)*q j i := by
      simp [mass,coeff,Finset.sum_range_succ,q,t,mul_comm]
    simp only [equation] at move
    have floor (i : Fin 3) := mul_le_mul_of_nonneg_left (abs_le.mp (corr z (e i) (e 0))).1
      (mul_nonneg (gp.trans (z.len (e i)).1) (qn j i))
    have third := mul_le_of_le_one_left (qn j 2) (z.len (e 2)).2
    have drift : a*q j 0/2 ≤ z.score B (t+1) (e 0)-z.score B t (e 0) := by
      have self := mul_le_mul_of_nonneg_left (first j hj) ap.le
      have scale := mul_le_mul_of_nonneg_right short.1 mp.le
      change z.score B (t+1) (e 0)-z.score B t (e 0)=a*q j 0+_+_ at move
      change b*m≤a*m at scale
      have cool := cold j hj
      have miss := none j hj
      change q j 2≤b*m/16 at cool
      change z.l (e 1)*q j 1<b*m/16 at miss
      linarith only [move,floor 1,floor 2,third,cool,miss,self,scale,mul_pos lo mp]
    have eq : v (j+1)-v j=B*a*(z.score B (t+1) (e 0)-z.score B t (e 0)) := by
      dsimp only [v,t];rw [Nat.add_assoc];ring
    rw [eq]
    convert mul_le_mul_of_nonneg_left drift (mul_pos bp ap).le using 1; ring
  have bound := SeparableLogisticThermalContact.singleton bp ap (by positivity : 0<m/2) k v
    (fun j hj => mul_nonneg (mul_pos bp ap).le (clean j hj))
    (fun j hj => (ident j).symm ▸ first j hj) (by intro j hj;rw [ident];exact moves j hj)
  have cmp : 4/(m/2*B*a^2)≤8/(m*B*b^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have sq := pow_le_pow_left₀ lo.le short.1 2
    change b^2≤a^2 at sq
    nlinarith only [mul_le_mul_of_nonneg_left sq (mul_pos mp bp).le]
  linarith only [bound,cmp,long]

end LongTails.Proofs.SeparableLogisticThermalWindow

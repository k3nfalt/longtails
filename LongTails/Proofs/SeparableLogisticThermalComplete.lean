import LongTails.Proofs.SeparableLogisticThermalSlow

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalComplete

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalModel SeparableLogisticThermalMicro SeparableLogisticThermalRegion
open SeparableLogisticThermalExcursion
open SeparableLogisticThermalPure (width)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g y B m θ τ : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma charge (F : Model z y B m θ τ) (X : Return z e y B m θ τ s T) :
    let P := total x B s
    let Q := total x B (s+(T+width g))-P
    P*(T+width g:ℕ)≤2^35*(y^64)^2*Q := by
  intro P Q
  let b := z.l (e 1)
  let δ := SeparableLogisticTriplePair.angle z e
  let J := width b
  let S := X.segment
  let W := ∑ i,z.w i
  have gy : 0<y := by linarith only [F.large]
  have y1 : 1≤y := by linarith only [F.large]
  have cp := pow_pos gy 64
  have pp := (payment F X).1
  obtain ⟨Pp,all,qn,qu⟩ := payment F X
  change P≤2*y^64*Q at all
  change 0≤Q at qn
  have R := durations F e
  have lim := R.2.2.2
  have base : P*(width g:ℝ)≤264*(y^64)^2*Q := by
    nlinarith only [mul_le_mul_of_nonneg_left lim Pp.le,mul_le_mul_of_nonneg_right all cp.le]
  have Wp := weights F
  have dp := S.angle
  obtain ⟨_,geometry,_⟩ := SeparableLogisticThermalModel.angle F e
  have small := coarse F X
  have before : ∀ j<T,weight x B (s+j) (e 2)≤θ := by
    obtain ⟨h,lo,_,_,_,quiet⟩ := X.next
    exact fun j hj => quiet _ (by omega) (by omega)
  have price {p : ℝ} (pl : 1/y^4≤p) (pitch : -p≤⟪z.e (e 0),z.e (e 1)⟫)
      (fast : ∀ j<T/J,p*P≤8*W*pairScore z e B (s+J*j)) : P*T≤2^16*(y^64)^2*Q := by
    have cut := light F X.slice
    have cmp := mul_le_mul_of_nonneg_right pl Pp.le
    have f := SeparableLogisticThermalFast.count F S Pp pl pitch (by
      change 64*W*τ≤P/y^4 at cut;rw [show P/y^4=(1/y^4)*P by ring] at cut;exact cut.trans cmp) before fast
    have sub := sub_le_sub_right (total_mono x B (show s+T≤s+(T+width g) by omega)) P
    change _≤Q at sub
    nlinarith only [f,base,mul_le_mul_of_nonneg_left sub (by positivity : 0≤(y^64)^2),mul_nonneg (sq_nonneg (y^64)) qn]
  have location {j : ℕ} (jk : j<T/J) : J*j<T := by
    have div := Nat.mul_div_le T J
    exact (Nat.mul_lt_mul_of_pos_left jk R.1).trans_le div
  have total : P*T≤2^33*(y^64)^2*Q := by
    by_cases broad : 1/y^8≤b
    · by_cases far : 1/2≤δ
      · have pay : P≤8*δ*y^64*Q := by
          nlinarith only [all,mul_le_mul_of_nonneg_right far (mul_nonneg cp.le qn),mul_nonneg cp.le qn]
        have a := SeparableLogisticThermalScaling.broad F.large broad dp Pp qn (Nat.cast_nonneg T) small pay
        nlinarith only [a,mul_nonneg (sq_nonneg (y^64)) qn]
      have inv : 1/y^4≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ y1)
      by_cases slow : ∃ j<T/J,8*W*pairScore z e B (s+J*j)≤P
      · obtain ⟨j,hj,low⟩ := slow
        have pay := SeparableLogisticThermalSlow.large_pair F X (location hj) (not_le.mp far).le low
        have a := SeparableLogisticThermalScaling.broad F.large broad dp Pp qn (Nat.cast_nonneg T) small pay
        nlinarith only [a,mul_nonneg (sq_nonneg (y^64)) qn]
      · push Not at slow
        have a := price inv (abs_le.mp (corr z (e 0) (e 1))).1 (fun j hj => by simpa using (slow j hj).le)
        nlinarith only [a,mul_nonneg (sq_nonneg (y^64)) qn]
    let p := -⟪z.e (e 0),z.e (e 1)⟫
    have pitch : ⟪z.e (e 0),z.e (e 1)⟫= -p := (neg_neg _).symm
    by_cases has : 1/y^4≤p
    · by_cases slow : ∃ j<T/J,8*W*pairScore z e B (s+J*j)≤p*P
      · obtain ⟨j,hj,lv⟩ := slow
        have pay := SeparableLogisticThermalSlow.short_pair F X (location hj) has pitch lv
        have a := SeparableLogisticThermalScaling.short F.large (not_le.mp broad).le has geometry Pp qn (Nat.cast_nonneg T) small pay
        nlinarith only [a,mul_nonneg (sq_nonneg (y^64)) qn]
      · push Not at slow
        have a := price has pitch.ge (fun j hj => (slow j hj).le)
        nlinarith only [a,mul_nonneg (sq_nonneg (y^64)) qn]
    let α := 1/y^4
    obtain ⟨gp,gu,Bp,mp,mu,cal,_,_⟩ := signs F
    have N := SeparableLogisticThermalParameters.noise F.large F.low
    have ap : 0<α := N.2.2.2.2.2.1
    have au : α≤1/64 := N.2.2.2.2.2.2
    have cmp : -α≤⟪z.e (e 0),z.e (e 1)⟫ := by dsimp only [p,α] at has ⊢;linarith only [not_le.mp has]
    have cap := (total_mono x B (show s+T≤s+(T+width g) by omega)).trans X.slice.bound
    have non : 0≤total x B (s+T) := Finset.sum_nonneg fun i _ => coeff_nonneg _ _ _ _
    have clock := SeparableLogisticThermalPolynomial.clock F.large (gp.trans_le (z.len (e 1)).1) (z.len (e 1)).2 Bp F.high cal non cap
    have quick := SeparableLogisticThermalWeakPair.time S cal mu ap au cmp (fun j hj => by
      nlinarith only [before j hj,(tiny F b (z.len _).1).2]) 512 clock
    have capT : (T:ℝ)≤2^25*y^64 := by
      norm_num only [Nat.cast_ofNat] at quick
      calc
        (T:ℝ)≤(2*y^64)*(δ*b^2*T) := by
          change 1≤2*y^64*(δ*b^2) at geometry
          linarith only [mul_le_mul_of_nonneg_right geometry (Nat.cast_nonneg T (α:=ℝ))]
        _≤(2*y^64)*8404992 := mul_le_mul_of_nonneg_left quick (by positivity)
        _≤_ := by nlinarith only [cp]
    nlinarith only [mul_le_mul_of_nonneg_left capT Pp.le,mul_le_mul_of_nonneg_right all cp.le,mul_nonneg (sq_nonneg (y^64)) qn]
  rw [Nat.cast_add]
  nlinarith only [total,base,mul_nonneg (sq_nonneg (y^64)) qn]

end LongTails.Proofs.SeparableLogisticThermalComplete

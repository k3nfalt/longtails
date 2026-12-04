import LongTails.Proofs.SeparableLogisticThermalMicro

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalFast

open SeparableLogisticTriplePair SeparableLogisticTripleScores SeparableLogisticTrajectory
open SeparableLogisticThermalRegion SeparableLogisticThermalModel SeparableLogisticThermalMicro
open SeparableLogisticThermalPure (width)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g y B m θ τ p P : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma cost (F : Model z y B m θ τ) (S : Segment z e B m s T) (_Ppos : 0<P)
    (pl : 1/y^4≤p) (pitch : -p≤⟪z.e (e 0),z.e (e 1)⟫)
    (long : 1+8/(m*B*(z.l (e 1))^2)<(T:ℝ)) (cut : 64*(∑ i,z.w i)*τ≤p*P)
    (high : p*P≤8*(∑ i,z.w i)*pairScore z e B s)
    (quiet : ∀ j<T,weight x B (s+j) (e 2)≤θ) :
    P≤32*y^64*(total x B (s+T)-total x B s) := by
  have yp : 0<y := by linarith only [F.large]
  have pp := (by positivity : 0<1/y^4).trans_le pl
  have W := weights F
  have tn := (signs F).2.2.2.2.2.2.2
  obtain ⟨t,st,tu,ht⟩ := touches F S long (i:=0) (by decide)
  obtain ⟨h,sh,hu,hh⟩ := touches F S long (i:=1) (by decide)
  have co := SeparableLogisticThermalCoverage.pair z e S.positive.le pp.le pitch ⟨t,st,tu.le,ht⟩ ⟨h,sh,hu.le,hh⟩
  have fr := leak F S pl quiet
  have non : 0≤mass z B s (s+T) (e 2) := mul_nonneg (sub_nonneg.mpr (coeff_mono x B _ (Nat.le_add_right s T)))
    (S.positive.le.trans (z.len _).1)
  have raw := SeparableLogisticTrajectory.total_mono x B (Nat.le_add_right s T)
  have used : z.used B (s+T)-z.used B s≤total x B (s+T)-total x B s := by
    dsimp only [Rows.used,total];rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [←sub_mul]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (coeff_mono x B i (Nat.le_add_right s T))) (z.len i).2
  let d := total x B (s+T)-total x B s
  have cap : pairScore z e B s≤2*τ+3*(p*d) := by
    change _≤p*d at fr
    change _≤d at used
    nlinarith only [co,fr,mul_nonneg pp.le non,mul_le_mul_of_nonneg_left used pp.le]
  have first := mul_le_mul_of_nonneg_left cap W.1
  have pay : 0≤d := sub_nonneg.mpr raw
  have upper := mul_le_mul_of_nonneg_right W.2 (mul_nonneg pp.le pay)
  apply (mul_le_mul_iff_right₀ pp).mp
  change p*P≤p*(32*y^64*d)
  nlinarith only [high,cut,first,upper]

lemma count (F : Model z y B m θ τ) (S : Segment z e B m s T) (pp : 0<P)
    (pl : 1/y^4≤p) (pitch : -p≤⟪z.e (e 0),z.e (e 1)⟫)
    (cut : 64*(∑ i,z.w i)*τ≤p*P) (quiet : ∀ j<T,weight x B (s+j) (e 2)≤θ)
    (high : ∀ j<T/width (z.l (e 1)),p*P≤8*(∑ i,z.w i)*pairScore z e B (s+width (z.l (e 1))*j)) :
    P*T≤2^14*(y^64)^2*(total x B (s+T)-total x B s)+P*(width g:ℝ) := by
  let J := width (z.l (e 1))
  let k := T/J
  obtain ⟨jp,long,limit,upper⟩ := durations F e
  change 0<J at jp
  have room : J*k≤T := Nat.mul_div_le T J
  have pay (i : ℕ) (ik : i≤k) :
      P*i≤32*y^64*(total x B (s+J*i)-total x B s) := by
    induction i with
    | zero => simp
    | succ j ih =>
      have h : J*j+J≤T := by rw [←Nat.mul_succ];exact (Nat.mul_le_mul_left J ik).trans room
      have seg := restrict S h
      have unit := cost F seg pp pl pitch long cut (high j (show j<k from ik)) (by
        intro n nj;rw [Nat.add_assoc];exact quiet (J*j+n) (by omega))
      rw [Nat.cast_succ,Nat.mul_succ,←Nat.add_assoc]
      linarith only [unit,ih (by omega)]
  have last := pay k le_rfl
  have eq := Nat.mod_add_div T J
  have rem := Nat.mod_lt T jp
  have bound : T≤J*k+J := by dsimp only [k];omega
  have len : (T:ℝ)≤(J:ℝ)*k+J := by exact_mod_cast bound
  have y0 : 0<y := by linarith only [F.large]
  have jp' : (0:ℝ)≤J := Nat.cast_nonneg J
  have jlim : (J:ℝ)≤width g := by exact_mod_cast limit
  have ut := mul_le_mul_of_nonneg_left (total_mono x B (Nat.add_le_add_left room s)) (by positivity : 0≤32*y^64)
  let Q := total x B (s+T)-total x B s
  have qpos : 0≤Q := sub_nonneg.mpr (total_mono x B (Nat.le_add_right s T))
  have full : P*k≤32*y^64*Q := by dsimp only [Q];linarith only [last,ut]
  have grow := mul_le_mul_of_nonneg_left full jp'
  have cap := mul_le_mul_of_nonneg_right (jlim.trans upper) (by positivity : 0≤y^64*Q)
  change P*T≤2^14*(y^64)^2*Q+P*(width g:ℝ)
  nlinarith only [mul_le_mul_of_nonneg_left len pp.le,grow,cap,mul_le_mul_of_nonneg_left jlim pp.le,
    mul_nonneg (sq_nonneg (y^64)) qpos]

end LongTails.Proofs.SeparableLogisticThermalFast

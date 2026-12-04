import LongTails.Proofs.SeparableLogisticThermalExcursion

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalSlow

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalModel SeparableLogisticThermalRegion SeparableLogisticThermalExcursion
open SeparableLogisticThermalPure (width)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B y m θ τ : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma oriented (z : Rows x g) (e : Fin 3≃ι) {a h : ℕ} (gp : 0≤g) (le : a≤h)
    (dp : 0<SeparableLogisticTriplePair.angle z e) (du : SeparableLogisticTriplePair.angle z e≤1/2) (start : ∀ i,0≤z.score B a i)
    (finish : ∀ i,0≤z.score B h i) (hit : z.score B h (e 2)≤τ) (tn : 0≤τ)
    (light : 8*(∑ i,z.w i)*τ≤z.potential B a)
    (slow : 8*(∑ i,z.w i)*pairScore z e B a≤z.potential B a) :
    z.potential B a≤4*SeparableLogisticTriplePair.angle z e*(∑ i,z.w i)*(z.used B h-z.used B a) := by
  by_cases ord : ⟪z.e (e 2),z.e (e 0)⟫≤⟪z.e (e 2),z.e (e 1)⟫
  · exact SeparableLogisticThirdReturn.return_mass z gp e B τ le dp du ord start (finish _) hit tn light slow
  let v := SeparableLogisticThermalCut.flip e
  have r₀ : v 0=e 1 := SeparableLogisticThermalCut.flip_zero _
  have r₁ : v 1=e 0 := SeparableLogisticThermalCut.flip_one _
  have r₂ : v 2=e 2 := SeparableLogisticThermalCut.flip_two _
  have ang : SeparableLogisticTriplePair.angle z v=SeparableLogisticTriplePair.angle z e := by dsimp only [SeparableLogisticTriplePair.angle];rw [r₀,r₁,real_inner_comm]
  have pair : pairScore z v B a=pairScore z e B a := by dsimp only [pairScore];rw [r₀,r₁,add_comm]
  rw [←ang]
  exact SeparableLogisticThirdReturn.return_mass z gp v B τ le (ang ▸ dp) (ang ▸ du)
    (by rw [r₀,r₁,r₂];exact (not_le.mp ord).le) start (finish _) (r₂ ▸ hit) tn light (pair ▸ slow)

lemma bounds (F : Model z y B m θ τ) (X : Return z e y B m θ τ s T) {j : ℕ} (_jt : j<T) {p : ℝ}
    (pl : 1/y^4≤p) :
    8*(∑ i,z.w i)*τ≤p*z.potential B (s+j) := by
  have W := weights F
  have l := light F X.slice
  have yp : 0<y := by linarith only [F.large]
  have P := (payment F X).1
  have cmp := mul_le_mul_of_nonneg_right pl P.le
  have dp := (by positivity : 0<1/y^4).trans_le pl
  have pos := (signs F).2.2.2.2.2.2.2
  have big := (total_mono x B (Nat.le_add_right s j)).trans (F.dual _)
  rw [show total x B s/y^4=(1/y^4)*total x B s by ring] at l
  calc
    _≤64*(∑ i,z.w i)*τ := by nlinarith only [mul_nonneg W.1 pos]
    _≤_ := l.trans (cmp.trans (mul_le_mul_of_nonneg_left big dp.le))

lemma large_pair (F : Model z y B m θ τ) (X : Return z e y B m θ τ s T) {j : ℕ} (jt : j<T)
    (du : SeparableLogisticTriplePair.angle z e≤1/2) (slow : 8*(∑ i,z.w i)*pairScore z e B (s+j)≤total x B s) :
    total x B s≤8*SeparableLogisticTriplePair.angle z e*y^64*(total x B (s+(T+width g))-total x B s) := by
  let S := X.segment
  obtain ⟨h,ha,ht,hit,clean,_⟩ := X.next
  have y1 : 1≤y := by linarith only [F.large]
  have one : 1/y^4≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ y1)
  have base := (total_mono x B (Nat.le_add_right s j)).trans (F.dual _)
  have lim := bounds F X jt one
  rw [one_mul] at lim
  have got := oriented z e S.positive.le (show s+j≤h by omega) S.angle du (S.clean j jt)
    clean hit (signs F).2.2.2.2.2.2.2 lim (slow.trans base)
  have endTime : h≤s+(T+width g) := by omega
  have raw := (used (B:=B) z (show s+j≤h by omega)).trans
    (sub_le_sub (total_mono x B endTime) (total_mono x B (Nat.le_add_right s j)))
  let Q := total x B (s+(T+width g))-total x B s
  have qn : 0≤Q := sub_nonneg.mpr (total_mono x B (Nat.le_add_right s _))
  have W := weights F
  have cap := mul_le_mul_of_nonneg_left raw (by positivity [S.angle,W.1] : 0≤4*SeparableLogisticTriplePair.angle z e*(∑ i,z.w i))
  have scale := mul_le_mul_of_nonneg_right W.2 (mul_nonneg S.angle.le qn)
  change total x B s≤8*SeparableLogisticTriplePair.angle z e*y^64*Q
  change _≤4*SeparableLogisticTriplePair.angle z e*(∑ i,z.w i)*Q at cap
  nlinarith only [base,got,cap,scale,mul_nonneg (mul_nonneg S.angle.le (pow_nonneg (by linarith only [F.large] : 0≤y) 64)) qn]

lemma short_pair (F : Model z y B m θ τ) (X : Return z e y B m θ τ s T) {j : ℕ} (jt : j<T) {p : ℝ}
    (pl : 1/y^4≤p) (pitch : ⟪z.e (e 0),z.e (e 1)⟫= -p)
    (slow : 8*(∑ i,z.w i)*pairScore z e B (s+j)≤p*total x B s) :
    p*total x B s≤8*y^64*z.l (e 1)*(total x B (s+(T+width g))-total x B s) := by
  let S := X.segment
  obtain ⟨h,ha,ht,hit,clean,quiet⟩ := X.next
  have yp : 0<y := by linarith only [F.large]
  have pp := (by positivity : 0<1/y^4).trans_le pl
  have base := mul_le_mul_of_nonneg_left ((total_mono x B (Nat.le_add_right s j)).trans (F.dual _)) pp.le
  have gt := SeparableLogisticThermalTerminal.short z e (show s+j≤h by omega) S.positive S.floor pp pitch
    (S.clean j jt) (clean _) (signs F).2.2.2.2.2.2.2 hit (slow.trans base) (bounds F X jt pl)
    (SeparableLogisticThermalMicro.tiny F _ (z.len _).1).1 (fun a lo hi => quiet _ (by omega) hi)
    (by intro a lo hi;have act := X.slice.active (a-s) (by omega);rwa [Nat.add_sub_of_le (by omega : s≤a)] at act)
  have diff := sub_le_sub (total_mono x B (show h≤s+(T+width g) by omega)) (total_mono x B (Nat.le_add_right s j))
  have W := weights F
  have bp := S.positive.trans_le (z.len (e 1)).1
  let Q := total x B (s+(T+width g))-total x B s
  have qn : 0≤Q := sub_nonneg.mpr (total_mono x B (Nat.le_add_right s _))
  have price := mul_le_mul_of_nonneg_left diff (by positivity [W.1] : 0≤8*(∑ i,z.w i)*z.l (e 1))
  change _≤8*(∑ i,z.w i)*z.l (e 1)*Q at price
  change _≤8*y^64*z.l (e 1)*Q
  nlinarith only [base,gt,price,mul_le_mul_of_nonneg_right W.2 (mul_nonneg bp.le qn)]

end LongTails.Proofs.SeparableLogisticThermalSlow

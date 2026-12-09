import LongTails.Proofs.GaussNewton.ConvexComposite
import LongTails.Proofs.GaussNewton.ConvexRestarts
import LongTails.Proofs.GaussNewton.UpperPhases
import LongTails.Proofs.GaussNewton.LowerSpan

namespace GaussNewton.ConvexModels
open Set Metric Finset Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

omit [InnerProductSpace ℝ E] in
private theorem nearest {f : E → ℝ} (hc : Continuous f) (s : ℝ)
    (ne : ∃ z, f z = s) (x : E) :
    ∃ z, f z = s ∧ ‖z-x‖ = infDist x {z | f z = s} := by
  have hclosed : IsClosed {z | f z = s} := isClosed_eq hc continuous_const
  obtain ⟨z,hz,hd⟩ := hclosed.exists_infDist_eq_dist ne x
  exact ⟨z,hz,by simpa [dist_eq_norm,norm_sub_rev x z] using hd.symm⟩

theorem accelerated_distance_rate {f : E → ℝ} {m : E → E → ℝ} {L δ s : ℝ}
    {A : ℕ → ℝ} {x u y : ℕ → E} (hm : Model f m L δ) (hL : 0 < L) (hδ : 0 ≤ δ)
    (hr : Accelerated m (fun _ ↦ L) A x u y) (hc : Continuous f) (ne : ∃ z, f z = s) (k : ℕ) :
    let R := infDist (x 0) {z | f z = s}
    f (x (k+1))-s ≤ R^2/(2*A (k+1))+2*(k+1)*δ ∧
    R^2/(2*A (k+1)) ≤ 2*L*R^2/((k:ℝ)+2)^2 := by
  obtain ⟨z,hz,hd⟩ := nearest hc s ne (x 0)
  obtain ⟨hh,_⟩ := accelerated_rate hr (fun _ ↦ hL) hm hδ (fun _ ↦ le_rfl)
    (fun j ↦ hm.upper (y j) (x (j+1))) z k
  refine ⟨by simpa only [hz,hd] using hh,?_⟩
  have hA := weight_pos hr (fun _ ↦ hL) k
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_right (weights_growth hr (fun _ ↦ hL) (fun _ ↦ le_rfl) k)
    (sq_nonneg (infDist (x 0) {z | f z = s}))]

theorem plain_distance_rate {f : E → ℝ} {m : E → E → ℝ} {L s : ℝ} (hm : Model f m L 0)
    (hL : 0 < L) (x : ℕ → E) (hs : ∀ j, IsProx (m (x j)) (1/L) (x j) (x (j+1)))
    (hc : Continuous f) (ne : ∃ z, f z = s) (k : ℕ) :
    f (x (k+1))-s ≤ L*(infDist (x 0) {z | f z = s})^2/(2*((k:ℝ)+1)) := by
  obtain ⟨z,hz,hd⟩ := nearest hc s ne (x 0)
  simpa [hz,hd] using plain_rate hm hL x hs z k

theorem plain_sharp_complexity {f : E → ℝ} {m : E → E → ℝ} {L γ s ε : ℝ}
    (hm : Model f m L 0) (hL : 0 < L) (hγ : 0 < γ) (he : 0 < ε) (he2 : ε ≤ γ^2/(2*L))
    (hc : ConvexOn ℝ univ f) (ct : Continuous f) (ne : ∃ z, f z = s) (opt : ∀ x, s ≤ f x)
    (x : ℕ → E) (hs : ∀ j, IsProx (m (x j)) (1/L) (x j) (x (j+1)))
    (sharp : ∀ v, f v ≤ f (x 0) → γ*infDist v {z | f z = s} ≤ f v-s) (N : ℕ)
    (hN : 2*L*(f (x 0)-s)/γ^2+logb 2 (logb 2 (γ^2/(L*ε)))+2 ≤ N) : f (x N)-s ≤ ε := by
  let B := L/γ^2
  let D := fun i ↦ f (x i)-s
  have hB : 0 < B := div_pos hL (sq_pos_of_pos hγ)
  have hD (i) : 0 ≤ D i := sub_nonneg.mpr (opt _)
  have mono : Antitone D := antitone_nat_of_succ_le fun i ↦ by
    have h := plain_step hm hL (hs i) (x i)
    simp at h
    dsimp [D]
    nlinarith [mul_nonneg hL.le (sq_nonneg ‖x i-x (i+1)‖)]
  have hstep (i : ℕ) : (γ^2/L ≤ D i → D (i+1) ≤ D i-γ^2/(2*L)) ∧
      D (i+1) ≤ L/(2*γ^2)*(D i)^2 := by
    obtain ⟨z,hz,hd⟩ := nearest ct s ne (x i)
    have hh := sharp (x i) (by have hh := mono (Nat.zero_le i); dsimp [D] at hh; linarith)
    rw [←hd,←hz] at hh
    simpa only [hz,D] using sharp_plain_step hm hL hγ hc (hs i) hh
  have hprod : B*(γ^2/L) = 1 := by dsimp [B]; field_simp
  have heinv : 1/(B*ε) = γ^2/(L*ε) := by dsimp [B]; field_simp
  have heq : 2*(B*D 0) = 2*L*(f (x 0)-s)/γ^2 := by dsimp [B,D]; ring
  have h := Upper.norm_nd_budget (fun i ↦ B*D i) (fun i ↦ mul_nonneg hB.le (hD i))
    (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (mono hij) hB.le) (e := B*ε) (by positivity)
    (by
      dsimp [B]
      apply (mul_le_mul_of_nonneg_left he2 (div_nonneg hL.le (sq_nonneg γ))).trans_eq
      field_simp) (fun i hi ↦ ?_) (fun i _ ↦ ?_) N (by
      simpa only [heq,heinv] using hN)
  · exact le_of_mul_le_mul_left h hB
  · have hd : γ^2/L ≤ D i := by apply le_of_mul_le_mul_left (a := B) _ hB; linarith
    have hh := mul_le_mul_of_nonneg_left ((hstep i).1 hd) hB.le
    have hb : B*(γ^2/(2*L)) = 1/2 := by dsimp [B]; field_simp
    nlinarith only [hh,hb]
  · have hh := mul_le_mul_of_nonneg_left (hstep i).2 hB.le
    have heq : B*(L/(2*γ^2)*(D i)^2) = (B*D i)^2/2 := by dsimp [B]; ring
    exact hh.trans_eq heq

structure Restarted (f : E → ℝ) (m : E → E → ℝ) (L s : ℝ)
    (z : ℕ → E) (cost : ℕ → ℕ) (x u y : ℕ → ℕ → E) (A : ℕ → ℕ → ℝ) : Prop where
  run : ∀ j, Accelerated m (fun _ ↦ L) (A j) (x j) (u j) (y j)
  initial : ∀ j, x j 0 = z j
  next : ∀ j, x j (cost j) = z (j+1)
  positive : ∀ j, 0 < cost j
  accept : ∀ j, f (z (j+1))-s ≤ (f (z j)-s)/2
  earlier : ∀ j i, 0 < i → i < cost j → (f (z j)-s)/2 < f (x j i)-s

theorem level_restart_complexity {f : E → ℝ} {m : E → E → ℝ} {L γ s ε : ℝ} {z : ℕ → E}
    {cost : ℕ → ℕ} {x u y : ℕ → ℕ → E} {A : ℕ → ℕ → ℝ}
    (hm : Model f m L 0) (hL : 0 < L) (hγ : 0 < γ) (he : 0 < ε) (he' : ε ≤ γ^2/(2*L))
    (ct : Continuous f) (ne : ∃ w, f w = s) (opt : ∀ w, s ≤ f w)
    (sharp : ∀ v, f v ≤ f (z 0) → γ*infDist v {w | f w = s} ≤ f v-s)
    (r : Restarted f m L s z cost x u y A) :
    ∃ j : ℕ, f (z j)-s ≤ ε ∧ ((∑ i ∈ range j, cost i : ℕ):ℝ) ≤
      (4+2*sqrt 2)*sqrt (L*(f (z 0)-s)/γ^2)+logb 2 (logb 2 (γ^2/(L*ε)))+1 := by
  let B := L/γ^2
  let D := fun j ↦ f (z j)-s
  let q := fun j ↦ B*D j
  have hB : 0 < B := div_pos hL (sq_pos_of_pos hγ)
  have hD (i) : 0 ≤ D i := sub_nonneg.mpr (opt _)
  have hmono : Antitone D := antitone_nat_of_succ_le fun i ↦ by
    have hh := r.accept i
    change D (i+1) ≤ D i/2 at hh
    linarith [hD i]
  have hq (i) : 0 ≤ q i := mul_nonneg hB.le (hD i)
  have hh (i) : q (i+1) ≤ q i/2 := by
    have h := mul_le_mul_of_nonneg_left (r.accept i) hB.le
    dsimp [q,D]; linarith only [h]
  have hstage (j) : cost j ≤ stageBudget (q j) ∧ (q j ≤ 1/4 → q (j+1) ≤ (q j)^2/2) := by
    obtain ⟨w,hw,hd⟩ := nearest ct s ne (z j)
    have hsh := sharp (z j) (by have he := hmono (Nat.zero_le j); dsimp [D] at he; linarith)
    rw [←hd,←hw,←r.initial] at hsh
    obtain ⟨⟨t,ht1,ht2,ht3⟩,hfirst⟩ := restart_stage hm hL hγ (r.run j) w hsh
    simp only [r.initial,hw] at ht2 ht3 hfirst
    have heq : L*(f (z j)-s)/γ^2 = q j := by dsimp [q,B,D]; ring
    rw [heq] at ht2
    have hcost : cost j ≤ stageBudget (q j) := by
      by_contra! h
      exact (not_lt_of_ge ht3) (r.earlier j t ht1 (ht2.trans_lt h))
    refine ⟨hcost,fun hl ↦ ?_⟩
    have h1 : cost j = 1 := le_antisymm
      (hcost.trans_eq ((stageBudget_spec (hq j)).2.2.2 hl)) (r.positive j)
    have he1 : x j 1 = z (j+1) := by simpa only [h1] using r.next j
    rw [he1] at hfirst
    apply (mul_le_mul_of_nonneg_left hfirst hB.le).trans_eq
    dsimp [q,B,D]
    ring
  have he2 : B*ε ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left he' hB.le).trans_eq ?_
    dsimp [B]; field_simp
  obtain ⟨j,hj,hcost⟩ := restarted_complexity q cost hq hh (fun i ↦ (hstage i).1)
    (fun i ↦ (hstage i).2) (show 0 < B*ε by positivity) he2
  refine ⟨j,le_of_mul_le_mul_left hj hB,hcost.trans_eq ?_⟩
  have heq : q 0 = L*(f (z 0)-s)/γ^2 := by dsimp [q,B,D]; ring
  have heinv : 1/(B*ε) = γ^2/(L*ε) := by dsimp [B]; field_simp
  rw [heq,heinv]

theorem level_projection {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → ℝ} {m : E → E → ℝ} {L s γ M : ℝ} (model : Model f m L 0)
    (hL : 0 ≤ L) (hγ : 0 < γ) (hM : 0 < M) (ct : Continuous f) (ne : ∃ w, f w = s)
    (x : E) (J : E →L[ℝ] H) (r : H) (h : H → ℝ) (hl : LipschitzWith 1 h)
    (hmodel : m x = linearModel h r J x) (touch : f x = h r) (bound : ‖J‖ ≤ M) :
    let S := {w | m x w ≤ s}
    let X := {w | f w = s}
    X ⊆ S ∧ ∃ p ∈ S, ‖x-p‖ = infDist x S ∧
      (∀ w ∈ X, ‖p-w‖^2 ≤ ‖x-w‖^2-‖p-x‖^2) ∧
      f p-s ≤ L/2*‖p-x‖^2 ∧ ‖p-x‖^2 ≤ (infDist x X)^2 ∧
      (γ*infDist p X ≤ f p-s → infDist p X ≤ L/(2*γ)*(infDist x X)^2) ∧
      (γ*infDist x X ≤ f x-s → (infDist p X)^2 ≤ (1-γ^2/M^2)*(infDist x X)^2) := by
  let S := {w | m x w ≤ s}
  have sub : {w | f w = s} ⊆ S := by
    intro w hw
    change m x w ≤ s
    change f w = s at hw
    exact (model.lower x w).trans_eq (by simpa only [add_zero] using hw)
  obtain ⟨w,hw,hd⟩ := nearest ct s ne x
  have hct : Continuous (m x) := by
    rw [hmodel]
    exact hl.continuous.comp (continuous_const.add (J.continuous.comp (continuous_id.sub continuous_const)))
  have hclosed : IsClosed S := isClosed_le hct continuous_const
  obtain ⟨p,hp,hdp⟩ := hclosed.exists_infDist_eq_dist ⟨w,sub hw⟩ x
  have hnear : ‖x-p‖ = ⨅ v : {v : E // m x v ≤ s}, ‖x-v.1‖ := by
    let z : {v : E // m x v ≤ s} := ⟨p,hp⟩
    have hne : Nonempty {v : E // m x v ≤ s} := ⟨z⟩
    refine le_antisymm (le_ciInf fun v ↦ ?_) (ciInf_le
      ⟨0,Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ z)
    have hh := infDist_le_dist_of_mem (x := x) (s := S) (y := v.1) v.2
    rw [hdp] at hh
    simpa only [dist_eq_norm] using hh
  have hlo : f x - m x p ≤ M*‖p-x‖ := by
    rw [hmodel,touch]
    have he := hl.dist_le_mul r (r+J (p-x))
    simp only [dist_eq_norm,NNReal.coe_one,one_mul] at he
    have hJ : ‖J (p-x)‖ ≤ M*‖p-x‖ := (J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
    apply (le_abs_self _).trans
    apply he.trans
    simpa [norm_sub_rev (J x) (J p)] using hJ
  obtain ⟨h1,h2,h3,h4⟩ := level_estimates model hL hγ hM hw hp hnear
    (by simpa only [norm_sub_rev x w] using hd)
  exact ⟨sub,p,hp,by simpa [dist_eq_norm] using hdp.symm,
    fun z hz ↦ level_fejer (model.convex x) hp hnear (sub hz),h1,h2,h3,fun hs ↦ h4 hs hlo⟩

omit [ProperSpace E] in

theorem weighted_average {m : E → E → ℝ} {L A : ℕ → ℝ} {x u y : ℕ → E}
    (r : Accelerated m L A x u y) (hL : ∀ i, 0 < L i) (k : ℕ) :
    A k • x k = ∑ i ∈ range k, weight (A i) (L i) • u (i+1) := by
  induction k with
  | zero => simp [r.zero]
  | succ k ih =>
    rw [sum_range_succ,←ih,r.average k,smul_add,smul_smul,smul_smul]
    have ha := weight_pos r hL k
    congr 1 <;> congr 1 <;> field_simp

omit [ProperSpace E] in

theorem accelerated_span {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] {m : E → E → ℝ} {L A : ℕ → ℝ}
    {x u y : ℕ → E} (r : Accelerated m L A x u y) (hL : ∀ i, 0 < L i)
    (J : E → E →L[ℝ] H) (F : E → H) (h : H → ℝ) (hc : ConvexOn ℝ univ h)
    (hm : ∀ z, m z = linearModel h (F z) (J z) z) (k : ℕ) :
    y k - x 0 ∈ Lower.seen (fun i w ↦ (J (y i)).toLinearMap.adjoint w) k := by
  let S := Lower.seen fun i w ↦ (J (y i)).toLinearMap.adjoint w
  have hS (i : ℕ) : S i ≤ S (i+1) := Submodule.span_mono (by
    rintro _ ⟨j,hj,w,hw⟩
    exact ⟨j,by omega,w,hw⟩)
  have hsum (j : ℕ) : A j/A (j+1)+weight (A j) (L j)/A (j+1)=1 := by
    rw [←add_div,←r.weights,div_self (weight_pos r hL j).ne']
  have affine {K : Submodule ℝ E} {v w : E} {a b : ℝ} (ha : a+b=1) (v' : v-x 0 ∈ K)
      (w' : w-x 0 ∈ K) : a • v+b • w-x 0 ∈ K := by
    have he : a • v+b • w-x 0 = a • (v-x 0)+b • (w-x 0) := by
      obtain rfl : b=1-a := by linarith
      module
    rw [he]
    exact K.add_mem (K.smul_mem _ v') (K.smul_mem _ w')
  have hv (j : ℕ) : x j-x 0 ∈ S j ∧ u j-x 0 ∈ S j := by
    induction j with
    | zero => simp [r.start]
    | succ j ih =>
      have hp := r.prox j
      rw [hm] at hp
      have hu := prox_range hc (weight_spec (weight_nonneg r hL j) (hL j)).1.le hp
      obtain ⟨w,hw⟩ := hu
      have hdiff : u (j+1)-u j ∈ S (j+1) := Submodule.subset_span ⟨j,by omega,w,hw⟩
      have hu' : u (j+1)-x 0 ∈ S (j+1) := by
        have he : u (j+1)-x 0 = (u (j+1)-u j)+(u j-x 0) := by abel
        rw [he]
        exact (S (j+1)).add_mem hdiff (hS _ ih.2)
      exact ⟨r.average j ▸ affine (hsum j) (hS _ ih.1) hu',hu'⟩
  rw [r.center k]
  exact affine (hsum k) (hv k).1 (hv k).2

omit [ProperSpace E] in

theorem exists_accelerated {m : E → E → ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 < L k)
    (solve : ∀ y v a, 0 < a → ∃ p, IsProx (m y) a v p) (w : E) :
    ∃ A x u y, x 0 = w ∧ Accelerated m L A x u y := by
  let A : ℕ → ℝ := Nat.rec 0 (fun k b ↦ b+weight b (L k))
  have hA (k) : 0 ≤ A k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih (weight_spec ih (hL k)).1.le
  let a (k) := weight (A k) (L k)
  let mix (k) (b c : E) := (A k/A (k+1)) • b + (a k/A (k+1)) • c
  let p (k) (s : E × E) := (solve (mix k s.1 s.2) s.2 (a k) (weight_spec (hA k) (hL k)).1).choose
  let update (k) (s : E × E) := (mix k s.1 (p k s),p k s)
  let trace : ℕ → E × E := Nat.rec (w,w) update
  refine ⟨A,fun k ↦ (trace k).1,fun k ↦ (trace k).2,fun k ↦ mix k (trace k).1 (trace k).2,rfl,
    ⟨rfl,rfl,fun _ ↦ rfl,fun _ ↦ rfl,?_,fun _ ↦ rfl⟩⟩
  exact fun k ↦ (solve _ _ _ (weight_spec (hA k) (hL k)).1).choose_spec

theorem exists_restarted {f : E → ℝ} {m : E → E → ℝ} {L γ s : ℝ} (w₀ : E)
    (hm : Model f m L 0) (hL : 0 < L) (hγ : 0 < γ)
    (solve : ∀ y v a, 0 < a → ∃ p, IsProx (m y) a v p)
    (ct : Continuous f) (ne : ∃ w, f w = s) (opt : ∀ w, s ≤ f w)
    (sharp : ∀ v, f v ≤ f w₀ → γ*infDist v {w | f w = s} ≤ f v-s) :
    ∃ z cost x u y A, z 0 = w₀ ∧ Restarted f m L s z cost x u y A := by
  classical
  let S := {v : E // f v ≤ f w₀}
  have starts (v : S) := exists_accelerated (fun _ ↦ hL) solve (v : E)
  choose A x u y hi hr using starts
  have reach (v : S) : ∃ k, 0 < k ∧ f (x v k)-s ≤ (f v-s)/2 := by
    obtain ⟨w,hw,hd⟩ := nearest ct s ne (v : E)
    have hs := sharp v v.property
    rw [←hd,←hw,←hi v] at hs
    obtain ⟨⟨n,hn,_,hh⟩,_⟩ := restart_stage hm hL hγ (hr v) w hs
    exact ⟨n,hn,by simpa [hi,hw] using hh⟩
  let count (v : S) := Nat.find (reach v)
  let next (v : S) : S := ⟨x v (count v),by
    have h := (Nat.find_spec (reach v)).2
    have hlevel := v.property
    have ho := opt (v : E)
    change f v ≤ f w₀ at hlevel
    change f (x v (Nat.find (reach v))) ≤ f w₀
    linarith⟩
  let path : ℕ → S := Nat.rec ⟨w₀,le_rfl⟩ (fun _ v ↦ next v)
  let z : ℕ → E := fun j ↦ (path j).val
  have init : z 0 = w₀ := rfl
  refine ⟨z, fun j ↦ count (path j),fun j ↦ x (path j),fun j ↦ u (path j),
    fun j ↦ y (path j),fun j ↦ A (path j),init,?_⟩
  refine ⟨fun j ↦ hr (path j),fun j ↦ hi (path j),fun _ ↦ rfl,
    fun j ↦ (Nat.find_spec (reach (path j))).1,?_,?_⟩
  · intro j
    exact (Nat.find_spec (reach (path j))).2
  intro j k hk hless
  exact lt_of_not_ge fun he ↦ Nat.find_min (reach (path j)) hless ⟨hk,he⟩

end GaussNewton.ConvexModels

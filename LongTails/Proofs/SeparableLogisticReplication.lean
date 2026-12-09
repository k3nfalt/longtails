import LongTails.Proofs.SeparableLogisticSimplexFrame
import LongTails.Proofs.SeparableLogisticInstances

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticComparator
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticReplication

variable {p p' : Params}

noncomputable def push (e : Fin p.n ↪ Fin p'.n) (x : Point p) : Point p' :=
  ∑ i,(x i) • base (e i)

noncomputable def pull (e : Fin p.n ↪ Fin p'.n) (w : Point p') : Point p :=
  WithLp.toLp 2 (fun i => w (e i))

lemma inner_push (e : Fin p.n ↪ Fin p'.n) (w : Point p') (x : Point p) :
    ⟪w,push e x⟫ = ⟪pull e w,x⟫ := by
  simp [push,pull,base,inner_sum,PiLp.inner_apply,mul_comm]

lemma pull_push (e : Fin p.n ↪ Fin p'.n) (x : Point p) : pull e (push e x)=x := by
  ext i
  change (push e x) (e i)=x i
  have hh := congrArg (fun w : Point p' => ⟪w,base (e i)⟫) (show push e x=∑ j,(x j) • base (e j) from rfl)
  simp only [sum_inner, real_inner_smul_left,base_inner] at hh
  simp [e.injective.eq_iff,base,EuclideanSpace.inner_single_right] at hh
  exact hh

lemma push_norm (e : Fin p.n ↪ Fin p'.n) (x : Point p) : ‖push e x‖=‖x‖ := by
  have hh := inner_push e (push e x) x
  rw [pull_push,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg x,norm_nonneg (push e x)]

lemma pull_norm (e : Fin p.n ↪ Fin p'.n) (x : Point p') : ‖pull e x‖ ≤ ‖x‖ := by
  have hh := real_inner_le_norm x (push e (pull e x))
  rw [inner_push,real_inner_self_eq_norm_sq,push_norm] at hh
  nlinarith [norm_nonneg x,norm_nonneg (pull e x)]

noncomputable def embed (e : Fin p.n ↪ Fin p'.n) : Point p →ₗᵢ[ℝ] Point p' where
  toFun := push e
  map_add' x y := by simp [push,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [push,Finset.smul_sum,smul_smul]
  norm_map' := push_norm e

noncomputable def data (D : Data p) (e : Fin p.n ↪ Fin p'.n) (π : Fin p'.n → Fin p.n) : Data p' :=
  ⟨fun i => embed e (D.x (π i)),fun i => D.positive (π i)⟩

lemma signed_data (D : Data p) (e : Fin p.n ↪ Fin p'.n) (π : Fin p'.n → Fin p.n) (i : Fin p'.n) :
    signed (data D e π) i=embed e (signed D (π i)) := by
  by_cases h : D.positive (π i)=true <;> simp [signed,data,h]

lemma radius_data (D : Data p) (e : Fin p.n ↪ Fin p'.n) {π : Fin p'.n → Fin p.n} (hπ : Function.Surjective π) :
    radius (data D e π) = radius D := by
  simp only [radius,data,LinearIsometry.norm_map]
  exact congrArg sSup (hπ.range_comp (fun i => ‖D.x i‖))

noncomputable def minScore (D : Data p) (w : Point p) : ℝ := ⨅ i,⟪w,signed D i⟫

lemma bound (D : Data p) :
    BddAbove (Set.range (fun u : {u : Point p // ‖u‖=1} => minScore D u.val)) := by
  refine ⟨radius D,?_⟩
  rintro y ⟨u,rfl⟩
  have hh := ciInf_le (Finite.bddBelow_range (fun j => ⟪u.val,signed D j⟫)) (0 : Fin p.n)
  exact hh.trans ((real_inner_le_norm _ _).trans (by simpa [u.property] using norm_signed_le D 0))

lemma minScore_ball (D : Data p) (hm : 0 ≤ margin D) (v : Point p) (hv : ‖v‖ ≤ 1) :
    minScore D v ≤ margin D := by
  by_cases hz : v=0
  · simpa [hz,minScore] using hm
  let w := ‖v‖⁻¹ • v
  have hp := norm_pos_iff.mpr hz
  have hw : ‖w‖=1 := by simp [w,norm_smul,hp.ne']
  have hs := le_ciSup (bound D) (⟨w,hw⟩ : {u : Point p // ‖u‖=1})
  change minScore D w ≤ margin D at hs
  have hex := Finset.exists_min_image (Finset.univ : Finset (Fin p.n)) (fun j => ⟪w,signed D j⟫) Finset.univ_nonempty
  obtain ⟨i,_,hi⟩ := hex
  have hl : ⟪w,signed D i⟫ ≤ minScore D w := le_ciInf (fun k => hi k (Finset.mem_univ k))
  have hu := (ciInf_le (Finite.bddBelow_range (fun j => ⟪v,signed D j⟫)) i)
  apply hu.trans
  have hh := hl.trans hs
  dsimp only [w] at hh; rw [real_inner_smul_left,← div_eq_inv_mul,div_le_iff₀ hp] at hh
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hv hm])

lemma minScore_data (D : Data p) (e : Fin p.n ↪ Fin p'.n) {π : Fin p'.n → Fin p.n} (hπ : Function.Surjective π)
    (w : Point p') : minScore (data D e π) w=minScore D (pull e w) := by
  simp only [minScore,signed_data,show ∀ x : Point p, (embed e) x=push e x from fun _ => rfl,inner_push]
  exact congrArg sInf (hπ.range_comp (fun i => ⟪pull e w,signed D i⟫))

lemma margin_data (D : Data p) (hm : 0 ≤ margin D) (e : Fin p.n ↪ Fin p'.n)
    {π : Fin p'.n → Fin p.n} (hπ : Function.Surjective π) : margin (data D e π)=margin D := by
  have unit (t : Params) : Nonempty {u : Point t // ‖u‖=1} := ⟨⟨base (0 : Fin t.n),by simp [base]⟩⟩
  have := unit p
  have := unit p'
  refine le_antisymm (ciSup_le (fun u => ?_)) (ciSup_le (fun u => ?_))
  · change minScore (data D e π) u.val ≤ _
    rw [minScore_data D e hπ]
    exact minScore_ball D hm _ ((pull_norm e _).trans u.property.le)
  · let w : {w : Point p' // ‖w‖=1} := ⟨push e u.val,(push_norm e u.val).trans u.property⟩
    have hh := le_ciSup (bound (data D e π)) w
    change minScore (data D e π) (push e u.val) ≤ _ at hh
    rwa [minScore_data D e hπ,pull_push] at hh

end LongTails.Proofs.SeparableLogisticReplication

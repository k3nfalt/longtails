import LongTails.Proofs.SeparableLogisticHotRows
import LongTails.Proofs.SeparableLogisticRepeatedPath
import LongTails.Proofs.SeparableLogisticSimplexWitness
import LongTails.Proofs.SeparableLogisticShadowScale

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticSimplexWitness
open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticShadowScale
open LongTails.Proofs.SeparableLogisticExecution

open LongTails.Proofs.SeparableLogisticRepeatedData
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticHelperMultiplicity
open LongTails.Proofs.SeparableLogisticNormalization
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticRepeatedHorizon

def Starts {p : Params} (r k J : ℕ) (a g D B V : ℝ) : Prop :=
  ∀ (index : (Fin r ⊕ Fin k) ≃ Fin p.n) (u : Point p) (v : Fin r → Point p) (w : Fin r → ℝ),
    ‖u‖=1 → (∀ i, ⟪u,v i⟫=0) → (∀ j i, ⟪v j,v i⟫=column a j i-g^2) →
    (∀ i, 0≤w i ∧ w i≤D) →
    ∃ t : Fin r → ℝ, let h := make u v t g
      let y := fun i => g • u+v i
      let x := normalized index y h
      let W := SeparableLogisticTrajectory.point x B
      (∀ i, 0≤t i) ∧ ‖h‖≤1 ∧ (∀ i, (k:ℝ)*|⟪h,y i⟫|≤1) ∧
      (∀ i, |⟪W (J+1),y i⟫-w i|≤Real.exp (-(B*V))) ∧
      (∀ j<J, ∃ i, ⟪W (j+1),x i⟫≤0)

set_option maxHeartbeats 1600000 in
lemma from_start {p : Params} {r k : ℕ} (hk : 0<k) (hn : r+k=(p.n : ℕ)) (hr : 2 ≤ r)
    (i : Fin r) (tail : List (Fin r)) (hnod : (i :: tail).Nodup) (m : ℕ) (hm : 0 < m)
    {s a g δ D Z V B : ℝ} (hg : 0 < g) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : 0 < s) (he : s=1-((r : ℝ)-1)*a) (hgap : 0<s-r*g^2)
    (J : ℕ) (start : Starts (p:=p) r k J a g D B V)
    (hD : 2*D ≤ (p.n:ℝ)*g^2/2) (hD' : D ≤ 1/4) (hDpos : 0 < D)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hl : 2*δ ≤ a^((2*m+1)*tail.length)*(D/2))
    (hacc : (p.n : ℝ)*p.ε < δ/4) (h0 : p.ε < Real.log 2)
    (hZ : (r : ℝ)+2 ≤ Z) (hZδ : 8 ≤ δ*Z) (hZD : 4 ≤ D*Z)
    (hV : 0 < V) (hV₁ : V ≤ (p.n : ℝ)*g^2/2) (hV₂ : V ≤ a*δ/4)
    (hscale : 4*Z*(((schedule m i tail).length : ℝ)+4)^2 ≤ B*V^2)
    (hsmall : ((schedule m i tail).length : ℝ)*(2*Real.log (2/δ)/B)
      ≤ min (D/2) (min (a*δ/4) (min δ (1/4)))) (hscl : Real.log (2/δ)/B ≤ δ/2) :
    ∃ I : Instance p, ∀ j ≤ (schedule m i tail).length, p.ε <
      loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  classical
  let index : (Fin r ⊕ Fin k) ≃ Fin p.n := Fintype.equivOfCardEq (by simp; omega)
  let f : Fin r ↪ Fin p.n := Fin.castLEEmb (by omega)
  let last : Fin p.n := ⟨r,by omega⟩
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hf (j : Fin r) : f j ≠ last := by
    intro h
    have hh := congrArg Fin.val h
    change (j : ℕ)=r at hh
    omega
  obtain ⟨u,v,hu,ho,hv⟩ := coordinate_frame f last hf (by omega : 0 < r) ha he
    (show 0 ≤ s-r*g^2 by linarith)
  let z := fun j : Fin r => if j=i then D/2 else 0
  let l := schedule m i tail
  have hzp (j : Fin r) : 0 ≤ z j := by dsimp [z]; split <;> positivity
  have hz : (∑ j,z j)=D/2 := by simp [z]
  have hab := above_mono a (hl.trans_eq (by simp [z] : _ = a^((2*m+1)*tail.length)*z i)) _ _
    (schedule_above ha ha' m hm i tail hnod z hzp)
  have hBp : 0 < B := by linarith
  obtain ⟨w,hw0,hw,ht⟩ := positive_witness ha ha' (by simpa using (show ((r : ℝ)-1)*a ≤ 1 by linarith))
    hBp hδ hscl l z hzp hz.le (by linarith : D ≤ 1/4) hab hsmall
  let H := Real.exp (-(B*V))
  let C := (r : ℝ)*Real.exp (-(B*a*δ/4))
  have htail : Real.exp (-(B*((p.n:ℝ)*g^2/2)))≤H :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hV₁ hBp.le))
  have hsum : H+C ≤ (r+1)*Real.exp (-(B*V)) := by
    have h₂ := Real.exp_le_exp.mpr (show -(B*a*δ/4) ≤ -(B*V) by
      nlinarith [mul_le_mul_of_nonneg_left hV₂ hBp.le])
    dsimp only [H,C]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg r : 0 ≤ (r : ℝ))]
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  obtain ⟨err,err0,errs,errb⟩ := initialized_errors l.length hB (by linarith : 2 ≤ Z)
    (by positivity : 0 ≤ (r : ℝ)) hZ hZδ hZD (by dsimp [H]; positivity) (by dsimp [C]; positivity)
    hsum (log_scale l.length hBp (by linarith) hV hscale)
  have hp : 0 ≤ 2*Real.log (2/δ)/B := by
    have hlog := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith) : 1 ≤ 2/δ)
    positivity
  have hz' : (∑ j, |z j|)=D/2 := by simpa only [abs_of_nonneg (hzp _)] using hz
  have room (i) : 0≤w i ∧ w i≤D := ⟨hw0 i,(le_abs_self _).trans ((Finset.single_le_sum
    (fun j _=>abs_nonneg (w j)) (Finset.mem_univ i)).trans hw)⟩
  obtain ⟨t,htp,hh,hx',hinit,hneg⟩ := start index u v w hu ho hv room
  let y := fun i => g • u+v i
  let h := make u v t g
  have hy (j : Fin r) : ‖y j‖=1 := by
    have hh := centered_gram a g u v hu ho hv j j
    simp only [real_inner_self_eq_norm_sq,column,ite_true] at hh
    change ‖g • u+v j‖=1
    nlinarith [norm_nonneg (g • u+v j)]
  let I : Instance p := ⟨data index y h p.R, (exact_margin index ⟨0,hk⟩ u v t p.R g hR.le hg.le hu ho htp).trans hγ,
    exact_radius index y h p.R hR.le hh hy i⟩
  let x := normalized index y h
  let W := SeparableLogisticTrajectory.point x B
  have hit := SeparableLogisticRepeatedPath.from_iterate index u v t J htp hg.le ha ha' hk' hBp.le he hs.le
    hu ho hv l z w hx' hinit ht err err0 hD (fun j _ => by
      have hstep := errs j
      dsimp only [C] at hstep
      simp only [Fintype.card_fin]
      linarith only [htail,hstep]) (fun j hj => by
      rw [hz']
      have hbudget := (le_min_iff.mp hsmall).1
      change (l.length : ℝ)*(2*Real.log (2/δ)/B) ≤ D/2 at hbudget
      nlinarith [mul_nonneg (Nat.cast_nonneg j) hp,(errb j hj).2])
  have rowMiss (j : ℕ) (a : Fin p.n)
      (ha : (p.n:ℝ)*p.ε < Real.sigmoid (-(B*⟪W (j+1),x a⟫))) :
      p.ε < loss I.val ((step I.val (B*(p.n:ℝ)/p.R^2))^[j+1] 0) := by
    have hrw := signed_row index y h p.R
    have hval := SeparableLogisticActiveData.row_loss I.val ((B/p.R) • W (j+1)) a
    rw [score_scaled I.val x hR.ne' hrw B (W (j+1)) a] at hval
    rw [path_scaled I.val x hR.ne' hrw]
    apply lt_of_lt_of_le _ hval
    rw [lt_div_iff₀ (by exact_mod_cast p.n.pos : 0<(p.n:ℝ))]
    simpa only [mul_comm] using ha
  have hI (j : ℕ) (hj : j<l.length) : p.ε < loss I.val ((step I.val (B*(p.n:ℝ)/p.R^2))^[j+1] 0) := by
    by_cases hj₀ : j<J
    · obtain ⟨a,hscore⟩ := hneg j hj₀
      apply rowMiss j a
      have ht := Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hBp.le hscore))
      rw [Real.sigmoid_zero] at ht
      linarith only [ht,hacc,hδ']
    · obtain ⟨b,hb⟩ := hit (j-J) (by omega)
      rw [show J+(j-J)=j by omega] at hb
      apply rowMiss j (index (.inl b))
      simp only [x,normalized,Equiv.symm_apply_apply,Sum.elim_inl]
      change δ/2-B*err (j-J)≤Real.sigmoid (-(B*⟪W (j+1),y b⟫)) at hb
      linarith only [hb,hacc,hδ,(errb (j-J) (by omega)).1]
  refine ⟨I,fun j hj => ?_⟩
  have miss (t : ℕ) (hh : t ≤ j) :
      p.ε < loss I.val ((step I.val (B*(p.n : ℝ)/p.R^2))^[t] 0) := by
    cases t with
    | zero => simpa only [Function.iterate_zero_apply,loss_zero] using h0
    | succ t => apply hI t; change j ≤ l.length at hj; omega
  rw [stopped_of_miss I.val _ j (fun t h => miss t h.le)]
  exact miss j le_rfl

lemma hot_start {p : Params} {r k J : ℕ} (hk : 0<k) {s a g D B V U L : ℝ}
    (ha : 0≤a) (he : s=1-((r:ℝ)-1)*a) (hgap : 0<s-r*g^2) (hs' : s≤1)
    (hU : U=2*(J:ℝ)+1) (hL : L=g^2+r*(g^2+s/(U*k))^2/(s-r*g^2)) (hcap : L≤1)
    (hwarm : 0<J → 4*D≤s ∧ 8*V*U≤s ∧ 2*r*D/(U*k)+8*V≤r*s/(U*k)-k*(U-2)*L)
    (hstart : (p.n:ℝ)*J*Real.exp (-(B*(2*V)))≤min (2*V) (Real.exp (-(B*V))))
    (hDs : 2*D≤s) (hBp : 0<B) (hV : 0<V) : Starts (p:=p) r k J a g D B V := by
  classical
  intro index u v w hu ho hv bounds
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hw' (i) : 0≤w i ∧ 2*w i≤s := ⟨(bounds i).1,by linarith only [(bounds i).2,hDs]⟩
  have hU₁ : 1≤U := by rw [hU]; linarith [(Nat.cast_nonneg J : (0:ℝ)≤J)]
  have hUk : 0<U*k := mul_pos (by linarith) hk'
  obtain ⟨t,htp,hcross,hnorm⟩ := realize u v w ha hUk he hgap hw' hu ho hv
  let y := fun i => g • u+v i
  let h := make u v t g
  have hy (j : Fin r) : ‖y j‖=1 := by
    have hh := centered_gram a g u v hu ho hv j j
    simp only [real_inner_self_eq_norm_sq,column,ite_true] at hh
    change ‖g • u+v j‖=1
    nlinarith [norm_nonneg (g • u+v j)]
  have hh : ‖h‖ ≤ 1 := by
    have hsq := hnorm.trans (hL ▸ hcap)
    change ‖h‖^2≤1 at hsq
    nlinarith [norm_nonneg h]
  let x := normalized index y h
  let W := SeparableLogisticTrajectory.point x B
  let P := SeparableLogisticHotPrefix.nominal x B (SeparableLogisticHotRows.helpers index)
  have hx (j : Fin p.n) : ‖x j‖≤1 := by
    obtain ⟨l,rfl⟩ := index.surjective j
    cases l <;> simp [x,normalized,hy,hh]
  have hsumRow (i : Fin r) : ∑ j,⟪y j,y i⟫=s := by
    simp_rw [show ∀ j,⟪y j,y i⟫=column a j i from fun j => centered_gram a g u v hu ho hv i j]
    have hh := gram_sum a (fun _ : Fin r => (1:ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    rw [hh,he]
    ring
  obtain ⟨hclose,hready,hneg⟩ := SeparableLogisticHotRows.prepare index y h w J (V:=2*V) hU hk'
    (by positivity) hBp hx hsumRow hcross (hL.symm ▸ hnorm) bounds
    (fun hj => (hwarm hj).1) (fun hj => by linarith only [(hwarm hj).2.1])
    (fun hj => by linarith only [(hwarm hj).2.2]) (le_min_iff.mp hstart).1
  have hinit (i : Fin r) : |⟪W (J+1),y i⟫-w i|≤Real.exp (-(B*V)) := by
    rw [← hready i,← inner_sub_left]
    have hb := abs_real_inner_le_norm (W (J+1)-P J) (y i)
    rw [hy,mul_one] at hb
    exact hb.trans ((hclose J le_rfl).trans (le_min_iff.mp hstart).2)
  have hx' (i) : (k:ℝ)*|⟪h,y i⟫|≤1 := by
    rw [show ⟪h,y i⟫=(2*w i-s)/(U*k) from hcross i,abs_div,abs_of_pos hUk,
      abs_of_nonpos (sub_nonpos.mpr (hw' i).2),← mul_div_assoc,div_le_one hUk]
    nlinarith only [mul_le_mul_of_nonneg_right hs' hk'.le,mul_le_mul_of_nonneg_right hU₁ hk'.le,
      mul_nonneg hk'.le (bounds i).1]
  refine ⟨t,htp,hh,hx',hinit,?_⟩
  intro j hj
  refine ⟨index (.inr (⟨0,hk⟩ : Fin k)),?_⟩
  simpa only [x,normalized,Equiv.symm_apply_apply,Sum.elim_inr] using
    ((hneg j hj).trans (by linarith : -(2*V)≤0))

set_option maxHeartbeats 1600000 in
lemma horizon {p : Params} {r k : ℕ} (hk : 0<k) (hn : r+k=(p.n : ℕ)) (hr : 2 ≤ r)
    (i : Fin r) (tail : List (Fin r)) (hnod : (i :: tail).Nodup) (m : ℕ) (hm : 0 < m)
    {s a g δ D Z V B : ℝ} (hg : 0 < g) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : 0 < s) (he : s=1-((r : ℝ)-1)*a) (hgap : 0<s-r*g^2)
    (J : ℕ) (U : ℝ) (hU : U=2*(J:ℝ)+1)
    (L : ℝ) (hL : L=g^2+r*(g^2+s/(U*k))^2/(s-r*g^2)) (hcap : L≤1)
    (hwarm : 0<J → 4*D≤s ∧ 8*V*U≤s ∧ 2*r*D/(U*k)+8*V≤r*s/(U*k)-k*(U-2)*L)
    (hstart : (p.n:ℝ)*J*Real.exp (-(B*(2*V)))≤min (2*V) (Real.exp (-(B*V))))
    (hD : 2*D ≤ (p.n:ℝ)*g^2/2) (hDs : 2*D ≤ s) (hD' : D ≤ 1/4) (hDpos : 0 < D)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hl : 2*δ ≤ a^((2*m+1)*tail.length)*(D/2))
    (hacc : (p.n : ℝ)*p.ε < δ/4) (h0 : p.ε < Real.log 2)
    (hZ : (r : ℝ)+2 ≤ Z) (hZδ : 8 ≤ δ*Z) (hZD : 4 ≤ D*Z)
    (hV : 0 < V) (hV₁ : V ≤ (p.n : ℝ)*g^2/2) (hV₂ : V ≤ a*δ/4)
    (hscale : 4*Z*(((schedule m i tail).length : ℝ)+4)^2 ≤ B*V^2)
    (hsmall : ((schedule m i tail).length : ℝ)*(2*Real.log (2/δ)/B)
      ≤ min (D/2) (min (a*δ/4) (min δ (1/4)))) (hscl : Real.log (2/δ)/B ≤ δ/2) :
    ∃ I : Instance p, ∀ j ≤ (schedule m i tail).length, p.ε <
      loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  apply from_start hk hn hr i tail hnod m hm hg ha ha' hs he hgap J _ hD hD' hDpos hγ hR hB hδ hδ'
    hl hacc h0 hZ hZδ hZD hV hV₁ hV₂ hscale hsmall hscl
  have hrr : (1:ℝ)≤r := by exact_mod_cast (by omega : 1≤r)
  exact hot_start hk ha he hgap (by nlinarith only [he,mul_nonneg (sub_nonneg.mpr hrr) ha])
    hU hL hcap hwarm hstart hDs (by linarith) hV

end LongTails.Proofs.SeparableLogisticRepeatedHorizon

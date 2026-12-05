import LongTails.Proofs.SeparableLogisticCopiedData
import LongTails.Proofs.SeparableLogisticSimplexFrame
import LongTails.Proofs.SeparableLogisticShadowScale

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticShadow
open LongTails.Proofs.SeparableLogisticShadowScale
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticCopiedHelper
open LongTails.Proofs.SeparableLogisticCopiedData
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticNormalization
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCopiedWitness

section Reverse

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma run_sum {a : ℝ} (ha : 0 ≤ a) (hs : ((Fintype.card ι : ℝ)-1)*a ≤ 1)
    (l : List ι) (v : ι → ℝ) : ∑ i, |run a l v i| ≤ ∑ i, |v i| := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => exact (ih (fire a i v)).trans (fire_norm ha hs i v)

lemma start_heights {a B δ D : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : ((Fintype.card ι : ℝ)-1)*a ≤ 1) (hB : 0 < B) (hδ : 0 < δ)
    (hscl : Real.log (2/δ)/B ≤ δ/2) (l : List ι) (u : ι → ℝ)
    (hu : ∀ i,0 ≤ u i) (hu' : (∑ i,u i) ≤ D/2) (hd : D ≤ 1/4)
    (habove : above a (2*δ) l u)
    (hcost : l.length*(2*Real.log (2/δ)/B) ≤ min (D/2) (min (a*δ/4) (min δ (1/4)))) :
    ∃ w : ι → ℝ, (∀ i,0 ≤ w i) ∧ (∑ i,|w i|) ≤ D ∧
      trace a B δ ((Fintype.card ι : ℝ)*Real.exp (-(B*a*δ/4))) l u w := by
  obtain ⟨w,hpos,ht,he⟩ := reverse_path_sign ha ha' hs hB hδ hscl l u u hu (by linarith) habove 0
    (by simp) (by simpa only [zero_add] using hcost.trans (min_le_right _ _))
  refine ⟨w,fun i => hpos i (hu i),?_,ht⟩
  calc
    _ ≤ ∑ i,(|w i-run a l u i|+|run a l u i|) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sub_add_cancel] using abs_add_le (w i-run a l u i) (run a l u i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have hrun := run_sum ha hs l u
      simp only [abs_of_nonneg (hu _)] at hrun
      linarith [(le_min_iff.mp hcost).1]

end Reverse

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

lemma hard_prefix {p : Params} (index : (ι ⊕ κ) ≃ Fin p.n) (u : Point p) (v : ι → Point p)
    (i₀ : ι) {a s g R B δ D V : ℝ} (hg : 0 < g)
    (hr : 1 ≤ (Fintype.card ι : ℝ)) (hN : 1 ≤ (Fintype.card κ : ℝ))
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hs : 0 < s)
    (hrow : s=1-((Fintype.card ι : ℝ)-1)*a) (hρ : 0 < s-(Fintype.card ι : ℝ)*g^2)
    (hfit : g^2+(Fintype.card ι : ℝ)*(g^2+(s+2*D)/(Fintype.card κ : ℝ))^2/
      (s-(Fintype.card ι : ℝ)*g^2)+24*D^2 ≤ 1)
    (hDg : 4*D < g^2) (hDs : D ≤ s/8) (hD' : D ≤ 1/64)
    (hV : V+6*D ≤ (Fintype.card κ : ℝ)*g^2/2)
    (hu : ‖u‖=1) (ho : ∀ i, ⟪u,v i⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=column a j i-g^2)
    (hR : 0 < R) (hγ : R*g=p.γ) (hRp : R=p.R) (hB : 0 < B)
    (l : List ι) (z w : ι → ℝ) (hwp : ∀ i,0 ≤ w i) (hw : (∑ i,|w i|) ≤ D)
    (ht : trace a B δ ((Fintype.card ι : ℝ)*Real.exp (-(B*a*δ/4))) l z w)
    (e : ℕ → ℝ) (e0 : 0 ≤ e 0)
    (es : ∀ j < l.length, Real.exp (-(B*V)) +
      (1+(Fintype.card ι : ℝ)*B)*e j + (Fintype.card ι : ℝ)*Real.exp (-(B*a*δ/4)) ≤ e (j+1))
    (hroom : ∀ j ≤ l.length, (∑ k, |z k|)+((l.length : ℝ)-j)*(2*Real.log (2/δ)/B)+
      (Fintype.card ι : ℝ)*e j ≤ 2*D)
    (hacc : ∀ j < l.length, (p.n : ℝ)*p.ε < δ/2-B*e j) :
    ∃ I : Instance p, ∀ j < l.length, p.ε < loss I.val ((step I.val (B*(p.n : ℝ)/R^2))^[j+1] 0) := by
  let N := (Fintype.card κ : ℝ)
  let t := weight a s g N w
  let d := shadowCoefficient a s N w
  let h := make u v t g
  let y := fun i => g • u+v i
  let I := data index y h R
  have hD0 : 0 ≤ D := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (w j))).trans hw
  have hNp : 0 < N := by dsimp [N]; linarith
  have hκ : 0 < Fintype.card κ := Nat.cast_pos.mp hNp
  have hr' : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hG (j i : ι) : ⟪y j,y i⟫=column a j i := centered_gram a g u v hu ho hv i j
  have hy (i : ι) : ‖y i‖=1 := by
    have hh := hG i i
    simp only [real_inner_self_eq_norm_sq,column,ite_true] at hh
    nlinarith [norm_nonneg (y i)]
  have hnorm : ‖h‖ ≤ 1 := copied_norm u v w hr ha hN hrow hρ (by linarith) hfit hu ho hv hw
  have htpos (i : ι) : 0 ≤ t i :=
    (weight_pos hr ha hN hrow hρ (by linarith) hDg hw i).le
  refine ⟨⟨I,(exact_margin index u v t R g hR.le hg.le hu ho htpos hκ).trans hγ,
    (exact_radius index y h R hR.le hnorm hy i₀).trans hRp⟩,?_⟩
  obtain ⟨hcross,hi,hstart⟩ := copied_initial (N := N) u v w hr ha hN hrow hρ (by linarith)
    (by nlinarith [sq_nonneg g]) hu ho hv hw
  change ∀ i, ⟪h,y i⟫=(2*w i-s)/N at hcross
  change ∀ i, ⟪path y h N B 0,y i⟫=w i at hi
  change N*g^2/2 ≤ ⟪path y h N B 0,h⟫ at hstart
  have horth (i : ι) : ⟪h-∑ j,d j • y j,y i⟫=0 := by
    rw [inner_sub_left,sum_inner,hcross]
    simp_rw [real_inner_smul_left,hG]
    rw [show (∑ j,d j*column a j i)=(2*w i-s)/N from
      shadow_eq hr' hrow hs.ne' (by linarith) w i,sub_self]
  have hs1 : s ≤ 1 := by
    rw [hrow]; nlinarith [mul_nonneg (show 0 ≤ (Fintype.card ι : ℝ)-1 by linarith) ha]
  have hcrossN (i : ι) : |N*⟪h,y i⟫| ≤ 1 := by
    rw [hcross,show N*((2*w i-s)/N) = 2*w i-s by field_simp]
    have hwi := abs_le.mp ((Finset.single_le_sum (fun j _ => abs_nonneg (w j))
      (Finset.mem_univ i)).trans hw)
    rw [abs_le]; constructor <;> linarith [hwp i]
  have hbN : 2/N ≤ 2 := by rw [div_le_iff₀ hNp]; linarith
  have hh := follows (b := 2/N) y h d ha ha' (by linarith) hB.le hNp.le (by positivity)
    (shadow_bound hr ha hs hDs hD' hN hw) horth hG hcrossN ht hi hw (by
      have h6 : 2/N*(2*D+D) ≤ 6*D := by nlinarith
      linarith) le_rfl e e0 es hroom
  intro j hj
  obtain ⟨i,hit⟩ := hh j hj
  have hval := row_loss I ((B/R) • path y h N B j) (index (.inl i))
  have hscore := score_scaled I (normalized index y h) hR.ne' (signed_row index y h R) B
    (path y h N B j) (index (.inl i))
  rw [hscore] at hval
  simp only [normalized,Equiv.symm_apply_apply,Sum.elim_inl] at hval
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  change p.ε < loss I ((step I _)^[j+1] 0)
  rw [path_scaled I _ hR.ne' (signed_row index y h R),normalized_path]
  exact ((lt_div_iff₀ hn).mpr (by linarith [hacc j hj])).trans_le hval

set_option maxHeartbeats 1600000 in
lemma horizon {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hN : 1 ≤ N)
    (i : Fin r) (tail : List (Fin r)) (hnod : (i :: tail).Nodup) (m : ℕ) (hm : 0 < m)
    {s a g δ D Z V B : ℝ} (hg : 0 < g) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : 0 < s) (he : s=1-((r : ℝ)-1)*a) (hρ : 0 < s-(r : ℝ)*g^2)
    (hfit : g^2+(r : ℝ)*(g^2+(s+2*D)/(N : ℝ))^2/(s-(r : ℝ)*g^2)+24*D^2 ≤ 1)
    (hDg : 4*D < g^2) (hDs : D ≤ s/8) (hD' : D ≤ 1/64) (hDpos : 0 < D)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hl : 2*δ ≤ a^((2*m+1)*tail.length)*(D/2))
    (hacc : (p.n : ℝ)*p.ε < δ/4) (h0 : p.ε < Real.log 2)
    (hZ : (r : ℝ)+2 ≤ Z) (hZδ : 8 ≤ δ*Z) (hZD : 4 ≤ D*Z)
    (hV : 0 < V) (hV₁ : V+6*D ≤ (N : ℝ)*g^2/2) (hV₂ : V ≤ a*δ/4)
    (hscale : 4*Z*(((schedule m i tail).length : ℝ)+4)^2 ≤ B*V^2)
    (hsmall : ((schedule m i tail).length : ℝ)*(2*Real.log (2/δ)/B)
      ≤ min (D/2) (min (a*δ/4) (min δ (1/4)))) (hscl : Real.log (2/δ)/B ≤ δ/2) :
    ∃ I : Instance p, ∀ j ≤ (schedule m i tail).length, p.ε <
      loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  classical
  let index : (Fin r ⊕ Fin N) ≃ Fin p.n := Fintype.equivOfCardEq (by simp; omega)
  let f : Fin r ↪ Fin p.n := Fin.castLEEmb (by omega)
  let last : Fin p.n := ⟨r,by omega⟩
  have hf (j : Fin r) : f j ≠ last := by
    intro h
    have hh := congrArg Fin.val h
    change (j : ℕ)=r at hh
    omega
  obtain ⟨u,v,hu,ho,hv⟩ := coordinate_frame f last hf (by omega : 0 < r) ha he hρ.le
  let z := fun j : Fin r => if j=i then D/2 else 0
  let l := schedule m i tail
  have hzp (j : Fin r) : 0 ≤ z j := by dsimp [z]; split <;> positivity
  have hz : (∑ j,z j)=D/2 := by simp [z]
  have hab := above_mono a (hl.trans_eq (by simp [z] : _ = a^((2*m+1)*tail.length)*z i)) _ _
    (schedule_above ha ha' m hm i tail hnod z hzp)
  have hBp : 0 < B := by linarith
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hs1 : ((r : ℝ)-1)*a ≤ 1 := by linarith
  obtain ⟨w,hwp,hw,ht⟩ := start_heights ha ha' (by simpa using hs1)
    hBp hδ hscl l z hzp hz.le (by linarith : D ≤ 1/4) hab hsmall
  let H := Real.exp (-(B*V))
  let C := (r : ℝ)*Real.exp (-(B*a*δ/4))
  have hsum : H+C ≤ (r+1)*Real.exp (-(B*V)) := by
    have h₂ := Real.exp_le_exp.mpr (show -(B*a*δ/4) ≤ -(B*V) by
      nlinarith [mul_le_mul_of_nonneg_left hV₂ hBp.le])
    dsimp only [H,C]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg r : 0 ≤ (r : ℝ))]
  obtain ⟨err,err0,errs,errb⟩ := cumulative_errors l.length hB (by linarith : 2 ≤ Z)
    (by positivity : 0 ≤ (r : ℝ)) hZ hZδ hZD (by dsimp [H]; positivity) (by dsimp [C]; positivity)
    hsum (log_scale l.length hBp (by linarith) hV hscale)
  have hp : 0 ≤ 2*Real.log (2/δ)/B := by
    have hlog := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith) : 1 ≤ 2/δ)
    positivity
  have hz' : (∑ j, |z j|)=D/2 := by simpa only [abs_of_nonneg (hzp _)] using hz
  obtain ⟨I,hI⟩ := hard_prefix (V := V) index u v i hg (by simpa using hr') (by simpa using hN')
    ha ha' hs (by simpa using he) (by simpa using hρ) (by simpa using hfit) hDg hDs hD'
    (by simpa using hV₁) hu ho hv hR hγ rfl hBp l z w hwp hw ht err err0
    (fun j _ => by simpa [H,C] using errs j)
    (fun j hj => by
      rw [hz']; simp only [Fintype.card_fin]
      have hh := (le_min_iff.mp hsmall).1
      change (l.length : ℝ)*(2*Real.log (2/δ)/B) ≤ D/2 at hh
      nlinarith [mul_nonneg (Nat.cast_nonneg j) hp,(errb j hj).2])
    (fun j hj => by linarith [(errb j hj.le).1])
  refine ⟨I,fun j hj => ?_⟩
  have miss (t : ℕ) (hh : t ≤ j) :
      p.ε < loss I.val ((step I.val (B*(p.n : ℝ)/p.R^2))^[t] 0) := by
    cases t with
    | zero => simpa only [Function.iterate_zero_apply,loss_zero] using h0
    | succ t => apply hI t; change j ≤ l.length at hj; omega
  rw [stopped_of_miss I.val _ j (fun t h => miss t h.le)]
  exact miss j le_rfl

end LongTails.Proofs.SeparableLogisticCopiedWitness

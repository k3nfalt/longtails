import LongTails.Proofs.SeparableLogisticRingFrame
import LongTails.Proofs.SeparableLogisticCopiedWitness

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRingFiring
open LongTails.Proofs.SeparableLogisticRingPath
open LongTails.Proofs.SeparableLogisticRingHelper
open LongTails.Proofs.SeparableLogisticRingFrame
open LongTails.Proofs.SeparableLogisticFiring (sigmoid_neg_le_exp)
open LongTails.Proofs.SeparableLogisticSchedule (schedule)
open LongTails.Proofs.SeparableLogisticShadowScale
open LongTails.Proofs.SeparableLogisticHelper (make)
open LongTails.Proofs.SeparableLogisticCopiedData
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticNormalization
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticRingWitness

section Path

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma follows {G : ι → ι → ℝ} {f σ B δ V M D E' H N b : ℝ} (y : ι → E) (h : E) (d : ι → ℝ)
    (hC : Linked G f σ) (hB : 0 ≤ B)
    (hN : 0 ≤ N) (hb : 0 ≤ b) (hd : ∀ i, |d i| ≤ b) (ho : ∀ i, ⟪h-∑ j,d j • y j,y i⟫=0)
    (hG : ∀ j i, ⟪y j,y i⟫=G j i) (hcross : ∀ i, |N*⟪h,y i⟫| ≤ 1)
    {l : List ι} {u w : ι → ℝ} (ht : trace G B δ E' l u w)
    (hw : ∀ i, ⟪path y h N B 0,y i⟫=w i) (hw' : (∑ j, |w j|) ≤ D)
    (hv : V+b*(M+D) ≤ ⟪path y h N B 0,h⟫) (hH : Real.exp (-(B*V)) ≤ H)
    (e : ℕ → ℝ) (e0 : 0 ≤ e 0)
    (es : ∀ j < l.length, H+(1+(Fintype.card ι : ℝ)*B)*e j+E' ≤ e (j+1))
    (hroom : ∀ j ≤ l.length, (∑ k, |u k|)+((l.length : ℝ)-j)*(2*Real.log (2/δ)/B)+
      (Fintype.card ι : ℝ)*e j ≤ M) :
    ∀ j < l.length, ∃ i, δ/2-B*e j ≤ Real.sigmoid (-(B*⟪path y h N B j,y i⟫)) := by
  let Ψ := fun j i => ⟪path y h N B j,y i⟫
  have hpert (t : ℕ) (_ : t < l.length) (hM : (∑ j, |Ψ t j|) ≤ M) (i : ι) :
      |Ψ (t+1) i-scoreStep G B (Ψ t) i| ≤ H := by
    have hh := helper_floor y h d N B hN hb hd ho t (by simpa only [hw] using hw') hM hv
    have hsig : Real.sigmoid (-(B*⟪path y h N B t,h⟫)) ≤ H :=
      (sigmoid_neg_le_exp _).trans ((Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left hh hB))).trans hH)
    change |⟪path y h N B (t+1),y i⟫-scoreStep G B (Ψ t) i| ≤ _
    rw [path]
    simp only [inner_add_left,sum_inner,real_inner_smul_left,hG,scoreStep,Ψ,add_sub_cancel_left]
    rw [show N*Real.sigmoid (-(B*⟪path y h N B t,h⟫))*⟪h,y i⟫ =
      Real.sigmoid (-(B*⟪path y h N B t,h⟫))*(N*⟪h,y i⟫) by ring,
      abs_mul,abs_of_nonneg (Real.sigmoid_nonneg _)]
    simpa using mul_le_mul hsig (hcross i) (abs_nonneg _) ((Real.sigmoid_nonneg _).trans hsig)
  exact (shadow (d := 0) hC hB ht Ψ (fun i => by simp [Ψ,hw]) hpert e e0 es hroom).2

end Path

section Reverse

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma run_sum {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ)
    (l : List ι) (v : ι → ℝ) : ∑ i, |run G l v i| ≤ ∑ i, |v i| := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => exact (ih (fire G i v)).trans (fire_norm hG i v)

lemma start_heights {G : ι → ι → ℝ} {f σ B δ D : ℝ} (hG : Linked G f σ) (hB : 0 < B) (hδ : 0 < δ)
    (hscl : Real.log (2/δ)/B ≤ δ/2) (l : List ι) (u : ι → ℝ)
    (hu : ∀ i,0 ≤ u i) (hu' : (∑ i,u i) ≤ D/2) (hd : D ≤ 1/4)
    (habove : above G (2*δ) l u)
    (hcost : l.length*(2*Real.log (2/δ)/B) ≤ min (D/2) (min (f*δ/4) (min δ (1/4)))) :
    ∃ w : ι → ℝ, (∀ i,0 ≤ w i) ∧ (∑ i,|w i|) ≤ D ∧
      trace G B δ ((Fintype.card ι : ℝ)*Real.exp (-(B*f*δ/4))) l u w := by
  obtain ⟨w,hpos,ht,he⟩ := reverse_path_sign hG hB hδ hscl l u u hu (by linarith) habove 0
    (by simp) (by simpa only [zero_add] using hcost.trans (min_le_right _ _))
  refine ⟨w,fun i => hpos i (hu i),?_,ht⟩
  calc
    _ ≤ ∑ i,(|w i-run G l u i|+|run G l u i|) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sub_add_cancel] using abs_add_le (w i-run G l u i) (run G l u i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have hrun := run_sum hG l u
      simp only [abs_of_nonneg (hu _)] at hrun
      linarith [(le_min_iff.mp hcost).1]

end Reverse

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

lemma hard_prefix_of {p : Params} (index : (ι ⊕ κ) ≃ Fin p.n) (u : Point p) (v : ι → Point p)
    (i₀ : ι) {G : ι → ι → ℝ} {f σ g R B δ D V : ℝ} (hC : Linked G f σ) (hg : 0 < g)
    (hN : 1 ≤ (Fintype.card κ : ℝ))
    (hu : ‖u‖=1) (ho : ∀ i, ⟪u,v i⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=G j i-g^2)
    (hR : 0 < R) (hγ : R*g=p.γ) (hRp : R=p.R) (hB : 0 < B)
    (l : List ι) (z w : ι → ℝ) (hw : (∑ i,|w i|) ≤ D)
    (ht : trace G B δ ((Fintype.card ι : ℝ)*Real.exp (-(B*f*δ/4))) l z w)
    (t d : ι → ℝ) (htpos : ∀ i, 0 ≤ t i) (hnorm : ‖make u v t g‖ ≤ 1)
    (hcrossN : ∀ i, |(Fintype.card κ : ℝ)*⟪make u v t g,g • u+v i⟫| ≤ 1)
    (hi : ∀ i, ⟪(1/2 : ℝ) • ((∑ j : ι, (g • u+v j))+(Fintype.card κ : ℝ) • make u v t g),
      g • u+v i⟫=w i)
    (hstart : V+6*D ≤ ⟪(1/2 : ℝ) • ((∑ j : ι, (g • u+v j))+(Fintype.card κ : ℝ) • make u v t g),
      make u v t g⟫)
    (hdb : ∀ i, |d i| ≤ 2/(Fintype.card κ : ℝ))
    (horth : ∀ i, ⟪make u v t g-∑ j, d j • (g • u+v j),g • u+v i⟫=0)
    (e : ℕ → ℝ) (e0 : 0 ≤ e 0)
    (es : ∀ j < l.length, Real.exp (-(B*V)) +
      (1+(Fintype.card ι : ℝ)*B)*e j + (Fintype.card ι : ℝ)*Real.exp (-(B*f*δ/4)) ≤ e (j+1))
    (hroom : ∀ j ≤ l.length, (∑ k, |z k|)+((l.length : ℝ)-j)*(2*Real.log (2/δ)/B)+
      (Fintype.card ι : ℝ)*e j ≤ 2*D)
    (hacc : ∀ j < l.length, (p.n : ℝ)*p.ε < δ/2-B*e j) :
    ∃ I : Instance p, ∀ j < l.length, p.ε < loss I.val ((step I.val (B*(p.n : ℝ)/R^2))^[j+1] 0) := by
  let N := (Fintype.card κ : ℝ)
  have hD0 : 0 ≤ D := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (w j))).trans hw
  let h := make u v t g
  let y := fun i => g • u+v i
  let I := data index y h R
  have hNp : 0 < N := by dsimp [N]; linarith
  have hκ : 0 < Fintype.card κ := Nat.cast_pos.mp hNp
  have hor (k : ι) : ⟪v k,u⟫ = 0 := (real_inner_comm _ _).trans (ho k)
  have huu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hG (j i : ι) : ⟪y j,y i⟫=G j i := by
    simp only [y, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ho, hor, hv, huu]
    ring
  have hy (i : ι) : ‖y i‖=1 := by
    have hh := hG i i
    rw [real_inner_self_eq_norm_sq, hC.diag] at hh
    nlinarith [norm_nonneg (y i)]
  refine ⟨⟨I,(exact_margin index u v t R g hR.le hg.le hu ho htpos hκ).trans hγ,
    (exact_radius index y h R hR.le hnorm hy i₀).trans hRp⟩,?_⟩
  change ∀ i, ⟪path y h N B 0,y i⟫=w i at hi
  change V+6*D ≤ ⟪path y h N B 0,h⟫ at hstart
  have hbN : 2/N ≤ 2 := by rw [div_le_iff₀ hNp]; linarith
  have hh := follows (b := 2/N) y h d hC hB.le hNp.le (by positivity)
    hdb horth hG hcrossN ht hi hw (by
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
lemma horizon_of {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hN : 1 ≤ N)
    (i : Fin r) (l : List (Fin r))
    {G : Fin r → Fin r → ℝ} {f σ g δ D Z V B : ℝ} (hC : Linked G f σ)
    (hab : above G (2*δ) l (fun j => if j=i then D/2 else 0)) (hg : 0 < g)
    (hframe : (r : ℝ)*g^2 ≤ 1-σ)
    (hhelp : ∀ (u : Point p) (v : Fin r → Point p) (w : Fin r → ℝ), ‖u‖=1 → (∀ i, ⟪u,v i⟫=0) →
      (∀ j i, ⟪v j,v i⟫=G j i-g^2) → (∀ i, 0 ≤ w i) → (∑ i, |w i|) ≤ D →
      ∃ t d : Fin r → ℝ, (∀ i, 0 ≤ t i) ∧ ‖make u v t g‖ ≤ 1 ∧
        (∀ i, |(N : ℝ)*⟪make u v t g,g • u+v i⟫| ≤ 1) ∧
        (∀ i, ⟪(1/2 : ℝ) • ((∑ j : Fin r, (g • u+v j))+(N : ℝ) • make u v t g),g • u+v i⟫=w i) ∧
        V+6*D ≤ ⟪(1/2 : ℝ) • ((∑ j : Fin r, (g • u+v j))+(N : ℝ) • make u v t g),make u v t g⟫ ∧
        (∀ i, |d i| ≤ 2/(N : ℝ)) ∧
        ∀ i, ⟪make u v t g-∑ j, d j • (g • u+v j),g • u+v i⟫=0)
    (hD' : D ≤ 1/64) (hDpos : 0 < D)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hacc : (p.n : ℝ)*p.ε < δ/4) (h0 : p.ε < Real.log 2)
    (hZ : (r : ℝ)+2 ≤ Z) (hZδ : 8 ≤ δ*Z) (hZD : 4 ≤ D*Z)
    (hV : 0 < V) (hV₂ : V ≤ f*δ/4)
    (hscale : 4*Z*((l.length : ℝ)+4)^2 ≤ B*V^2)
    (hsmall : (l.length : ℝ)*(2*Real.log (2/δ)/B)
      ≤ min (D/2) (min (f*δ/4) (min δ (1/4)))) (hscl : Real.log (2/δ)/B ≤ δ/2) :
    ∃ I : Instance p, ∀ j ≤ l.length, p.ε <
      loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  classical
  let index : (Fin r ⊕ Fin N) ≃ Fin p.n := Fintype.equivOfCardEq (by simp; omega)
  let emb : Fin r ↪ Fin p.n := Fin.castLEEmb (by omega)
  let last : Fin p.n := ⟨r,by omega⟩
  have hf (j : Fin r) : emb j ≠ last := by
    intro h
    have hh := congrArg Fin.val h
    change (j : ℕ)=r at hh
    omega
  obtain ⟨u,v,hu,ho,hv⟩ := frame emb last hf hC hframe
  let z := fun j : Fin r => if j=i then D/2 else 0
  have hzp (j : Fin r) : 0 ≤ z j := by dsimp [z]; split <;> positivity
  have hz : (∑ j,z j)=D/2 := by simp [z]
  have hab : above G (2*δ) l z := hab
  have hBp : 0 < B := by linarith
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨w,hwp,hw,ht⟩ := start_heights hC
    hBp hδ hscl l z hzp hz.le (by linarith : D ≤ 1/4) hab hsmall
  let H := Real.exp (-(B*V))
  let C := (r : ℝ)*Real.exp (-(B*f*δ/4))
  have hsum : H+C ≤ (r+1)*Real.exp (-(B*V)) := by
    have h₂ := Real.exp_le_exp.mpr (show -(B*f*δ/4) ≤ -(B*V) by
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
  obtain ⟨t,d,htpos,hnorm,hcross,hi,hstart,hdb,horth⟩ := hhelp u v w hu ho hv hwp hw
  obtain ⟨I,hI⟩ := hard_prefix_of (V := V) index u v i hC hg (by simpa using hN')
    hu ho hv hR hγ rfl hBp l z w hw ht t d htpos hnorm (by simpa using hcross)
    (by simpa using hi) (by simpa using hstart) (by simpa using hdb) horth err err0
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

lemma uniform_help {p : Params} {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N)
    {G : Fin r → Fin r → ℝ} {f σ s g D V : ℝ} (hC : Coupled G f σ)
    (he : s=1-σ) (hρ : 0 < s-(r : ℝ)*g^2)
    (hfit : g^2+(r : ℝ)*(g^2+(s+2*D)/(N : ℝ))^2/(s-(r : ℝ)*g^2)+16*D^2/s ≤ 1)
    (hDg : 8*D < g^2) (hDs : D ≤ s/8) (hV₁ : V+6*D ≤ (N : ℝ)*g^2/2)
    (u : Point p) (v : Fin r → Point p) (w : Fin r → ℝ) (hu : ‖u‖=1) (ho : ∀ i, ⟪u,v i⟫=0)
    (hv : ∀ j i, ⟪v j,v i⟫=G j i-g^2) (hwp : ∀ i, 0 ≤ w i) (hw : (∑ i, |w i|) ≤ D) :
    ∃ t d : Fin r → ℝ, (∀ i, 0 ≤ t i) ∧ ‖make u v t g‖ ≤ 1 ∧
      (∀ i, |(N : ℝ)*⟪make u v t g,g • u+v i⟫| ≤ 1) ∧
      (∀ i, ⟪(1/2 : ℝ) • ((∑ j : Fin r, (g • u+v j))+(N : ℝ) • make u v t g),g • u+v i⟫=w i) ∧
      V+6*D ≤ ⟪(1/2 : ℝ) • ((∑ j : Fin r, (g • u+v j))+(N : ℝ) • make u v t g),make u v t g⟫ ∧
      (∀ i, |d i| ≤ 2/(N : ℝ)) ∧
      ∀ i, ⟪make u v t g-∑ j, d j • (g • u+v j),g • u+v i⟫=0 := by
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := by linarith
  have hD0 : 0 ≤ D :=
    (Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (w j))).trans hw
  obtain ⟨t,d,htpos,hnorm,hcross,hi,hstart,hdb,horth⟩ := ring_helper (N := (N : ℝ)) hC he u v w
    (by simpa using hr') hN' (by simpa using hρ) (by linarith) hDg (by simpa using hfit)
    hu ho hv hw
  refine ⟨t,d,htpos,hnorm,fun k => ?_,hi,hV₁.trans hstart,hdb,horth⟩
  have hσ0 : 0 ≤ σ := by
    rw [← off_sum hC (⟨0,by omega⟩ : Fin r)]
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hs1 : s ≤ 1 := by linarith
  rw [hcross,show (N : ℝ)*((2*w k-s)/(N : ℝ)) = 2*w k-s by field_simp]
  have hwi := abs_le.mp ((Finset.single_le_sum (fun j _ => abs_nonneg (w j))
    (Finset.mem_univ k)).trans hw)
  rw [abs_le]; constructor <;> linarith [hwp k]

end LongTails.Proofs.SeparableLogisticRingWitness

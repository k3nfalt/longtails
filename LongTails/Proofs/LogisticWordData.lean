import LongTails.Proofs.LogisticWordReplay
import LongTails.Proofs.SeparableLogisticEmpiricalEmbedding

open Real
open scoped RealInnerProductSpace
namespace LongTails.Proofs.LogisticWord
open SeparableLogisticIncidence SeparableLogisticChainRows
open SeparableLogisticSquare SeparableLogisticInstances SeparableLogisticExecution
open SeparableLogisticStable SeparableLogisticGroupedData
noncomputable section

variable {m : ℕ} {ρ s θ B δ : ℝ} {F : Frame m ρ} {y : Fin m → ℝ}

lemma rows (P : Lift F s θ y) (hs : 0 ≤ s) :
    ∃ v : Index m → Space (Index m), (∀ i j, ⟪v i,v j⟫ = matrix F P.l P.a i j) ∧
      (∀ i, ‖v i‖ ≤ 1) ∧ ∀ i, ‖v (.inl i)‖ = 1 := by
  let K : Index m → Index m → ℝ :=
    Sum.elim (fun i => Sum.elim (F.K i) (fun _ => P.l i)) (fun _ => Sum.elim P.l (fun _ => 0))
  let a : Index m → ℝ := Sum.elim (fun _ => 1) (fun _ => P.a)
  have diag (i) : K i i = 0 := by cases i <;> simp [K,F.diag]
  have nonneg (i j) : 0 ≤ K i j := by
    cases i <;> cases j <;> simp [K,F.nn,fun i => (P.small i).1]
  have symm (i j) : K i j = K j i := by
    cases i <;> cases j <;> simp [K,F.symm]
  have eq (i j) : matrix F P.l P.a i j = (if i=j then a i else 0) - K i j := by
    rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩ <;> simp [matrix,Frame.G,a,K]
  have bal (i) : ∑ j,P.share j*K i j = P.share i*a i - s := by
    have h := P.balance i
    simp only [eq,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true] at h
    linarith
  let v := row (conductance K P.share) P.share s
  have gram (i j) : ⟪v i,v j⟫ = matrix F P.l P.a i j := by
    rw [weightedGram K P.share a hs P.pos nonneg symm diag bal,eq]

    split
    · subst j; rw [diag,sub_zero]
    · ring
  have norm (i) : ‖v i‖^2 = a i := by rw [← real_inner_self_eq_norm_sq,gram,eq]; simp [diag]
  refine ⟨v,gram,fun i => ?_,fun i => ?_⟩
  · have hi : a i ≤ 1 := by cases i <;> simp [a,P.unit.2]
    nlinarith [norm i]
  · have h : ‖v (.inl i)‖^2 = 1 := norm _
    nlinarith [norm_nonneg (v (.inl i))]

variable {p : Params} {g : ℝ} {k : ℕ}

def copies (m k : ℕ) : Index m → ℕ := Sum.elim (fun _ => 1) (fun _ => k)

lemma embed (P : Lift F (g^2) k y) (hg : 0 < g) (hR : 0 < p.R) (hγ : p.R*g=p.γ)
    (hm : 2 ≤ m) (hk : 2 ≤ k) (hn : m+k = (p.n:ℕ))
    (v : Index m → Space (Index m)) (gram : ∀ i j, ⟪v i,v j⟫ = matrix F P.l P.a i j)
    (nv : ∀ i, ‖v i‖ ≤ 1) (unit : ∀ i, ‖v (.inl i)‖ = 1)
    (η : ℝ) (hB : B=η*p.R^2/(p.n:ℝ)) :
    ∃ D : Hard p, ∃ x : ℕ → Index m → ℝ, (∀ i, x 0 i = 0) ∧
      (∀ t j, x (t+1) j = x t j + ∑ i, mult k i*sigmoid (-(B*x t i))*matrix F P.l P.a i j) ∧
      ∀ t, loss D.val ((step D.val η)^[t] 0) =
        ∑ i, (mult k i/(p.n:ℝ))*term (B*x t i) := by
  let c := copies m k
  have hc (i) : 0 < c i := by cases i <;> simp [c,copies]; omega
  have hn' : ∑ i, c i = (p.n:ℕ) := by simpa [c,copies,Fintype.sum_sum_type] using hn
  have cm (i) : (c i:ℝ) = mult (m:=m) k i := by cases i <;> simp [c,copies,mult]
  let e := SeparableLogisticGroupedData.index c (p:=p) hn'
  let u := g⁻¹ • ∑ i,P.share i • v i
  have dot (i) : ⟪u,v i⟫ = g := by
    unfold u; rw [real_inner_comm,real_inner_smul_right,inner_sum]
    simp_rw [real_inner_smul_right,gram]
    rw [P.balance]; field_simp
  have nu : ‖u‖ = 1 := by
    have h : ⟪u,u⟫ = 1 := by
      conv => lhs; rhs; unfold u
      rw [real_inner_smul_right,inner_sum]
      simp_rw [real_inner_smul_right,dot]
      rw [← Finset.sum_mul,P.mass]; field_simp
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg u]
  let S := Submodule.span ℝ (Set.range v)
  have mem : u ∈ S := S.smul_mem _ (Submodule.sum_mem _ fun i _ =>
    S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i)))
  obtain ⟨I,hu,hkeep,hdot⟩ := SeparableLogisticRowSpan.compress p v u nu mem c hc hn'
  let D := data p c e I v
  let A := fun i => e ⟨i,⟨0,hc i⟩⟩
  have hD : margin D=p.γ ∧ radius D=p.R := by
    constructor
    · rw [← hγ]
      apply margin_of_barycenter D (I u) A P.share (by positivity) hu _ (fun i => (P.pos i).le) P.mass
      · simp only [D,A,signed_at,Equiv.symm_apply_apply,u,map_smul,map_sum,Finset.smul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [smul_comm,smul_smul,smul_smul,smul_smul]; field_simp
      · intro i; unfold D; rw [signed_at,real_inner_smul_right,hdot,dot]
    · let r : Index m := .inl ⟨0,by omega⟩
      refine radius_of_witness D ?_ (A r) ?_
      · intro i; change ‖p.R • I (v _)‖ ≤ _
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,hkeep]
        simpa using mul_le_mul_of_nonneg_left (nv (e.symm i).1) hR.le
      · change p.R ≤ ‖p.R • I (v (e.symm (e ⟨r,⟨0,hc r⟩⟩)).1)‖
        rw [Equiv.symm_apply_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hR,hkeep,
          show ‖v r‖ = 1 from unit _,mul_one]
  let U := fun w => w + ∑ i,(mult k i*sigmoid (-(B*⟪w,v i⟫))) • v i
  let W := fun t : ℕ => U^[t] 0
  have path (t : ℕ) : (step D η)^[t] 0 = p.R⁻¹ • I (B • W t) := by
    induction t with
    | zero => simp [W]
    | succ t ih =>
      rw [Function.iterate_succ_apply',ih,SeparableLogisticGroupedData.update c e I v hdot hR η _ rfl,
        show W (t+1) = U (W t) from Function.iterate_succ_apply' _ _ _]
      dsimp only [U]; rw [smul_add,Finset.smul_sum]
      congr 3
      apply Finset.sum_congr rfl; intro i _
      rw [cm,real_inner_smul_left,smul_smul]; congr 1; rw [hB]; ring
  refine ⟨⟨D,hD.1,hD.2,SeparableLogisticGroupedData.spare c e I v (by simp; omega)⟩,fun t i => ⟪W t,v i⟫,fun i => by simp [W],?_,?_⟩
  · intro t j
    dsimp only
    rw [show W (t+1) = U (W t) from Function.iterate_succ_apply' _ _ _]
    simp only [U,inner_add_left,sum_inner,real_inner_smul_left,gram]
  · intro t
    change loss D ((step D η)^[t] 0) = _
    rw [path,risk c e I v hdot hR]
    simp_rw [cm,real_inner_smul_left]

lemma realize (P : Lift F (g^2) k y) (hg : 0 < g) (hR : 0 < p.R) (hγ : p.R*g=p.γ)
    (hm : 2 ≤ m) (hk : 2 ≤ k) (hn : m+k = (p.n:ℕ)) (η : ℝ) (hB : B=η*p.R^2/(p.n:ℝ))
    {J : ℕ} {f : Fin m → ℝ} (w : Walk F B δ (g^2/100) f y J)
    (hy : ∀ i, 0 ≤ y i) (hd : 0 < δ) (ds : δ ≤ g^2/100) (du : δ ≤ 1)
    (nb : (p.n:ℝ) ≤ B) (budget : 8*B*err B δ J ≤ δ)
    (he : p.ε < log 2) (lossgap : p.ε*(p.n:ℝ) < δ/2) :
    ∃ I : Hard p, ∀ t ≤ J, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨v,gram,nv,unit⟩ := rows P (sq_nonneg _)
  obtain ⟨D,x,zero,stepx,riskx⟩ := embed P hg hR hγ hm hk hn v gram nv unit η hB
  have np : 0 < (p.n:ℝ) := by exact_mod_cast p.n.pos
  have n1 : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have R : Run P B δ J (fun t => x (t+1)) := by
    refine ⟨hd,ds,du,n1.trans nb,by exact_mod_cast (show 1 ≤ k by omega),?_,?_,budget,fun t => stepx (t+1)⟩
    · simpa only [← Nat.cast_add,hn] using nb
    · intro i j; rw [← gram]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (nv i)).trans (nv j))
  have first : Near (g^2) (err B δ 0) (x 1) y := by
    have ep : 0 ≤ err B δ 0 := by unfold err; positivity
    constructor
    · intro i
      have h : x 1 (.inl i) = y i := by
        rw [stepx 0]
        simp [zero,Fintype.sum_sum_type,mult,matrix,Frame.G,mul_sub,Finset.sum_sub_distrib,
          ← Finset.mul_sum,mul_ite]
        have col : ∑ j,F.K j i = 1-ρ := by simp_rw [fun j => F.symm j i]; exact F.mass i
        rw [col]
        linarith only [P.init i]
      rwa [h,sub_self,abs_zero]
    · rw [stepx 0]
      simp [zero,Fintype.sum_sum_type,mult,matrix,starIdx,← Finset.mul_sum]
      linarith only [ep,P.high,Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hy i)]
  have good := (replay R w (k:=0) (by omega) first).2
  have plain (t : ℕ) (ht : t ≤ J) : p.ε < loss D.val ((step D.val η)^[t] 0) := by
    cases t with
    | zero => simpa only [Function.iterate_zero_apply,loss_zero] using he
    | succ t =>
      obtain ⟨i,hi⟩ := good t (Nat.zero_le _) (by omega)
      rw [riskx]
      apply lt_of_lt_of_le _ (Finset.single_le_sum (a:=Sum.inl i) (fun j _ =>
        mul_nonneg (div_nonneg (by cases j <;> simp [mult]) np.le) (term_pos _).le)
        (Finset.mem_univ _))
      rw [show mult (m:=m) k (.inl i) = 1 from rfl,one_div,inv_mul_eq_div,lt_div_iff₀ np]
      exact lossgap.trans_le (hi.trans (weight_le_term _))
  refine ⟨D,fun t ht => ?_⟩
  rw [stopped_of_miss D.val η t (fun j hj => plain j (by omega))]
  exact plain t ht

end
end LongTails.Proofs.LogisticWord

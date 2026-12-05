import LongTails.Proofs.SeparableLogisticHelperMultiplicity
import LongTails.Proofs.SeparableLogisticPeriodicGram
import LongTails.Proofs.SeparableLogisticSimplexFrame

namespace LongTails.Proofs.SeparableLogisticObtuse
open scoped BigOperators RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

def operator (H : ι → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := ∑ j, H i j * x j
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' s x := by ext i; simp [mul_left_comm, ←Finset.mul_sum]

lemma minimum_principle {H : ι → ι → ℝ} {s : ℝ}
    (off : ∀ i j, j ≠ i → H i j ≤ 0) (total : ∀ i, ∑ j, H i j = s)
    (pos : 0 < s) {x : ι → ℝ} (nonneg : ∀ i, 0 ≤ operator H x i) :
    ∀ i, 0 ≤ x i := by
  classical
  obtain ⟨k, _, low⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have sum : operator H x k ≤ s * x k := by
    rw [← total k, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    by_cases equal : j = k
    · subst j; rfl
    · exact mul_le_mul_of_nonpos_left (low j (Finset.mem_univ j)) (off k j equal)
  have first := nonneg k
  have sign : 0 ≤ x k := nonneg_of_mul_nonneg_right (first.trans sum) pos
  exact fun i => sign.trans (low i (Finset.mem_univ i))

lemma bounded_solution {H : ι → ι → ℝ} {s U : ℝ} (pos : 0 < s)
    (off : ∀ i j, j ≠ i → H i j ≤ 0) (total : ∀ i, ∑ j, H i j = s)
    (p : ι → ℝ) (bounds : ∀ i, 0 ≤ p i ∧ p i ≤ U) :
    ∃ x, operator H x = p ∧ ∀ i, 0 ≤ x i ∧ x i ≤ U / s := by
  have inj : Function.Injective (operator H) := by
    intro x y equal
    have cmp (a b : ι → ℝ) (heq : operator H a = operator H b) (i : ι) : b i ≤ a i := by
      have hzero : operator H (a-b) = 0 := by rw [map_sub, heq, sub_self]
      exact sub_nonneg.mp (minimum_principle off total pos (x := a-b)
        (fun j => by rw [hzero]; rfl) i)
    exact funext fun i => le_antisymm (cmp y x equal.symm i) (cmp x y equal i)
  obtain ⟨x, eq⟩ := (LinearMap.injective_iff_surjective.mp inj) p
  refine ⟨x, eq, fun i => ⟨minimum_principle off total pos (fun j => by rw [eq]; exact (bounds j).1) i, ?_⟩⟩
  let one := fun _ : ι => U / s
  have high : ∀ j, 0 ≤ operator H (one-x) j := by
    intro j
    rw [map_sub, eq]
    change 0 ≤ (∑ k, H j k * (U/s)) - p j
    rw [←Finset.sum_mul, total, show s * (U / s) = U by field_simp]
    exact sub_nonneg.mpr (bounds j).2
  exact sub_nonneg.mp (minimum_principle off total pos high i)

end LongTails.Proofs.SeparableLogisticObtuse

namespace LongTails.Proofs.SeparableLogisticObtuse

open SeparableLogisticSimplexFrame (base base_inner)
open SeparableLogisticPeriodicGram (realize)
open SeparableLogisticHelper (make)
open scoped RealInnerProductSpace MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma laplacian {H : Matrix ι ι ℝ} (sym : ∀ i j, H i j = H j i)
    (off : ∀ i j, j ≠ i → H i j ≤ 0) {s : ℝ}
    (total : ∀ i, ∑ j, H i j = s) (pos : 0 ≤ s) : H.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j; exact sym j i
  · intro x
    have cell (i j : ι) : H i j * ((x i)^2+(x j)^2) ≤ 2 * (x i*H i j*x j) := by
      by_cases eq : j=i
      · subst j; ring_nf; rfl
      · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (off i j eq) (sq_nonneg (x i-x j))]
    have col (j : ι) : ∑ i, H i j = s := by simpa only [sym _ j] using total j
    have lhs : (∑ i, ∑ j, H i j * ((x i)^2+(x j)^2)) = 2*(s*∑ i,(x i)^2) := by
      simp_rw [mul_add,Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => H i j*(x j)^2)]
      simp [← Finset.sum_mul,total,col,Finset.mul_sum,two_mul,Finset.sum_add_distrib]
    have all := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun j _ => cell i j
    rw [lhs] at all
    simp only [←Finset.mul_sum] at all
    change 0 ≤ ∑ i, x i * ∑ j, H i j * x j
    simp_rw [Finset.mul_sum,← mul_assoc]
    linarith only [all,mul_nonneg pos (Finset.sum_nonneg (s:=Finset.univ) fun i _=>sq_nonneg (x i))]

lemma coordinate {r n : ℕ} (e : Fin r ↪ Fin n) (k : Fin n)
    (free : ∀ i, e i ≠ k) (H : Matrix (Fin r) (Fin r) ℝ) (ps : H.PosSemidef) :
    ∃ u : EuclideanSpace ℝ (Fin n), ∃ v : Fin r → EuclideanSpace ℝ (Fin n),
      ‖u‖ = 1 ∧ (∀ i, ⟪u,v i⟫=0) ∧ ∀ i j, ⟪v i,v j⟫=H i j := by
  obtain ⟨w, gram⟩ := realize H ps
  let v (i : Fin r) := ∑ j, (w i j) • base (e j)
  have read_i (i j : Fin r) : ⟪base (e i),v j⟫ = w j i := by
    simp [v,inner_sum,real_inner_smul_right,base_inner,e.injective.eq_iff]
  refine ⟨base k,v,by simp [base],fun i => ?_,fun i j => ?_⟩
  · simp [v,inner_sum,real_inner_smul_right,base_inner,fun i => (free i).symm]
  · rw [show ⟪v i,v j⟫ = ∑ l, w i l * w j l by
        change ⟪∑ l, (w i l) • base (e l),v j⟫=_
        simp [sum_inner,real_inner_smul_left,read_i], ←gram]
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

variable {r : ℕ} [NeZero r] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma helper {s g N : ℝ} (u : E) (v : Fin r → E) (w : Fin r → ℝ)
    (hm : 0 < N) (hu : ‖u‖=1) (ho : ∀ i, ⟪u,v i⟫=0)
    (off : ∀ i j, j ≠ i → ⟪v i,v j⟫ ≤ 0) (total : ∀ i, ∑ j, ⟪v i,v j⟫=s)
    (pos : 0 < s) (bound : ∀ i, 0 ≤ w i ∧ 2*w i ≤ s+r*g^2) :
    ∃ t : Fin r → ℝ, (∀ i, 0≤t i) ∧
      (∀ i, ⟪make u v t g,g • u+v i⟫ = (2*w i-(s+r*g^2))/N) ∧
      ‖make u v t g‖^2 ≤ g^2+r*(g^2+(s+r*g^2)/N)^2/s := by
  let H (i j : Fin r) := ⟪v i,v j⟫
  let A := g^2+(s+r*g^2)/N
  let p (i : Fin r) := g^2+(s+r*g^2-2*w i)/N
  have bounds (i : Fin r) : 0 ≤ p i ∧ p i ≤ A := by
    constructor
    · exact add_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr (bound i).2) hm.le)
    · dsimp [p,A]
      gcongr
      linarith [(bound i).1]
  obtain ⟨t, ht, range⟩ := bounded_solution (H:=H) pos off total p bounds
  let h := make u v t g
  have axis : ⟪h,u⟫=g := by
    rw [real_inner_comm]; simp [h,make,inner_sub_right,inner_sum,real_inner_smul_right,ho,hu]
  have read_h (i : Fin r) : ⟪v i,h⟫= -(p i) := by
    rw [show h=make u v t g from rfl,make,inner_sub_right,real_inner_smul_right,
      real_inner_comm u (v i),ho,inner_sum]
    have eq := congrFun ht i
    simpa [operator,H,real_inner_smul_right,mul_comm] using congrArg Neg.neg eq
  refine ⟨t,fun i=>(range i).1,fun i => ?_,?_⟩
  · change ⟪h,g • u+v i⟫=_
    rw [inner_add_right,real_inner_smul_right,axis,real_inner_comm (v i) h,read_h]
    dsimp [p]; ring
  · have norm : ‖h‖^2=g^2+∑ i, t i*p i := by
      rw [←real_inner_self_eq_norm_sq]
      conv_lhs => lhs; unfold h make
      rw [inner_sub_left,real_inner_smul_left,real_inner_comm h u,axis,sum_inner]
      simp [real_inner_smul_left,read_h,Finset.sum_neg_distrib,sq]
    have Apos : 0 ≤ A := (bounds 0).1.trans (bounds 0).2
    have limit := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul (range i).2 (bounds i).2 (bounds i).1 (div_nonneg Apos pos.le)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at limit
    change ‖h‖^2 ≤ g^2+_*(A^2)/s
    rw [norm]
    exact add_le_add_right (limit.trans_eq (by ring)) _

end LongTails.Proofs.SeparableLogisticObtuse

namespace LongTails.Proofs.SeparableLogisticObtuse

lemma fit {r m g κ x : ℝ} (rp : 0 < r) (mp : 0 < m) (many : 2*r≤m^2)
    (gp : 0<g) (kp : 0<κ) (xn : 0≤x) (small : x≤κ*g^2/4)
    (geo : g^2*(r+(m+r)^2/(m^2-r)+κ)≤1) :
    κ*g^2≤1 ∧ 0<1-x-r*g^2 ∧
    g^2+r*(g^2+(1-x)/m)^2/(1-x-r*g^2)≤1 := by
  have den : 0<m^2-r := by linarith
  have F : 0≤(m+r)^2/(m^2-r) := div_nonneg (sq_nonneg _) den.le
  have g2 := sq_pos_of_pos gp
  have cap : κ*g^2≤1 := by nlinarith only [geo,mul_nonneg g2.le F,mul_nonneg g2.le rp.le]
  have gap : 0<1-x-r*g^2 := by nlinarith only [geo,small,mul_pos kp g2,mul_nonneg g2.le F]
  refine ⟨cap,gap,SeparableLogisticHelperMultiplicity.unit_radius mp gap ?_⟩
  have base := mul_le_mul_of_nonneg_right geo den.le
  have ident : (m^2-r)*((m+r)^2/(m^2-r))=(m+r)^2 := by field_simp
  have bound : g^2*(r*m^2+m^2+2*r*m)+κ*g^2*(m^2-r)≤m^2-r := by
    linear_combination base-g^2*ident
  have x1 : x≤1 := by linarith only [small,cap]
  have reserve : x*m^2≤κ*g^2*(m^2-r) := by
    calc
      _ ≤ (κ*g^2/4)*m^2 := mul_le_mul_of_nonneg_right small (sq_nonneg m)
      _ = κ*g^2*(m^2/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg m]) (mul_pos kp g2).le
  have rb : 0≤r*x*(2-x) := mul_nonneg (mul_nonneg rp.le xn) (by linarith)
  nlinarith only [bound,reserve,rb,mul_nonneg (mul_nonneg xn g2.le) (sq_nonneg m),
    mul_nonneg (mul_nonneg (mul_nonneg xn g2.le) rp.le) mp.le]

end LongTails.Proofs.SeparableLogisticObtuse

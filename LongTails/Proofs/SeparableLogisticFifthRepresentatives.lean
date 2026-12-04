import LongTails.Proofs.SeparableLogisticFifthFreeze

namespace LongTails.Proofs.SeparableLogisticFifthRepresentatives

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma representative {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (q : Fin n → ℝ)
    (qn : ∀ i,0≤q i) (prob : ∑ i,q i=1) (V W : E) (vn : ‖V‖≤1) (mix : V=∑ i,q i • x i)
    (wn : ∀ i,0≤⟪W,x i⟫) (deficit : 1-‖V‖^2+⟪W,V⟫≤1/32000) :
    ∃ i, ‖V-x i‖≤1/125 ∧ 999/1000≤‖x i‖^2 ∧ ⟪W,x i⟫≤1/1000 := by
  obtain ⟨i,price⟩:=SeparableLogisticFourthFrame.third x q qn prob V W mix deficit
  have bound:= (real_inner_le_norm V (x i)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right vn (norm_nonneg (x i)))
  have close : 1-1/32000≤⟪V,x i⟫ := by linarith only [price,wn i]
  have hs:=pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
  have vs:=pow_le_pow_left₀ (norm_nonneg _) vn 2
  refine ⟨i,?_,?_,?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm_sub_sq_real];nlinarith only [hs,vs,close,real_inner_comm V (x i)]
  · nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1-1/32000) (close.trans bound) 2]
  · linarith only [price,bound,hx i]

lemma perturb (x y z : E) (zn : ‖z‖≤1) {ε : ℝ} (near : ‖x-y‖≤ε) :
    |⟪x,z⟫-⟪y,z⟫|≤ε := by
  rw [←inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left zn (norm_nonneg _)).trans (by simpa using near))

lemma disturb (x y v w : E) (xn : ‖x‖≤1) (wn : ‖w‖≤1) {a b d : ℝ}
    (vx : ‖v-x‖≤a) (wy : ‖w-y‖≤b) (price : |⟪v,w⟫|≤d) : |⟪x,y⟫|≤d+a+b := by
  have first:=abs_le.mp (perturb v x w wn vx)
  have second:=abs_le.mp (perturb w y x xn wy)
  rw [real_inner_comm x w,real_inner_comm x y] at second
  obtain ⟨lo,hi⟩:=abs_le.mp price
  apply abs_le.mpr
  constructor <;> linarith only [first.1,first.2,second.1,second.2,lo,hi]

lemma quartet {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (W V Z : E) (vz : ‖Z‖≤1)
    {i j k l : Fin n} (vk : ‖V-x k‖≤1/125) (zl : ‖Z-x l‖≤1/125)
    (ii : 999/1000≤‖x i‖^2) (jj : 999/1000≤‖x j‖^2)
    (kk : 999/1000≤‖x k‖^2) (ll : 999/1000≤‖x l‖^2)
    (wi : ⟪W,x i⟫≤1/1000) (wj : ⟪W,x j⟫≤1/1000)
    (wk : ⟪W,x k⟫≤1/1000) (wl : ⟪W,x l⟫≤1/1000)
    (ob : |⟪V,Z⟫|≤1/10000) (vi : |⟪V,x i⟫|≤1/10000) (vj : |⟪V,x j⟫|≤1/10000)
    (zi : |⟪Z,x i⟫|≤1/10000) (zj : |⟪Z,x j⟫|≤1/10000) (ij : |⟪x i,x j⟫|≤1/10000) :
    let G:Finset (Fin n):={i,j,k,l}
    G.card=4 ∧ (∀ a∈G,⟪W,x a⟫≤1/1000) ∧ (∀ a∈G,999/1000≤‖x a‖^2) ∧
      (∀ a∈G,∀ b∈G,a≠b → |⟪x a,x b⟫|≤1/60) := by
  intro G
  have cross : |⟪x k,x l⟫|≤1/60 := (disturb _ _ _ _ (hx k) vz vk zl ob).trans (by norm_num)
  have transfer (u : E) (a b : Fin n) (close : ‖u-x a‖≤1/125) (hi : |⟪u,x b⟫|≤1/10000) :
      |⟪x a,x b⟫|≤1/60 := by
    have near:=abs_le.mp (perturb u (x a) (x b) (hx b) close)
    apply abs_le.mpr
    constructor <;> linarith only [near.1,near.2,(abs_le.mp hi).1,(abs_le.mp hi).2]
  have ki:=transfer V k i vk vi
  have kj:=transfer V k j vk vj
  have li:=transfer Z l i zl zi
  have lj:=transfer Z l j zl zj
  have ij':=ij.trans (by norm_num : (1:ℝ)/10000≤1/60)
  have apart (a b : Fin n) (hi : 999/1000≤‖x a‖^2) (cross : |⟪x a,x b⟫|≤1/60) : a≠b := by
    rintro rfl
    rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at cross
    linarith only [hi,cross]
  have ijd:=apart i j ii ij'
  have kid:=apart k i kk ki
  have kjd:=apart k j kk kj
  have lid:=apart l i ll li
  have ljd:=apart l j ll lj
  have kld:=apart k l kk cross
  refine ⟨by simp [G,ijd,kid.symm,kjd.symm,lid.symm,ljd.symm,kld],?_,?_,?_⟩
  · intro a ha
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  · intro a ha
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  · intro a ha b hb ne
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | rw [real_inner_comm];assumption

end LongTails.Proofs.SeparableLogisticFifthRepresentatives

import LongTails.Proofs.SeparableLogisticIsotonic.CoarsePrivate
import LongTails.Proofs.SeparableLogisticIsotonic.PoolOrbit
namespace LogisticRenewal.Period
open LogisticRenewal.Motif
open scoped RealInnerProductSpace
noncomputable section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {n m:ℕ}

abbrev Spatial (E F:Type*) (n m:ℕ) :=
  WithLp 2 (WithLp 2 (E×F) × WithLp 2 (WithLp 2 (Space n×Space m) × WithLp 2 (WithLp 2 (Space n×Space m)×ℝ)))

def embed (x:E) (y:F) (df:Space n) (do_:Space m) (tf:Space n) (to_:Space m) (z:ℝ) : Spatial E F n m :=
  combine (combine x y) (combine (combine df do_) (combine (combine tf to_) z))

lemma read (x x':E) (y y':F) (df df':Space n) (do_ do':Space m) (tf tf':Space n) (to_ to':Space m) (z z':ℝ):
  ⟪embed x y df do_ tf to_ z,embed x' y' df' do' tf' to' z'⟫ =
    (⟪x,x'⟫+⟪y,y'⟫)+((⟪df,df'⟫+⟪do_,do'⟫)+((⟪tf,tf'⟫+⟪to_,to'⟫)+z*z')):=by
  simp only [embed,dot,Real.inner_apply]

lemma ext_embed {x x' dx:E} {y y' dy:F} {f f' f₀ t t' t₀:Space n} {o o' o₀ l l' l₀:Space m} {z z' dz a:ℝ}
    (hx:x'=x+a • dx) (hy:y'=y+a • dy) (hf:f'=f+a • f₀) (ho:o'=o+a • o₀)
    (ht:t'=t+a • t₀) (hl:l'=l+a • l₀) (hz:z'=z+a*dz):
    embed x' y' f' o' t' l' z'=embed x y f o t l z+a • embed dx dy f₀ o₀ t₀ l₀ dz:=by
  subst x';subst y';subst f';subst o';subst t';subst l';subst z'
  rfl

def next (i:Fin n):Option (Fin n):=if h:i.val+1<n then some ⟨i.val+1,h⟩ else none
lemma next_diff (i:Fin n):next i≠some i:=by
  dsimp only [next];split <;> simp [Fin.ext_iff]
lemma next_value (i:Fin n) (j:Fin n) (eq:i.val+1=j.val):next i=some j:=by
  have less:i.val+1<n:=eq ▸ j.isLt
  dsimp only [next];rw [dite_eq_left less];congr 1;exact Fin.ext eq

def full (a:Fin n→ℝ) (d:ℝ) (s:ℕ):Space n:=tab (fun i=>if i.val<s then d*a i else 0)

lemma private_nonneg (a:Fin n→ℝ) {d:ℝ} (ap:∀i,0<a i) (dn:0≤d) (s:ℕ) (i:Fin n):
    0≤⟪full a d s,EuclideanSpace.single i d⟫:=by
  rw [full,single_read];split
  · exact mul_nonneg (mul_nonneg dn (ap _).le) dn
  · simp

lemma private_own (a:Fin n→ℝ) (d:ℝ) (i:Fin n):
    ⟪full a d i,EuclideanSpace.single i d⟫=0:=by simp only [full,single_read,Nat.lt_irrefl,ite_false,zero_mul]

lemma private_next (a:Fin n→ℝ) (d:ℝ) (i:Fin n):
    full a d (i.val+1)=full a d i+a i • EuclideanSpace.single i d:=by
  ext j
  simp only [full,tab,PiLp.toLp_apply,PiLp.add_apply,PiLp.smul_apply,PiLp.single_apply,smul_eq_mul]
  by_cases h:j=i
  · subst j;simp [mul_comm]
  · have eq:j.val≠i.val:=fun z=>h (Fin.ext z)
    have iff : j ≤ i ↔ j < i:=le_iff_lt_or_eq.trans (or_iff_left h)
    simp [h,iff]

lemma private_zero (a:Fin n→ℝ) (d:ℝ):full a d 0=0:=by ext;simp [full,tab]
lemma private_terminal (a:Fin n→ℝ) (d:ℝ) (s:ℕ):
    ⟪full a d s,full a d n⟫≤⟪full a d n,full a d n⟫:=by
  simp only [full,tab_dot];apply Finset.sum_le_sum;intro i _
  simp only [i.isLt,ite_true];split <;> first | exact le_rfl | nlinarith only [sq_nonneg (d*a i)]
lemma private_size (a:Fin n→ℝ) (d:ℝ):
    ⟪full a d n,full a d n⟫=d^2*∑i,(a i)^2:=by
  simp only [full,tab_dot,Fin.isLt,ite_true,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;ring

end
end LogisticRenewal.Period

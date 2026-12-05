import LongTails.Proofs.SeparableLogisticThirdReturn
import LongTails.Proofs.SeparableLogisticTripleTour

namespace LogisticThreeRow.Geometry
open scoped BigOperators
noncomputable section
abbrev I := Fin 3
structure Orbit where
  G : I→I→ℝ
  sym : ∀i j,G i j=G j i
  diag : ∀i,G i i=1
  corr : ∀i j,|G i j|≤1
  w : I→ℝ
  wn : ∀i,0≤w i
  dual : ∀i,1≤∑j,w j*G j i
  q : ℕ→I→ℝ
  qn : ∀t i,0≤q t i
  s : ℕ→I→ℝ
  step : ∀t i,s (t+1) i=s t i+∑j,q t j*G j i
variable (A:Orbit)
def W := ∑i,A.w i
def V (t:ℕ):=∑i,A.w i*A.s t i
def cum (t:ℕ) (i:I):=∑j∈Finset.range t,A.q j i
def mass (t:ℕ):=∑i,cum A t i
def bill (s t:ℕ) (i:I):=cum A t i-cum A s i
lemma weight : 0≤W A:=Finset.sum_nonneg fun i _=>A.wn i
lemma more (t:ℕ) (i:I):cum A (t+1) i=cum A t i+A.q t i:=Finset.sum_range_succ ..
lemma nondecr (i:I):Monotone (fun t=>cum A t i):=monotone_nat_of_le_succ fun j=>by rw [more];linarith only [A.qn j i]
lemma bn {s t:ℕ} (st:s≤t) (i:I):0≤bill A s t i:=sub_nonneg.mpr (nondecr A i st)
lemma total (s t:ℕ):∑i,bill A s t i=mass A t-mass A s:=Finset.sum_sub_distrib ..
lemma mm : Monotone (mass A):=fun _ _ st=>Finset.sum_le_sum fun i _=>nondecr A i st
lemma ms (t:ℕ):mass A (t+1)-mass A t=∑i,A.q t i:=by
  rw [←total];apply Finset.sum_congr rfl;intro i _;rw [bill,more];ring
lemma global (t:ℕ) (i:I):A.s t i=A.s 0 i+∑j,cum A t j*A.G j i:=by
  induction t with
  | zero=>simp [cum]
  | succ t ih=>rw [A.step,ih,add_assoc,←Finset.sum_add_distrib];congr 1;apply Finset.sum_congr rfl;intro j _;rw [more,add_mul]
lemma move (s t:ℕ) (i:I):A.s t i-A.s s i=∑j,bill A s t j*A.G j i:=by
  rw [global A t i,global A s i,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro j _;rw [bill,sub_mul]
lemma drift {s t:ℕ} (st:s≤t) (i:I):|A.s t i-A.s s i|≤mass A t-mass A s:=by
  rw [move,←total];apply (Finset.abs_sum_le_sum_abs ..).trans;apply Finset.sum_le_sum;intro j _;rw [abs_mul,abs_of_nonneg (bn A st j)]
  exact mul_le_of_le_one_right (bn A st j) (A.corr j i)
lemma gain {s t:ℕ} (st:s≤t):mass A t-mass A s≤V A t-V A s:=by
  rw [V,V,←Finset.sum_sub_distrib]
  simp only [←mul_sub,move,Finset.mul_sum]
  rw [Finset.sum_comm,←total]
  apply Finset.sum_le_sum;intro j _
  calc
    _≤bill A s t j*(∑i,A.w i*A.G i j):=le_mul_of_one_le_right (bn A st j) (A.dual j)
    _=_:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;rw [A.sym i j];ring
lemma vm:Monotone (V A):=fun _ _ st=>by linarith only [gain A st,mm A st]
lemma cover {s t:ℕ} {h:ℝ} (covered:∀i,∃j,s≤j ∧ j≤t ∧ A.s j i≤h):
    V A s≤W A*(h+(mass A t-mass A s)):=by
  rw [V,W,Finset.sum_mul];apply Finset.sum_le_sum;intro i _
  obtain ⟨j,sj,jt,low⟩:=covered i
  have d:=(abs_le.mp (drift A sj i)).1
  exact mul_le_mul_of_nonneg_left (by linarith only [d,low,mm A jt]) (A.wn i)
def angle (e:I≃I):=1+A.G (e 0) (e 1)
def pair (e:I≃I) (t:ℕ):=A.s t (e 0)+A.s t (e 1)
lemma perm (e:I≃I) (f:I→ℝ):∑i,f i=f (e 0)+f (e 1)+f (e 2):=
  LongTails.Proofs.SeparableLogisticTriplePair.sum_three e f
end
end LogisticThreeRow.Geometry

namespace LogisticThreeRow.Geometry
open LongTails.Proofs.SeparableLogisticThirdReturn
open scoped BigOperators
noncomputable section
lemma return_mass (z : Orbit) (e : I ≃ I) (τ : ℝ) {s t : ℕ} (st : s≤t)
    (hδ : 0<angle z e) (slow : angle z e≤1/2)
    (order : z.G (e 2) (e 0) ≤ z.G (e 2) (e 1))
    (feas : ∀ i,0≤z.s s i) (endFeas : 0≤z.s t (e 1))
    (touch : z.s t (e 2)≤τ) (pt : 0≤τ)
    (cut : 8*(∑ i,z.w i)*τ ≤ V z s)
    (level : 8*(∑ i,z.w i)*pair z e s ≤ V z s) :
    V z s ≤ 4*angle z e*(∑ i,z.w i)*(mass z t-mass z s) := by
  let b := -z.G (e 2) (e 0)
  let d := -z.G (e 2) (e 1)
  let W := ∑ i,z.w i
  let δ := angle z e
  have E : z.G (e 0) (e 1)=δ-1 := by dsimp only [δ,angle];ring
  have F : z.G (e 1) (e 0)=δ-1 := (z.sym ..).trans E
  have G (a b : Fin 3) : z.G (e a) (e b)=z.G (e b) (e a) := z.sym ..
  have w0 := z.dual (e 0)
  have w1 := z.dual (e 1)
  rw [perm e] at w0 w1
  simp only [z.diag,mul_one,F,E] at w0 w1
  have rb := abs_le.mp (z.corr (e 2) (e 0))
  have rd := abs_le.mp (z.corr (e 2) (e 1))
  have wx : W=z.w (e 0)+z.w (e 1)+z.w (e 2) := perm e _
  obtain ⟨l,⟨lp,lu⟩,c₀,c₁,c₂⟩ := coefficients (δ:=δ) (b:=b) (d:=d) hδ slow (neg_le_neg order) (by dsimp only [b];linarith only [rb.1] : b≤1)
    (by dsimp only [d];linarith only [rd.2] : -1≤d)
    (by dsimp only [b];linarith only [w0]) (by dsimp only [d];linarith only [w1])
    (z.wn (e 0)) (z.wn (e 1)) (z.wn (e 2))
  let H := fun i => bill z s t (e i)
  have hp (i) : 0≤H i := bn z st _
  have sum := total z s t
  have s₂ := move z s t (e 1)
  have s₃ := move z s t (e 2)
  rw [perm e] at sum s₂ s₃
  change H 0+H 1+H 2=_ at sum
  rw [E,z.diag,mul_one] at s₂
  rw [G 0 2,G 1 2,z.diag,mul_one] at s₃
  have db : z.G (e 2) (e 0)= -b := (neg_neg _).symm
  have dd : z.G (e 2) (e 1)= -d := (neg_neg _).symm
  rw [dd] at s₂
  rw [db,dd] at s₃
  change _=H 0*(δ-1)+H 1+H 2*(-d) at s₂
  change _=H 0*(-b)+H 1*(-d)+H 2 at s₃
  have wv : V z s=z.w (e 0)*z.s s (e 0)+z.w (e 1)*z.s s (e 1)+z.w (e 2)*z.s s (e 2) :=
    perm e _
  have vp : 0≤V z s := Finset.sum_nonneg fun i _ => mul_nonneg (z.wn i) (feas i)
  apply excursion vp wx (z.wn _) (z.wn _) (z.wn _) (feas _) (feas _) lu wv level
    (f':=z.s t (e 2)-l*z.s t (e 1))
    (by linarith only [touch,mul_nonneg lp endFeas]) cut pt
  change _≤2*δ*W*(mass z t-mass z s)
  rw [←sum,wx]
  nlinarith only [mul_le_mul_of_nonneg_right c₀ (hp 0),mul_le_mul_of_nonneg_right c₁ (hp 1),
    mul_le_mul_of_nonneg_right c₂ (hp 2),congrArg (fun t : ℝ => z.w (e 2)*t) s₃,
    congrArg (fun t : ℝ => z.w (e 2)*l*t) s₂]


end
end LogisticThreeRow.Geometry

namespace LogisticThreeRow.Geometry
open LongTails.Proofs.SeparableLogisticTripleTour (prefix_sum)
noncomputable section
lemma complete (z : Orbit) (e : I ≃ I) (τ L : ℝ)
    {s k t : ℕ} (u : s+2*k≤t)
    (ht : 0≤τ) (norm : 1≤L) (small : 128*(∑ i,z.w i)*τ ≤ 1)
    (pos : ∀ j,s≤j → j≤t → 1/2 ≤ V z j)
    (feas : ∀ j,s≤j → j<t → ∀ i,0≤z.s j i)
    (orientation : z.G (e 2) (e 0)≤z.G (e 2) (e 1))
    (cov : ∀ i,∃ j,s≤j ∧ j≤t ∧ z.s j i≤τ)
    (last : ∃ j,s+2*k≤j ∧ j<t ∧ z.s j (e 2)≤τ)
    (both : ∀ j<k,pair z e (s+2*j) ≤
        2*τ+2*(mass z (s+2*(j+1))-mass z (s+2*j)))
    (len : angle z e*k≤8*L) (ap : 0<angle z e) :
    (k+1:ℕ) ≤ 128*(∑ i,z.w i)*(mass z t-mass z s)*L := by
  let W := ∑ i,z.w i
  let M := mass z t-mass z s
  let δ := angle z e
  have wp : 0≤W := Finset.sum_nonneg fun i _ => z.wn i
  have ro {a b : ℕ} (h : a≤b) := mm z h
  have coverMass : 1/2 ≤ W*(τ+M) := (pos s le_rfl (by omega)).trans (cover z cov)
  have WM : 1 ≤ 4*(W*M) := by nlinarith only [coverMass,small]
  have wm : 0≤W*M := mul_nonneg wp (sub_nonneg.mpr (ro (by omega : s≤t)))
  have pay : W*M ≤ W*M*L := le_mul_of_one_le_right wm norm
  have bound : (k:ℝ) ≤ 112*W*M*L := by
    by_cases angleLarge : 1/2 ≤ δ
    · have a := mul_le_mul_of_nonneg_right angleLarge (Nat.cast_nonneg k (α:=ℝ))
      change δ*k ≤ _ at len
      nlinarith only [a,len,mul_le_mul_of_nonneg_right WM (by linarith only [norm] : 0≤L),
        mul_nonneg wm (by linarith only [norm] : 0≤L)]
    by_cases slow : ∃ j<k,8*W*pair z e (s+2*j) ≤ V z (s+2*j)
    · obtain ⟨j,jk,low⟩ := slow
      obtain ⟨h,hk,ht',touch⟩ := last
      let v := s+2*j
      have vs : s≤v := by dsimp only [v];omega
      have vh : v≤h := by dsimp only [v];omega
      have vlow := pos v vs (by omega)
      have obs := return_mass z e τ vh ap (le_of_not_ge angleLarge) orientation
        (feas v vs (by omega)) (feas h (by omega) ht' _) touch ht
        (by change 8*W*τ≤_;linarith only [small,vlow,mul_nonneg wp ht]) low
      change V z v ≤ 4*δ*W*(mass z h-mass z v) at obs
      have limb : mass z h-mass z v≤M := by dsimp only [M];linarith only [ro vs,ro ht'.le]
      have gain : 1/2 ≤ 4*δ*W*M := vlow.trans <| obs.trans
        (mul_le_mul_of_nonneg_left limb (by positivity [ap]))
      have result : (k:ℝ) ≤ 64*W*M*L := by
        apply (mul_le_mul_iff_right₀ ap).mp
        change δ*k ≤ _
        nlinarith only [len,mul_le_mul_of_nonneg_right gain (by linarith only [norm] : 0≤L)]
      nlinarith only [result,mul_nonneg wm (by linarith only [norm] : 0≤L)]
    · push Not at slow
      let V (j : ℕ) := mass z (s+2*j)
      have h := prefix_sum (M:=V) (W:=64*W) k (by
        intro j jk
        have H := slow j jk
        have Q := pos (s+2*j) (by omega) (by omega)
        have a := mul_le_mul_of_nonneg_left (both j jk) wp
        change 1≤64*W*(mass z (s+2*(j+1))-mass z (s+2*j))
        nlinarith only [a,H,Q,small])
      have d : V k-V 0 ≤ M := by
        dsimp only [V,M];simp only [Nat.mul_zero,Nat.add_zero,sub_le_sub_iff_right]
        exact ro u
      have cmp := mul_le_mul_of_nonneg_left d wp
      nlinarith only [cmp,h,pay,wm]
  rw [Nat.cast_add_one]
  nlinarith only [bound,WM,pay,wm]

end
end LogisticThreeRow.Geometry

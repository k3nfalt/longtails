import LongTails.Proofs.SeparableLogisticIsotonic.CoarseBoundary
namespace LogisticRenewal.Motif
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal

def expense (m : ℕ→ℕ) (p e v : ℕ→ℝ) (j : ℕ) :=
    ∑q∈Finset.range j,∑i∈Finset.range (m q),value (p q) (e q) (v (ends m q+i))
def paid (m : ℕ→ℕ) (p e : ℕ→ℝ) (j:ℕ) (B : ℝ):=∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→expense m p e v j≤B

lemma one_charge {p e : ℝ} (en : 0<e) (room : p^2≤4*e) (u : ℝ) : value p e u≤4:=by
  apply (mul_le_mul_iff_right₀ en).mp
  unfold value;nlinarith only [sq_nonneg (p-e*u),room]

lemma complete {J : ℕ} (selected : ℕ→Prop) (k m : ℕ→ℕ) (a p e:ℕ→ℝ) {b c B : ℝ}
    (bp:0<b) (cn:0≤c) (Bn:0≤B) (kp:∀j,0<k j) (mp:∀j,0<m j)
    (en : ∀j<J,0≤e j) (clip : ∀j<J,p j≤e j/(64*b))
    (linear : ∀j<J,(m j:ℝ)*p j=64*total a (ends k j) (k j))
    (quad : ∀j<J,64^2*(∑i∈Finset.range (k j),(a (ends k j+i))^2)≤(m j:ℝ)*e j)
    (fees : ∀j≤J,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→∑i∈Finset.range (ends k j),contact (a i*v i)≤c)
    (low : ∀j<J,selected j→past a (ends k j) (1/b)≤B)
    (single : ∀j<J,selected j→m j=1 ∧ 0<e j ∧ p j^2≤4*e j)
    (follow : ∀j<J,¬selected j→j+1<J ∧ selected (j+1)) :
    ∀t≤J,paid m p e t (B+4) :=by
  have cheap j (jl:j<J) (sel:selected j) : paid m p e j B:=by
    intro v vp vm
    exact (coarse_boundary a k m p e bp cn kp mp j (fun x h=>en x (h.trans jl))
      (fun x h=>clip x (h.trans jl)) (fun x h=>linear x (h.trans jl))
      (fun x h=>quad x (h.trans jl)) (fees j jl.le) v vp vm).trans (low _ jl sel)
  intro t tm
  cases t with
  | zero => intro v vp vm;simpa [expense] using (show (0:ℝ)≤B+4 by linarith)
  | succ j =>
    have jl:j<J:=by omega
    by_cases sel:selected j
    · intro v vp vm;obtain ⟨one,pos,room⟩:=single _ jl sel
      have last:=one_charge pos room (v (ends m j))
      have bnd:=cheap j jl sel v vp vm
      unfold expense at bnd ⊢;rw [Finset.sum_range_succ,one];simp only [Finset.sum_range_one,Nat.add_zero]
      linarith only [last,bnd]
    · obtain ⟨after,ss⟩:=follow _ jl sel
      intro v vp vm;exact (cheap _ after ss _ vp vm).trans (by linarith)

lemma middle (m : ℕ→ℕ) (p e v : ℕ→ℝ) (vm : Monotone v) (vp : ∀i,0<v i)
    (j l : ℕ) (lp : 0<l) (endp : l≤m j) {C:ℝ} (en : 0≤e j)
    (start : paid m p e j C) (finish : paid m p e (j+1) C) :
    expense m p e v j+ ∑i∈Finset.range l,value (p j) (e j) (v (ends m j+i))≤C:=by
  let u:=mean (fun i=>v (ends m j+i)) l
  have up : 0<u:=div_pos (Finset.sum_pos (fun i _=>vp (ends m j+i))
    ⟨0,Finset.mem_range.mpr lp⟩) (by exact_mod_cast lp)
  let w i:=if i<ends m j then v i else u
  have wp i : 0<w i:=by dsimp only [w];split <;> first | exact vp _ | exact up
  have wm : Monotone w:=by
    intro x y xy;by_cases left:x<ends m j
    · by_cases right:y<ends m j
      · simpa only [w,ite_eq_left left,ite_eq_left right] using vm xy
      · simp only [w,ite_eq_left left,ite_eq_right right];apply le_mean lp;intro i _;apply vm;omega
    · have right:¬y<ends m j:=by omega
      simp only [w,ite_eq_right left,ite_eq_right right,le_refl]
  have eq : expense m p e w j=expense m p e v j:=by
    unfold expense;apply Finset.sum_congr rfl;intro d hd;apply Finset.sum_congr rfl;intro i hi
    have bound:=Finset.mem_range.mp hi
    have mx : ends m (d+1)≤ends m j:=by
      dsimp only [ends];apply Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_range.mp hd))
    rw [next] at mx
    change value _ _ (if _ then _ else _)=_;rw [ite_eq_left (by omega)]
  have h₀:=start v vp vm
  have h₁:=finish w wp wm
  change expense m p e w (j+1)≤C at h₁
  have ex : expense m p e w (j+1)=expense m p e w j+(m j:ℝ)*value (p j) (e j) u:=by
    unfold expense;rw [Finset.sum_range_succ]
    simp [w]
  rw [ex,eq] at h₁
  have part:=block (p:=p j) (e:=e j) l lp (fun i=>v (ends m j+i)) en
  apply (add_le_add_right part _).trans
  by_cases pos : 0≤value (p j) (e j) u
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast endp) pos) _).trans h₁
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg l) (le_of_not_ge pos))).trans h₀
end
end LogisticRenewal.Motif

import LongTails.Proofs.SeparableLogisticPairExtension.History

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open SeparableLogisticNestedPair
noncomputable section
variable {D:Schedule} {b m τ:ℝ} {C:ℕ}

def history (ρ:ℝ) (w:ℕ→ℝ) : ℕ→ℝ
  | 0=>0
  | h+1=>ρ*(history ρ w h+w h)

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope


namespace LongTails.Proofs.SeparableLogisticPairExtension.Filter
noncomputable section

def filter (s:ℝ) (w:ℕ→ℝ) (z:ℝ) : ℕ→ℝ
  | 0=>z
  | i+1=>s*(filter s w z i+w i)

def previous (s:ℝ) (w:ℕ→ℕ→ℝ) (k:ℕ) : ℕ→ℝ
  | 0=>0
  | h+1=>filter s (w h) (previous s w k h) k

lemma block {s M z:ℝ} (sp:0≤s) (su:s≤1/2) (mp:0≤M) (w:ℕ→ℝ) {J:ℕ} (cap:∀j<J,w j≤M) :
    ∀j≤J,filter s w z j≤s^j*z+2*s*M := by
  intro j hj
  induction j with
  | zero=>simp only [filter,pow_zero,one_mul];linarith only [mul_nonneg sp mp]
  | succ j ih=>
    rw [filter,pow_succ]
    have v:=mul_le_mul_of_nonneg_left (add_le_add (ih (by omega)) (cap j (by omega))) sp
    nlinarith only [v,mul_le_mul_of_nonneg_right su (mul_nonneg sp mp)]

lemma domination {s ρ A:ℝ} (sp:0≤s) (su:s≤1/2) (scale:s≤2*ρ) (ap:0≤A) (K:ℕ)
    (paid:s^K≤ρ/2) (M:ℕ→ℝ) (C:ℕ) (positive:∀h<C,0≤M h) (memory:∀h,h+1<C→ρ*M h≤M (h+1))
    (w:ℕ→ℕ→ℝ) (cap:∀h,h<C→∀j<K,w h j≤A*M h) :
    (∀h,h<C→previous s w K h≤8*A*M h) ∧
      ∀h,h<C→∀j<K,filter s (w h) (previous s w K h) j+w h j≤10*A*M h := by
  have entry:∀h,h<C→previous s w K h≤8*A*M h:=by
    intro h hc
    induction h with
    | zero=>change 0≤8*A*M 0;positivity [positive 0 hc]
    | succ h ih=>
      have Z:=block sp su (mul_nonneg ap (positive h (by omega))) (w h) (cap h (by omega)) K (le_refl K) (z:=previous s w K h)
      have t:=mul_le_mul_of_nonneg_left (ih (by omega)) (pow_nonneg sp K)
      have p:=mul_le_mul_of_nonneg_right paid (show 0≤8*A*M h by positivity [positive h (by omega)])
      have r:=mul_le_mul_of_nonneg_right scale (show 0≤A*M h by positivity [positive h (by omega)])
      have m:=mul_le_mul_of_nonneg_left (memory h hc) (show 0≤8*A by positivity)
      change filter s (w h) (previous s w K h) K≤_
      nlinarith only [Z,t,p,r,m]
  refine ⟨entry,?_⟩
  intro h hc j hj
  have Z:=block sp su (mul_nonneg ap (positive h (by omega))) (w h) (cap h (by omega)) j hj.le (z:=previous s w K h)
  have rate:=pow_le_one₀ sp (by linarith only [su] : s≤1) (n:=j)
  have t:=mul_le_mul_of_nonneg_left (entry h hc) (pow_nonneg sp j)
  have p:=mul_le_mul_of_nonneg_right rate (show 0≤8*A*M h by positivity [positive h (by omega)])
  have r:=mul_le_mul_of_nonneg_right su (show 0≤A*M h by positivity [positive h (by omega)])
  nlinarith only [Z,t,p,r,cap h hc j hj]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Filter

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open SeparableLogisticNestedPair
noncomputable section

def fineMass (D:Schedule) (r i:ℕ):=
  D.amount r (i/2) (decide (i%2=0))+(if i=0 then D.weight r else 0)

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
noncomputable section

lemma local_memory {ρ m W : ℝ} (rp : 0≤ρ) (ru : ρ≤1/2) (wp : 0≤W)
    (M : ℕ→ℝ) (C d : ℕ) (small : 2*ρ^d*W≤m)
    (lo : ∀j<C,m≤M j) (hi : ∀j<C,M j≤W)
    (nn : ∀j<C,0≤M j) (decay : ∀j,j+1<C→ρ*M j≤M (j+1))
    (j : ℕ) (jc : j<C) : history ρ M j≤((d:ℝ)+1)*M j := by
  have global (i : ℕ) (ic : i≤C) : history ρ M i≤2*W:=by
    induction i with
    | zero=>change 0≤2*W; positivity
    | succ i ih=>
      change ρ*(history ρ M i+M i)≤2*W
      have v:=mul_le_mul_of_nonneg_left (add_le_add (ih (by omega)) (hi i (by omega))) rp
      nlinarith only [v,mul_le_mul_of_nonneg_right ru wp,wp]
  have recent (a k : ℕ) (fit : a+k<C) :
      history ρ M (a+k)≤ρ^k*history ρ M a+(k:ℝ)*M (a+k) := by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [←Nat.add_assoc,history,pow_succ,Nat.cast_succ]
      have v:=mul_le_mul_of_nonneg_left (ih (by omega)) rp
      have u:=decay (a+k) (by omega)
      have v':=mul_le_mul_of_nonneg_left u (show 0≤(k:ℝ)+1 by positivity)
      nlinarith only [v,v']
  by_cases short : j≤d
  · have v:=recent 0 j (by simpa using jc)
    simp only [history,mul_zero,zero_add] at v
    exact v.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j≤d+1 by omega)) (nn j jc))
  · let a:=j-d
    have addr : a+d=j:=by dsimp [a];omega
    have v:=recent a d (by omega)
    rw [addr] at v
    have u:=mul_le_mul_of_nonneg_left (global a (by omega)) (pow_nonneg rp d)
    nlinarith only [v,u,small,lo j jc]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

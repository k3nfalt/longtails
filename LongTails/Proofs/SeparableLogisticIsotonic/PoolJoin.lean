import LongTails.Proofs.SeparableLogisticIsotonic.PoolCertificate
namespace LogisticRenewal.Motif
noncomputable section
open LogisticRenewal.Weighted

lemma Grain.join {p d:ℕ→ℝ} (pp:∀i,0<p i) (dp:∀i,0<d i) {s k l:ℕ} (kp:0<k)
    (X:Grain p d s k) (Z:Grain p d (s+k) (l+1))
    (head:X.R.height=height p (pulseEnergy p d) s k)
    (tail:∀t≤l,roll (pulseEnergy p d) (s+k) t≤X.R.height*roll p (s+k) t):
    ∃Y:Grain p d s (k+(l+1)),Y.R=.join X.R Z.R:=by
  let e:=pulseEnergy p d
  let h:=X.R.height
  let s₁:=roll p s k; let v₁:=roll e s k
  let s₂:=roll p (s+k) (l+1);let v₂:=roll e (s+k) (l+1)
  have h1 : 0<s₁:=roll_pos p pp s kp
  have h2 : 0<s₂:=roll_pos p pp (s+k) (Nat.zero_lt_succ _)
  have vpos : 0<v₁:=roll_pos e (fun i=>sq_pos_of_pos (mul_pos (pp _) (dp _))) s kp
  have exactH : h*s₁=v₁:=by change X.R.height*_=v₁;rw [head];exact div_mul_cancel₀ _ h1.ne'
  have valid:X.R.height=X.R.energy/X.R.mass:=by rw [X.energy,X.mass,head];rfl
  have sumS : roll p s (k+(l+1))=s₁+s₂:=roll_add ..
  have sumV : roll e s (k+(l+1))=v₁+v₂:=roll_add ..
  let r:=Recipe.join X.R Z.R
  have hr :r.height=max h ((v₁+Z.R.height*s₂)/(s₁+s₂)):=by
    simp only [r,Recipe.height,X.energy,X.mass,Z.mass];rfl
  have load:HAdd.hAdd s₁ s₂>0:=add_pos h1 h2
  have ort : Z.R.height≤h ∨ Z.R.height*s₂=v₂:=by
    by_cases small:Z.R.height≤h
    · exact Or.inl small
    · obtain ⟨t,tp,tm,at'⟩:=Z.owns
      rcases eq_or_lt_of_le tm with rfl|lt
      · exact Or.inr at'.symm
      · have tt:=tail t (by omega);rw [at'] at tt
        exact False.elim (small ((mul_le_mul_iff_left₀ (roll_pos p pp (s+k) tp)).mp tt))
  have peak : r.height = max h ((v₁+v₂)/(s₁+s₂)):=by
    rw [hr];rcases ort with small|same
    · have v2b : v₂≤Z.R.height*s₂:=Z.above _ le_rfl
      have zh:=mul_le_mul_of_nonneg_right small h2.le
      have rsmall:(v₁+Z.R.height*s₂)/(s₁+s₂)≤h := (div_le_iff₀ load).mpr (by rw [mul_add,exactH];linarith only [zh])
      have vsmall:(v₁+v₂)/(s₁+s₂)≤h := (div_le_iff₀ load).mpr (by rw [mul_add,exactH];linarith only [zh,v2b])
      rw [max_eq_left rsmall,max_eq_left vsmall]
    · rw [same]
  have hbound : h≤r.height:=peak ▸ le_max_left ..
  have final : v₁+v₂≤r.height*(s₁+s₂):=(div_le_iff₀ load).mp (peak ▸ le_max_right ..)
  refine ⟨⟨r,⟨X.valid,Z.valid,X.mass ▸ h1,X.energy ▸ vpos,valid⟩,?_,?_,?_,?_,?_⟩,rfl⟩
  · rw [word_add];exact congrArg₂ List.append X.chronological Z.chronological
  · rw [sumS];exact congrArg₂ HAdd.hAdd X.mass Z.mass
  · change _=roll e s (k+(l+1));rw [sumV];exact congrArg₂ HAdd.hAdd X.energy Z.energy
  · intro i im
    by_cases small:i≤k
    · exact (X.above _ small).trans (mul_le_mul_of_nonneg_right hbound (Finset.sum_nonneg (fun _ _=>(pp _).le)))
    by_cases full:i=k+(l+1)
    · subst i;change roll e _ _≤_;rw [sumV,sumS];exact final
    let t:=i-k
    have tcap:t≤l:=by dsimp [t];omega
    have ie:i=k+t:=by dsimp [t];omega
    change roll e s i≤_
    rw [ie,roll_add e s k t,roll_add p s k t]
    have bound':=tail t tcap
    apply le_trans _ (mul_le_mul_of_nonneg_right hbound (add_nonneg h1.le (Finset.sum_nonneg (fun _ _=>(pp _).le))))
    change v₁+roll e (s+k) t≤h*(s₁+roll p (s+k) t)
    rw [mul_add,exactH];exact add_le_add_right bound' _
  · rcases le_total ((v₁+v₂)/(s₁+s₂)) h with low|big
    · refine ⟨k,kp,by omega,?_⟩;rw [peak,max_eq_left low];exact exactH.symm
    · refine ⟨k+(l+1),by omega,le_rfl,?_⟩
      change roll e _ _=_;rw [sumV,sumS,peak,max_eq_right big,div_mul_cancel₀ _ load.ne']
end
end LogisticRenewal.Motif

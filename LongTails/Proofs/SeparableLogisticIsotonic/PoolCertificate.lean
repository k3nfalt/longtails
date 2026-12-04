import LongTails.Proofs.SeparableLogisticIsotonic.PoolBudget
namespace LogisticRenewal.Motif
noncomputable section
open LogisticRenewal.Weighted
def pulseEnergy (p d : ℕ→ℝ) (i:ℕ) := (p i*d i)^2

structure Grain (p d:ℕ→ℝ) (s n:ℕ) where
  R : Recipe
  valid : R.Valid
  chronological : R.word=word p d s n
  mass : R.mass=roll p s n
  energy : R.energy=roll (pulseEnergy p d) s n
  above : ∀l≤n,roll (pulseEnergy p d) s l≤R.height*roll p s l
  owns : ∃l,0<l ∧ l≤n ∧ roll (pulseEnergy p d) s l=R.height*roll p s l

lemma one_grain (p d:ℕ→ℝ) (pp:∀i,0<p i) (dp:∀i,0<d i) (s:ℕ) :
    ∃ X:Grain p d s 1, X.R.fee=(1/d s)^2:=by
  let r:=Recipe.mark (p s) (d s) .empty
  have ps:=pp s
  have sq:=sq_nonneg (p s*d s)
  have pos : 0≤(p s*d s)^2/p s:=div_nonneg sq ps.le
  have high : r.height=(p s*d s)^2/p s:=by simpa [r,Recipe.height,Recipe.mass,Recipe.energy] using max_eq_right pos
  have eq : roll (pulseEnergy p d) s 1=r.height*roll p s 1:=by simp [roll,pulseEnergy,high,ps.ne']
  refine ⟨⟨r,⟨pp _,dp _,trivial⟩,by simp [r,Recipe.word,word,List.ofFn_succ],by simp [r,Recipe.mass,roll],
    by simp [r,Recipe.energy,roll,pulseEnergy],?_,⟨1,by decide,le_rfl,eq⟩⟩,?_⟩
  · intro l ll;interval_cases l
    · simp [roll]
    · exact eq.le
  · simp [r,Recipe.fee]

lemma Grain.append {p d:ℕ→ℝ} (pp:∀i,0<p i) (dp:∀i,0<d i) {s n:ℕ} (X:Grain p d s n) :
    ∃ Z:Grain p d s (n+1), Z.R.fee = X.R.fee+(1/d (s+n))^2:=by
  let e:=pulseEnergy p d
  let r:=Recipe.mark (p (s+n)) (d (s+n)) X.R
  have ps : 0<roll p s (n+1):=roll_pos p pp s (Nat.zero_lt_succ _)
  have s1 : roll p s (n+1)=roll p s n+p (s+n):=Finset.sum_range_succ ..
  have v1 : roll e s (n+1)=roll e s n+(p (s+n)*d (s+n))^2:=Finset.sum_range_succ ..
  have ht : r.height=max X.R.height (height p e s (n+1)):=by
    dsimp only [r,Recipe.height,height];rw [X.energy,X.mass,s1,v1]
  have bd:=le_max_right X.R.height (height p e s (n+1))
  have top:roll e s (n+1)≤r.height*roll p s (n+1):=by rw [ht];exact (div_le_iff₀ ps).mp bd
  refine ⟨⟨r,⟨pp _,dp _,X.valid⟩,?_,?_,?_,?_,?_⟩,rfl⟩
  · rw [word_add];simp [r,Recipe.word,X.chronological,word,List.ofFn_succ]
  · rw [s1,←X.mass];rfl
  · change _=roll e s (n+1);rw [v1,←X.energy];rfl
  · intro l lm;rcases eq_or_lt_of_le lm with rfl|lt
    · exact top
    · have lm':l≤n:=by omega
      have rn : 0≤roll p s l:=Finset.sum_nonneg (fun _ _=>(pp _).le)
      exact (X.above _ lm').trans (mul_le_mul_of_nonneg_right (ht ▸ le_max_left ..) rn)
  · rcases le_total X.R.height (height p e s (n+1)) with hi|hi
    · refine ⟨n+1,Nat.zero_lt_succ _,le_rfl,?_⟩
      rw [ht,max_eq_right hi];exact (div_mul_cancel₀ _ ps.ne').symm
    · obtain ⟨l,lp,lm,ll⟩:=X.owns
      exact ⟨l,lp,by omega,by rw [ht,max_eq_left hi];exact ll⟩

lemma grain_complete {p d:ℕ→ℝ} (pp:∀i,0<p i) {s n:ℕ} (np:0<n) (X:Grain p d s n)
    (bound:∀l≤n,roll (pulseEnergy p d) s l≤height p (pulseEnergy p d) s n*roll p s l) :
    X.R.height=height p (pulseEnergy p d) s n:=by
  obtain ⟨l,lp,le,eq⟩:=X.owns
  have at':=bound l le;rw [eq] at at'
  exact le_antisymm ((mul_le_mul_iff_left₀ (roll_pos p pp s lp)).mp at')
    ((div_le_iff₀ (roll_pos p pp s np)).mpr (X.above n le_rfl))
end
end LogisticRenewal.Motif

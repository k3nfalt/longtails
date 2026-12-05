import LongTails.Proofs.SeparableLogisticIsotonic.PilotExteriorJoin

namespace LogisticRenewal.PilotFrontier.Frozen
open Motif Weighted
noncomputable section

def collateral : List Block → ℝ → ℝ → ℝ → ℝ → Prop
  | [], _, _, _, _ => True
  | A::L, M, E, z, C =>
    collateral L (M+A.tree.mass) (E+A.tree.energy) z C ∧
    (A.tree.height*M < E → rent L+(A.tree.mass+M+z)/A.tree.height ≤ C)

def LastGuards (a : ℕ → ℝ) (pos : ∀i,0<a i) (s n : ℕ) (C : ℝ) :=
  ∀ j<n, collateral (stream a pos 0 [] s) (roll a s (j+1)) (roll (fun i=>a i^2) s (j+1)) (a (s+j)) C

lemma equalRent (L : List Block) {H : ℝ} (same : ∀B∈L,B.tree.height=H) : rent L=blockMass L/H := by
  induction L with
  | nil => simp [rent,blockMass]
  | cons B L ih =>
    simp only [rent,blockMass,List.map_cons,List.sum_cons,add_div]
    rw [B.width,same B (List.mem_cons_self ..),ih (fun X h=>same X (List.mem_cons_of_mem _ h))]
    unfold blockMass;ring

lemma extendGuard (L ext : List Block) {M E z C H : ℝ} (same : ∀B∈L,B.tree.height=H)
    (old : collateral ext (M+blockMass L) (E+blockEnergy L) z C)
    (safe : E ≤ H*M ∨ rent ext+(M+blockMass L+z)/H ≤ C) :
    collateral (L++ext) M E z C := by
  induction L generalizing M E with
  | nil => simpa [blockMass,blockEnergy] using old
  | cons B L ih =>
    have tail A (hx:A∈L) := same A (List.mem_cons_of_mem _ hx)
    have hb := same B (List.mem_cons_self ..)
    have eb : B.tree.energy=H*B.tree.mass := by
      rw [←hb,B.attained,div_mul_cancel₀ _ B.mass_pos.ne']
    have m : blockMass (B::L)=B.tree.mass+blockMass L := rfl
    have e : blockEnergy (B::L)=B.tree.energy+blockEnergy L := rfl
    rw [m,e] at old;rw [m] at safe
    refine ⟨ih tail (by simpa only [add_assoc] using old) ?_,?_⟩
    · rcases safe with h|h
      · exact Or.inl (by nlinarith only [h,eb])
      · exact Or.inr (by simpa only [add_assoc] using h)
    · intro rise
      rw [hb] at rise ⊢
      rcases safe with h|h
      · exact (rise.not_ge h).elim
      · change rent (L++ext)+(B.tree.mass+M+z)/H ≤ C
        rw [rentAppend,equalRent L tail]
        calc
          _ = rent ext+(M+(B.tree.mass+blockMass L)+z)/H := by ring
          _ ≤ _ := h

lemma rightGuards {a : ℕ → ℝ} {pos : ∀i,0<a i} {s k l : ℕ} {q C : ℝ}
    (source : Scope a pos s (k+l) q C) (checked : LastGuards a pos s (k+l) C)
    (kp : 0 < k) (lp : 0 < l)
    (bound : ∀ j<k+l, roll (fun i=>a i^2) s j ≤ height a (fun i=>a i^2) s k * roll a s j)
    (room : roll a s (k+l-1)+2*a (s+(k+l-1)) ≤ q*height a (fun i=>a i^2) s k) :
    LastGuards a pos (s+k) l C := by
  intro j jl
  let H := height a (fun i=>a i^2) s k
  let L := stream a pos s [] k
  let E := fun i=>a i^2
  have endH : H*roll a s k=roll E s k := div_mul_cancel₀ _ (roll_pos a pos s kp).ne'
  have hp : 0 < H := div_pos (roll_pos E (fun i=>sq_pos_of_pos (pos i)) s kp) (roll_pos a pos s kp)
  obtain ⟨hist,order⟩ := streamSpan a pos s k
  have same := hist.flat pos order (fun i hi=>bound i (by omega)) endH
  have sum := source.prefix (by omega : k<k+l)
  rw [sum]
  apply extendGuard _ _ same
  · have base := checked (k+j) (by omega)
    have m := roll_add a s k (j+1)
    have e := roll_add E s k (j+1)
    change collateral _ (roll a s (k+j+1)) (roll E s (k+j+1)) _ _ at base
    rw [Nat.add_assoc,m,e] at base
    rw [hist.totals.1,hist.totals.2]
    simpa only [Nat.add_assoc,add_comm (roll a s k),add_comm (roll E s k)] using base
  · rw [hist.totals.1]
    by_cases later : j+1<l
    · left
      have lim := bound (k+(j+1)) (by omega)
      change roll E s (k+(j+1)) ≤ H*roll a s (k+(j+1)) at lim
      rw [roll_add E s k (j+1),roll_add a s k (j+1)] at lim
      change roll E (s+k) (j+1)≤H*roll a (s+k) (j+1)
      nlinarith only [lim,endH]
    · right
      have final : k+l-1=k+j := by omega
      rw [final] at room
      have eqn : roll a (s+k) (j+1)=roll a (s+k) j+a (s+k+j) := Finset.sum_range_succ ..
      rw [source.booked]
      have bill : roll a (s+k) (j+1) + roll a s k + a (s+k+j) ≤ q*H := by
        rw [roll_add a s k j] at room
        rw [eqn];simp only [Nat.add_assoc] at room ⊢
        change _ ≤ q*(height a (fun i=>a i^2) s k)
        linarith only [room]
      change C-q+(roll a (s+k) (j+1)+roll a s k+a (s+k+j))/H ≤ C
      linarith only [(div_le_iff₀ hp).mpr bill]

end
end LogisticRenewal.PilotFrontier.Frozen

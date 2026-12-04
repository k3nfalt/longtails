import LongTails.Proofs.SeparableLogisticNestedStretches

namespace LongTails.Proofs.SeparableLogisticNestedSelection

inductive Stretches (A M : ℕ → ℝ) (m : ℝ) : ℕ → ℕ → ℕ → Prop where
  | last {s t : ℕ} : s<t → m≤A t-A s → 2*M t≤A t-A s → Stretches A M m 0 s t
  | next {r s t z : ℕ} : s<t → m≤A t-A s → 2*(A z-A t)≤A t-A s →
      Stretches A M m r t z → Stretches A M m (r+1) s z

lemma Stretches.times {A M : ℕ → ℝ} {m : ℝ} (mono : Monotone A) {d s z : ℕ}
    (H : Stretches A M m d s z) :
    ∃ t : ℕ → ℕ,t 0=s ∧ t (d+1)=z ∧
      (∀ j<d+1,t j<t (j+1) ∧ m≤A (t (j+1))-A (t j) ∧ t (j+1)≤z) ∧
      (∀ j<d,2*(A (t (j+2))-A (t (j+1)))≤A (t (j+1))-A (t j)) ∧
      2*M z≤A z-A (t d) := by
  induction H with
  | @last i j lt mass final =>
    let t:=fun a : ℕ=>if a=0 then i else j
    refine ⟨t,by simp [t],by simp [t],?_,by omega,by simpa [t] using final⟩
    intro a ha
    have eq : a=0 := by omega
    simpa [eq,t] using And.intro lt (And.intro mass (le_refl j))
  | @next d s i z si mass cut tail ih =>
    obtain ⟨f,first,last,ord,scale,endmass⟩:=ih
    let t:=fun j:ℕ=>match j with | 0=>s | a+1=>f a
    have zeroZ:=ord 0 (Nat.zero_lt_succ _)
    have iz : i≤z := by simpa only [first] using zeroZ.1.le.trans zeroZ.2.2
    refine ⟨t,rfl,last,?_,?_,endmass⟩
    · intro j hj
      cases j with
      | zero => simpa only [t,first] using And.intro si (And.intro mass iz)
      | succ j => exact ord j (by omega)
    · intro j hj
      cases j with
      | zero =>
        change 2*(A (f 1)-A (f 0))≤A (f 0)-A s
        rw [first] at *
        linarith only [cut,mono zeroZ.2.2]
      | succ j => exact scale j (by omega)

def width (K r : ℕ) : ℕ := (K+1)^r*(K+2)

lemma select (A M : ℕ → ℝ) (K r s : ℕ) {m : ℝ} (mono : Monotone A)
    (step : ∀ i,A i+M i≤A (i+1)) (floor : ∀ (i : ℕ), (s ≤ i) → (i < s+width K r) → m ≤ M i)
    (cap : A (s+width K r)-A s<(3/2:ℝ)^K*m) :
    ∃ t<s+width K r,Stretches A M m r s t := by
  have rad j : 0<width K j := by dsimp only [width];positivity
  induction r generalizing s with
  | zero =>
    have box : width K 0=K+2 := by simp [width]
    have first:=step s
    have base:=floor s le_rfl (by have z:=rad 0;omega)
    have one : m≤A (s+1)-A s := by linarith only [base,first]
    have found : ∃ j<K,2*M (s+j+1)≤A (s+j+1)-A s := by
      by_contra! no
      have growth (j : ℕ) (hj : j≤K) : (3/2:ℝ)^j*m≤A (s+j+1)-A s := by
        induction j with
        | zero => simpa using one
        | succ j ih =>
          have pos:=no j (by omega)
          have bill:=step (s+j+1)
          have old:=ih (by omega)
          rw [pow_succ]
          simp only [Nat.add_assoc] at pos bill old ⊢
          nlinarith only [pos,bill,old]
      have final:=growth K le_rfl
      have cover:=mono (show s+K+1≤s+width K 0 by omega)
      linarith only [final,cap,cover]
    obtain ⟨j,jK,cut⟩:=found
    refine ⟨s+j+1,by omega,.last (by omega) ?_ cut⟩
    have hi:=mono (show s+1≤s+j+1 by omega)
    linarith only [one,hi]
  | succ r ih =>
    let w:=width K r
    have wp : 0<w:=rad _
    have wide : width K (r+1)=(K+1)*w := by dsimp only [w,width];rw [pow_succ];ring
    let z:=fun j:ℕ=>s+(j+1)*w
    have top : z K=s+width K (r+1) := by rw [wide]
    have z0 : s+1≤z 0 := by simp only [z,Nat.zero_add,one_mul];omega
    have base:=floor s le_rfl (by have h:=rad (r+1);omega)
    have start : m≤A (z 0)-A s := by linarith only [step s,base,mono z0]
    have cut : ∃ j<K,2*(A (z (j+1))-A (z j))≤A (z j)-A s := by
      by_contra! no
      have grow (j : ℕ) (hj : j≤K) : (3/2:ℝ)^j*m≤A (z j)-A s := by
        induction j with
        | zero => simpa using start
        | succ j ih =>
          have bill:=no j (by omega)
          have old:=ih (by omega)
          rw [pow_succ];nlinarith only [bill,old]
      have final:=grow K le_rfl
      rw [top] at final;linarith only [cap,final]
    obtain ⟨j,jK,cut⟩:=cut
    have ord : Monotone z := fun i j h=>Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)) _
    have left:=z0.trans (ord (Nat.zero_le j))
    have right : z (j+1)≤s+width K (r+1) := (ord jK).trans_eq top
    have adj : z j+width K r=z (j+1) := by dsimp only [z];change s+(j+1)*w+w=s+(j+1+1)*w;ring
    obtain ⟨t,ht,path⟩:=ih (z j) (fun i lo hi=>floor i (by omega) (by omega)) (by
      rw [adj]
      have hi:=mono right
      have lo:=mono (show s≤z j by omega)
      linarith only [cap,hi,lo])
    refine ⟨t,by omega,.next (by omega) ?_ ?_ path⟩
    · linarith only [start,mono (ord (Nat.zero_le j))]
    · rw [adj] at ht
      linarith only [cut,mono ht.le]

end LongTails.Proofs.SeparableLogisticNestedSelection

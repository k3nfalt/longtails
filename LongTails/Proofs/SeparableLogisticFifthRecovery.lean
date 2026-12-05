import LongTails.Proofs.SeparableLogisticFifthCharges

namespace LongTails.Proofs.SeparableLogisticFifthRecovery

open SeparableLogisticFifthGeometry
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
lemma quartet_sum {n : ℕ} (x : Fin n → E) (i j k l : Fin n) :
    let G:Finset (Fin n):={i,j,k,l}
    G.card=4 → (∑ a∈G,x a)=x k+x l+(x i+x j) := by
  intro G card
  have first : i∉({j,k,l}:Finset (Fin n)) := by
    intro mem
    change (insert i {j,k,l}:Finset (Fin n)).card=4 at card
    rw [Finset.card_insert_of_mem mem] at card
    have sz:( {j,k,l}:Finset (Fin n)).card≤3:=Finset.card_le_three
    omega
  have three : ({j,k,l}:Finset (Fin n)).card=3 := by
    change (insert i {j,k,l}:Finset (Fin n)).card=4 at card
    rw [Finset.card_insert_of_notMem first] at card;omega
  have second : j∉({k,l}:Finset (Fin n)) := by
    intro mem
    rw [Finset.card_insert_of_mem mem] at three
    have sz:({k,l}:Finset (Fin n)).card≤2:=Finset.card_le_two
    omega
  have third : k∉({l}:Finset (Fin n)) := by
    intro mem
    rw [Finset.card_insert_of_notMem second,Finset.card_insert_of_mem mem,Finset.card_singleton] at three
    omega
  change (∑ a∈insert i {j,k,l},x a)=_
  rw [Finset.sum_insert first,Finset.sum_insert second,Finset.sum_insert third,Finset.sum_singleton]
  abel

lemma score {n : ℕ} (x : Fin n → E) {e κ S A P τ : ℝ} (F : Frame x e κ) (k l : Fin n)
    (ap : 0<A) (au : A≤6) (sp : 0≤S) (scale : F.h=S/A) (w : E) (vec : S • F.W=w)
    (ak : 1/2≤F.a k) (bl : 1/2≤F.b l) (pn : 0≤P) (et : e≤τ) (tn : 0≤τ)
    (raw : 2*⟪w,F.V⟫≤A*(1-‖F.V‖^2+e)) (dv : 1-‖F.V‖^2≤3*P)
    (cost : F.h*(⟪F.W,F.Z⟫+⟪F.W,x F.i+x F.j⟫)≤3*P) :
    ⟪w,x k+x l+(x F.i+x F.j)⟫≤2000*P+2000*τ := by
  have feas i : 0≤⟪w,x i⟫ := by rw [←vec,real_inner_smul_left];exact mul_nonneg sp (F.wn _)
  have atom (q : Fin n → ℝ) (qn : ∀ i,0≤q i) (v : E) (eq : v=∑ i,q i • x i) (i : Fin n) (hi : 1/2≤q i) :
      ⟪w,x i⟫≤2*⟪w,v⟫ := by
    rw [eq,inner_sum];simp only [real_inner_smul_right]
    have bound:=Finset.single_le_sum (s:=Finset.univ) (f:=fun a=>q a*⟪w,x a⟫)
      (fun a _=>mul_nonneg (qn a) (feas a)) (Finset.mem_univ i)
    nlinarith only [bound,mul_le_mul_of_nonneg_right hi (feas i)]
  have a:=atom F.a F.an F.V F.av k ak
  have b:=atom F.b F.bn F.Z F.bv l bl
  have price : ⟪w,F.Z⟫+⟪w,x F.i+x F.j⟫≤3*A*P := by
    rw [←vec,real_inner_smul_left,real_inner_smul_left]
    have eq : A*F.h=S := by rw [scale];field_simp
    have h:=mul_le_mul_of_nonneg_left cost ap.le
    rw [←mul_assoc,eq] at h;linarith only [h]
  have non : 0≤⟪w,x F.i+x F.j⟫ := by rw [inner_add_right];exact add_nonneg (feas _) (feas _)
  simp only [inner_add_right] at non price ⊢
  nlinarith only [raw,a,b,price,non,mul_le_mul_of_nonneg_left dv ap.le,mul_le_mul_of_nonneg_left et ap.le,
    mul_le_mul_of_nonneg_right au pn,mul_le_mul_of_nonneg_right au tn,pn,tn]

lemma recover {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {e κ τ S A : ℝ}
    (F : Frame x e κ) (k l : Fin n) (en : 0≤e) (kn : 0≤κ) (et : e≤τ) (kt : κ≤τ)
    (tu : τ≤1/100) (vu : ‖F.V‖≤1) (zu : ‖F.Z‖≤1)
    (ap : 0<A) (au : A≤6) (sp : 0≤S) (scale : F.h=S/A) (w : E) (vec : S • F.W=w)
    (raw : 2*⟪w,F.V⟫≤A*(1-‖F.V‖^2+e)) :
    let G:Finset (Fin n):={F.i,F.j,k,l}
    let U:=∑ i∈G,x i
    let P:=4-‖U‖^2+32*τ
    G.card=4 → ‖F.V-x k‖≤1/125 → ‖F.Z-x l‖≤1/125 →
    (∀ i∈G,999/1000≤‖x i‖^2) → (∀ i∈G,∀ j∈G,i≠j → |⟪x i,x j⟫|≤1/60) →
    (∑ i∈Gᶜ,F.a i)≤τ → (∑ i∈Gᶜ,F.b i)≤τ →
    0≤P ∧ ⟪w,U⟫≤2000*P+2000*τ ∧ (∀ i∈G,∀ j∈G,i≠j → |⟪x i,x j⟫|≤30*P+6*τ) := by
  intro G U P card vk zl norm cross ac bc
  have kg : k∈G := by simp [G]
  have lg : l∈G := by simp [G]
  obtain ⟨ak,ad,ach⟩:=SeparableLogisticFifthCharges.amount x hx G card norm cross F.a F.an F.asum F.V vu F.av k kg vk tu ac
  obtain ⟨bl,bd,bch⟩:=SeparableLogisticFifthCharges.amount x hx G card norm cross F.b F.bn F.bsum F.Z zu F.bv l lg zl tu bc
  have sum : U=x k+x l+(x F.i+x F.j):=quartet_sum x F.i F.j k l card
  change ⟪U,x k⟫-⟪U,F.V⟫≤_ at ach
  change ⟪U,x l⟫-⟪U,F.Z⟫≤_ at bch
  rw [sum] at ach bch
  obtain ⟨pn,dv,dz,wprice,vz,vi,vj,zi,zj,ij⟩:=SeparableLogisticFifthCharges.coarse x F en kn et kt vu zu hx k l ach bch
  rw [←sum] at pn dv dz wprice vz vi vj zi zj ij
  change 0≤P at pn
  change 1-‖F.V‖^2≤3*P at dv
  change 1-‖F.Z‖^2≤6*P at dz
  have tn:=en.trans et
  refine ⟨pn,?_,?_⟩
  · rw [sum]
    exact score x F k l ap au sp scale w vec ak bl pn et tn raw dv wprice
  let d:=3*P+e+κ
  have dcap : d≤3*P+2*τ := by dsimp only [d];linarith only [et,kt]
  have transfer (v : E) (i j : Fin n) (close : ‖v-x i‖≤18*P+2*τ) (hi : |⟪v,x j⟫|≤d) :
      |⟪x i,x j⟫|≤30*P+6*τ := by
    have paid:=SeparableLogisticFifthRepresentatives.disturb (x i) (x j) v (x j) (hx i) (hx j) close (by simp : ‖x j-x j‖≤0) hi
    linarith only [paid,dcap,pn,tn]
  have vk' : ‖F.V-x k‖≤9*P+2*τ := by linarith only [ad,dv]
  have zl' : ‖F.Z-x l‖≤18*P+2*τ := by linarith only [bd,dz]
  have near : ‖F.V-x k‖≤18*P+2*τ := by linarith only [vk',pn]
  change |⟪F.V,F.Z⟫|≤d at vz
  have paid:=SeparableLogisticFifthRepresentatives.disturb (x k) (x l) F.V F.Z (hx k) zu vk' zl' vz
  have kl : |⟪x k,x l⟫|≤30*P+6*τ := by linarith only [paid,dcap]
  have ki:=transfer F.V k F.i near vi
  have kj:=transfer F.V k F.j near vj
  have li:=transfer F.Z l F.i zl' zi
  have lj:=transfer F.Z l F.j zl' zj
  have ij' : |⟪x F.i,x F.j⟫|≤30*P+6*τ := (show |⟪x F.i,x F.j⟫|≤d from ij).trans (by linarith only [dcap,pn,tn])
  intro a ha b hb ne
  simp only [G,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | assumption | rw [real_inner_comm];assumption

end LongTails.Proofs.SeparableLogisticFifthRecovery

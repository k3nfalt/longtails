import LongTails.Proofs.SeparableLogisticGramInverse
import Mathlib.Analysis.InnerProductSpace.Basic
import LongTails.Proofs.SeparableLogisticControlledSchedule
import LongTails.Proofs.SeparableLogisticFiring
import LongTails.Proofs.SeparableLogisticLiftedInverse

namespace LongTails.Proofs.SeparableLogisticInverseEnergy

open scoped RealInnerProductSpace

lemma path_energy (v : ℕ → ℝ) (t : ℕ) :
    (v t)^2 ≤ ((t : ℝ)+1)*((v 0)^2+∑ j ∈ Finset.range t,(v (j+1)-v j)^2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let S := (v 0)^2+∑ j ∈ Finset.range t,(v (j+1)-v j)^2
    let d := v (t+1)-v t
    have hp : 0 < (t : ℝ)+1 := by positivity
    change (v t)^2 ≤ ((t : ℝ)+1)*S at ih
    have hs := sq_nonneg (v t-((t : ℝ)+1)*d)
    have h := add_nonneg (sub_nonneg.mpr ih) hs
    have hq : ((t : ℝ)+1)*(2*v t*d) ≤ ((t : ℝ)+1)*(S+((t : ℝ)+1)*d^2) := by nlinarith only [h]
    have hd : v (t+1)=v t+d := by dsimp only [d]; ring
    rw [Finset.sum_range_succ,Nat.cast_succ,← add_assoc,show (v (t+1)-v t)^2=d^2 from rfl,hd]
    change (v t+d)^2 ≤ ((t : ℝ)+1+1)*(S+d^2)
    nlinarith only [ih,(le_of_mul_le_mul_left hq hp)]

lemma dormant (v weights : ℕ → ℝ) (T : ℕ) {δ : ℝ} (hw : ∀ j,0 ≤ weights j)
    (hδ : ∑ j ∈ Finset.range T,((j : ℝ)+1)*weights j ≤ δ) :
    (∑ j ∈ Finset.range T,weights j*(v j)^2) ≤ δ*((v 0)^2+∑ j ∈ Finset.range T,(v (j+1)-v j)^2) := by
  let S := (v 0)^2+∑ j ∈ Finset.range T,(v (j+1)-v j)^2
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hh (j : ℕ) (hj : j ∈ Finset.range T) : weights j*(v j)^2 ≤ (((j : ℝ)+1)*weights j)*S := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (v (j+1)-v j)^2)
      (Finset.range_mono (Finset.mem_range.mp hj).le) (fun _ _ _ => sq_nonneg _)
    have hp := (path_energy v j).trans (mul_le_mul_of_nonneg_left (add_le_add_right hle ((v 0)^2)) (by positivity))
    calc
      _ ≤ weights j*(((j : ℝ)+1)*S) := mul_le_mul_of_nonneg_left hp (hw _)
      _ = _ := by ring
  calc
    _ ≤ _ := Finset.sum_le_sum hh
    _ = (∑ j ∈ Finset.range T,((j : ℝ)+1)*weights j)*S := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ hS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma step (u x z : E) {a L q : ℝ} (hx : ‖x‖=1) (ha : 8 ≤ a)
    (hsmall : ‖z‖^2 ≤ L) (hz : ⟪u,z⟫ ≤ L) (hq : q=a*⟪u,x⟫) :
    q^2/4 ≤ (‖u-(q • x+z)‖^2-‖u‖^2)+3*L ∧ ‖q • x+z‖^2 ≤ 2*q^2+2*L := by
  have hx' : ‖q • x‖^2=q^2 := by rw [norm_smul,hx,mul_one,Real.norm_eq_abs,sq_abs]
  have h₁ := sq_nonneg (‖q • x‖-‖z‖)
  have h₂ := (abs_le.mp (abs_real_inner_le_norm (q • x) z))
  have h₃ := (mul_le_mul_of_nonneg_right ha (sq_nonneg ⟪u,x⟫))
  have h₄ : 8*q*⟪u,x⟫ ≤ q^2 := by
    rw [hq]
    nlinarith only [mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ a)]
  have h₅ : q^2/2-‖z‖^2 ≤ ‖q • x+z‖^2 := by
    rw [norm_add_sq_real]
    nlinarith only [sq_nonneg (‖q • x‖-2*‖z‖),h₂.1,hx']
  constructor
  · rw [norm_sub_sq_real,inner_add_right,real_inner_smul_right]
    nlinarith only [h₄,h₅,hsmall,hz]
  · rw [norm_add_sq_real]
    nlinarith only [h₁,h₂.2,hx',hsmall]

end LongTails.Proofs.SeparableLogisticInverseEnergy

namespace LongTails.Proofs.SeparableLogisticDormantBlocks

open LongTails.Proofs.SeparableLogisticInverseEnergy

def startCost (v : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _,[] => 0
  | t,l::rest => (v t)^2+startCost v (t+l) rest

def bounded (w : ℕ → ℝ) (δ : ℝ) : ℕ → List ℕ → Prop
  | _,[] => True
  | t,l::rest => (∑ j ∈ Finset.range l,((j : ℝ)+1)*w (t+j)) ≤ δ ∧ bounded w δ (t+l) rest

lemma charge (v w : ℕ → ℝ) {δ : ℝ} (hw : ∀ j,0 ≤ w j) (ls : List ℕ) (t : ℕ)
    (hb : bounded w δ t ls) :
    (∑ j ∈ Finset.range ls.sum,w (t+j)*(v (t+j))^2) ≤
      δ*(startCost v t ls+∑ j ∈ Finset.range ls.sum,(v (t+j+1)-v (t+j))^2) := by
  induction ls generalizing t with
  | nil => simp [startCost]
  | cons l ls ih =>
    obtain ⟨hl,hr⟩ := hb
    have h := dormant (fun j => v (t+j)) (fun j => w (t+j)) l (fun j => hw _) hl
    specialize ih (t+l) hr
    simp only [Nat.add_zero,← Nat.add_assoc] at h ih
    rw [List.sum_cons,Finset.sum_range_add,Finset.sum_range_add]
    simp only [startCost,← Nat.add_assoc]
    linarith only [h,ih]

lemma total {ι : Type*} [Fintype ι] (p v a : ℕ → ℝ) (w : ι → ℕ → ℝ) (δ : ι → ℝ)
    (T : ℕ) (L : ι → List ℕ) (d : ι → ℕ → ℝ)
    (hw : ∀ i t,0 ≤ w i t) (hδ : ∀ i,0 ≤ δ i) (hs : (∑ i,δ i) ≤ 1/100)
    (hl : ∀ i,(L i).sum=T) (hb : ∀ i,bounded (w i) (δ i) 0 (L i))
    (hv : ∀ i j, (d i (j+1)-d i j)^2 ≤ v j)
    (hstart : ∀ i, startCost (d i) 0 (L i) ≤ p 0+∑ j ∈ Finset.range T,a j)
    (ht : 0 ≤ p 0+∑ j ∈ Finset.range T,a j) (hvv : ∀ j,0 ≤ v j) :
    (∑ j ∈ Finset.range T,∑ i,w i j*(d i j)^2) ≤
      (p 0+(∑ j ∈ Finset.range T,a j)+∑ j ∈ Finset.range T,v j)/100 := by
  let D := p 0+(∑ j ∈ Finset.range T,a j)+∑ j ∈ Finset.range T,v j
  have hD : 0 ≤ D := add_nonneg ht (Finset.sum_nonneg (fun j _ => hvv j))
  rw [Finset.sum_comm]
  have hbound (i : ι) : (∑ j ∈ Finset.range T,w i j*(d i j)^2) ≤ δ i*D := by
    have h := charge (d i) (w i) (hw i) (L i) 0 (hb i)
    simp only [hl,Nat.zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (hstart i) (Finset.sum_le_sum (fun j _ => hv i j))) (hδ i))
  calc
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hbound i)
    _ = (∑ i,δ i)*D := by rw [Finset.sum_mul]
    _ ≤ 1/100*D := mul_le_mul_of_nonneg_right hs hD
    _ = _ := by dsimp only [D]; ring

lemma stable (energy active cold movement : ℕ → ℝ) (T : ℕ)
    (e : ℝ) (he : 0 ≤ e) (heng : energy 0=e) (hend : 0 ≤ energy T)
    (hstep : ∀ t < T,active t/4 ≤ energy t-energy (t+1)+3*cold t)
    (hmove : ∀ t < T,movement t ≤ 2*active t+2*cold t)
    (hcharge : (∑ j ∈ Finset.range T,cold j) ≤
      (e+(∑ j ∈ Finset.range T,active j)+∑ j ∈ Finset.range T,movement j)/100)
    (ha : 0 ≤ ∑ j ∈ Finset.range T,active j) :
    energy T ≤ 2*e ∧ (∑ j ∈ Finset.range T,active j) ≤ 8*e := by
  have hs := Finset.sum_le_sum (s := Finset.range T) (fun j hj => hstep j (Finset.mem_range.mp hj))
  have hm := Finset.sum_le_sum (s := Finset.range T) (fun j hj => hmove j (Finset.mem_range.mp hj))
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_range_sub',← Finset.mul_sum,heng] at hs
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hm
  constructor <;> linarith

end LongTails.Proofs.SeparableLogisticDormantBlocks

namespace LongTails.Proofs.SeparableLogisticAgeCharge

open LongTails.Proofs.SeparableLogisticInverseEnergy

lemma partition (v w : ℕ → ℝ) (active : ℕ → Prop) [DecidablePred active] (N : ℕ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hw : ∀ t,0 ≤ w t)
    (hblock : ∀ s n,s < n → n ≤ N → (s=0 ∨ active s) → (∀ t,s < t → t < n → ¬active t) →
      (∑ j ∈ Finset.range (n-s),((j:ℝ)+1)*w (s+j)) ≤ δ) :
    (∑ t ∈ Finset.range N,w t*(v t)^2) ≤
      δ*((v 0)^2+(∑ t ∈ Finset.range N,if active t then (v t)^2 else 0)+
        ∑ t ∈ Finset.range N,(v (t+1)-v t)^2) := by
  let a := fun t => if active t then (v t)^2 else 0
  let d := fun t => (v (t+1)-v t)^2
  let q := fun t => w t*(v t)^2
  have ha (t : ℕ) : 0 ≤ a t := by dsimp only [a]; split <;> positivity
  have claim (n : ℕ) (hn : n ≤ N) : (∑ t ∈ Finset.range n,q t) ≤ δ*((v 0)^2+
      (∑ t ∈ Finset.range n,a t)+∑ t ∈ Finset.range n,d t) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hzero : n=0
      · subst n; simp [mul_nonneg hδ (sq_nonneg (v 0))]
      let S := (Finset.range n).filter (fun t => t=0 ∨ active t)
      have hS : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inl rfl⟩⟩
      let s := S.max' hS
      have hm := Finset.mem_filter.mp (Finset.max'_mem S hS)
      have hsn : s < n := Finset.mem_range.mp hm.1
      have hs : s=0 ∨ active s := hm.2
      have no (t : ℕ) (ht : s < t) (htn : t < n) : ¬active t := by
        intro h
        exact (not_le_of_gt ht) (Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htn,Or.inr h⟩))
      let m := n-s
      have hsm : s+m=n := by dsimp only [m]; omega
      have hh := dormant (fun j => v (s+j)) (fun j => w (s+j)) m (fun j => hw _) (hblock s n hsn hn hs no)
      simp only [Nat.add_zero,← Nat.add_assoc] at hh
      change (∑ j ∈ Finset.range m,q (s+j)) ≤ δ*((v s)^2+∑ j ∈ Finset.range m,d (s+j)) at hh
      rcases hs with hz|hs
      · have he : m=n := by omega
        rw [hz,he] at hh; simp only [Nat.zero_add] at hh
        apply hh.trans; apply mul_le_mul_of_nonneg_left _ hδ
        linarith only [Finset.sum_nonneg (s := Finset.range n) (fun t _ => ha t)]
      · have hstart : (v s)^2 ≤ ∑ j ∈ Finset.range m,a (s+j) := by
          have hx := Finset.single_le_sum (f := fun j => a (s+j)) (fun j _ => ha _) (Finset.mem_range.mpr (show 0 < m by omega))
          simpa only [Nat.add_zero,a,ite_eq_left hs] using hx
        have hpre := ih s hsn (by omega)
        rw [← hsm,Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
        linarith only [hpre,hh,mul_le_mul_of_nonneg_left hstart hδ]
  exact claim N le_rfl

lemma geometric (u : ℝ) (N : ℕ) (hu : 0 ≤ u) (hu' : u < 1) :
    (∑ j ∈ Finset.range N,((j:ℝ)+2)*u^j) ≤ 2/(1-u)^2 := by
  let f := fun j : ℕ => (((j:ℝ)+2)/(1-u)+u/(1-u)^2)*u^j
  have h (j : ℕ) : ((j:ℝ)+2)*u^j=f j-f (j+1) := by
    dsimp only [f]; rw [Nat.cast_succ,pow_succ]; field_simp [(by linarith : 1-u ≠ 0)]; ring
  simp_rw [h]; rw [Finset.sum_range_sub']
  have hpos : 0 ≤ f N := by dsimp only [f]; positivity [sub_pos.mpr hu']
  have hf : f 0 ≤ 2/(1-u)^2 := by
    dsimp only [f]; norm_num
    field_simp [(sub_pos.mpr hu'),(sub_pos.mpr hu').ne']; nlinarith only [hu,hu']
  linarith only [hf,hpos]

lemma geometric_block (w : ℕ → ℝ) (N s : ℕ) {A d : ℝ} (hA : 0 ≤ A) (hd : 0 < d)
    (hzero : w s=0) (hdec : ∀ j,j+1 < N → w (s+(j+1)) ≤ A*Real.exp (-d*j)) :
    (∑ j ∈ Finset.range N,((j:ℝ)+1)*w (s+j)) ≤ 2*A*(1+1/d)^2 := by
  cases N with
  | zero => simp; positivity
  | succ n =>
    rw [Finset.sum_range_succ',Nat.add_zero,hzero,mul_zero,add_zero]
    let u := Real.exp (-d)
    have hu : 0 < u := Real.exp_pos _
    have hu' : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hh (j : ℕ) (hj : j ∈ Finset.range n) : (((j+1:ℕ):ℝ)+1)*w (s+(j+1)) ≤ A*(((j:ℝ)+2)*u^j) := by
      have h := hdec j (by have := Finset.mem_range.mp hj; omega)
      change _ ≤ A*(((j:ℝ)+2)*(Real.exp (-d))^j)
      rw [← Real.exp_nat_mul]
      push_cast
      have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((j:ℝ)+1)+1)
      rw [show (j:ℝ)*(-d)= -d*j by ring]; linarith only [hh]
    apply (Finset.sum_le_sum hh).trans
    rw [← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left (geometric u n hu.le hu') hA
    have hratio : 1/(1-u) ≤ 1+1/d := by
      have he := Real.add_one_le_exp d
      have hx : u*(1+d) ≤ 1 := by
        dsimp only [u]; rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos d)]; linarith
      rw [div_le_iff₀ (by linarith : 0 < 1-u)]
      field_simp [hd,hd.ne']; nlinarith only [hx]
    have hsq := pow_le_pow_left₀ (by positivity [sub_pos.mpr hu'] : 0 ≤ 1/(1-u)) hratio 2
    have heq : 2/(1-u)^2=2*(1/(1-u))^2 := by field_simp [(sub_pos.mpr hu').ne']
    rw [heq] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left hsq hA]

end LongTails.Proofs.SeparableLogisticAgeCharge

namespace LongTails.Proofs.SeparableLogisticColdSchedule

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticWarmKick
open LongTails.Proofs.SeparableLogisticWarmTransition
open LongTails.Proofs.SeparableLogisticCenteredStep
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutInflux
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticAgeCharge

variable {k : ℕ}

def fired {F : Model k} (x : ℕ → Node F) (i : Site k) (t : ℕ) := 0 < t ∧ i=(x t).p

noncomputable def envelope (F : Model k) (x : ℕ → Node F) (i : Site k) (t : ℕ) :=
  if t=0 ∨ i=(x t).p then 0 else (8/7)*mass F (x t) i

noncomputable def delta (F : Model k) (i : Site k) := 16/(F.w i.1)^2

lemma envelope_pos (F : Model k) (x : ℕ → Node F) (i : Site k) (t : ℕ) : 0 ≤ envelope F x i t := by
  unfold envelope; split <;> first | exact le_rfl | exact mul_nonneg (by norm_num) (mul_nonneg (F.positive _).le (Real.sigmoid_nonneg _))

lemma total (F : Model k) : (∑ i,delta F i) ≤ 1/100 := by
  let l := Fin.last k
  have h := inv_sum l Finset.univ (fun j _ => Fin.le_last _) (by linarith [F.hM] : 0 < F.M)
  have hs : size F.M l=F.M := by simp [l,size]
  rw [hs] at h
  have hM : 512 ≤ F.M := by
    have hh' := mul_le_mul (show F.b ≤ 1 by linarith [F.small]) (show F.b ≤ 1 by linarith [F.small]) F.hb.le zero_le_one
    nlinarith only [F.floor,mul_le_mul_of_nonneg_right hh' (by linarith [F.hM] : 0 ≤ F.M)]
  have hδ : (∑ i,delta F i)=16*(∑ i : Site k,1/(F.w i.1)^2) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp only [delta]; ring
  rw [hδ]
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤16)
  apply hh.trans
  rw [mul_div_assoc',div_le_iff₀ (pow_pos (by linarith [F.hM]) 2)]
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤512) hM 2]

lemma age (F : Model k) (x : ℕ → Node F) (hm : ∀ t < T,Move F (x t) (x (t+1)))
    (i : Site k) (s n : ℕ) (hn : n ≤ T+1) (hno : ∀ u,s < u → u < n → ¬ fired x i u)
    (j : ℕ) (hj : s+(j+1) < n) :
    F.b^2/4096*F.w i.1+drift F.env i*j ≤ (x (s+(j+1))).Y i := by
  have ne (t : ℕ) (ht : s < t) (ht' : t < n) : i ≠ (x t).p := fun he => hno t ht ht' ⟨by omega,he⟩
  induction j with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact (x _).state.warm i (ne _ (by omega) hj)
  | succ j ih =>
    let t := s+(j+1)
    have ht : t < T := by dsimp only [t]; omega
    have h := (hm t ht).drift i (ne (t+1) (by omega) (by dsimp only [t]; omega)) (ne t (by dsimp only [t]; omega) (by dsimp only [t]; omega))
    have hh := ih (by omega)
    rw [Nat.cast_succ,← Nat.add_assoc]
    change _ ≤ (x (t+1)).Y i
    change _ ≤ (x t).Y i at hh
    linarith only [hh,h]

lemma block (F : Model k) (x : ℕ → Node F) (hmove : ∀ t < T,Move F (x t) (x (t+1)))
    (i : Site k) (s n : ℕ) (hs : s < n) (hn : n ≤ T+1) (hstart : s=0 ∨ fired x i s)
    (hno : ∀ u,s < u → u < n → ¬fired x i u) :
    (∑ j ∈ Finset.range (n-s),((j:ℝ)+1)*envelope F x i (s+j)) ≤ delta F i := by
  let w := F.w i.1
  let d := drift F.env i
  let α := F.b^2/4096
  have hw : 8 ≤ w := weight F.env _
  have hwp : 0 < w := F.wp _
  have hMp : 0 < F.M := by linarith [F.hM]
  have hd : 0 < d := by change 0 < F.b^2*F.M^2/(16*w); positivity [F.hb]
  have hzero : envelope F x i s=0 := by
    apply ite_eq_left; rcases hstart with h|h; exact Or.inl h; exact Or.inr h.2
  let A := (8/7)/w^8
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have h := geometric_block (envelope F x i) (n-s) s hA hd hzero (by
    intro j hj
    let t := s+(j+1)
    have htn : t < n := by dsimp only [t]; omega
    have ht : s < t := by dsimp only [t]; omega
    have hne : i ≠ (x t).p := fun he => hno t ht htn ⟨by omega,he⟩
    have hh := age F x hmove i s n hn hno j htn
    change α*w+d*j ≤ (x t).Y i at hh
    have he := SeparableLogisticFiring.sigmoid_neg_le_exp (offset (F.m i) w+(x t).Y i)
    have hh' := mul_le_mul_of_nonneg_left he (F.positive i).le
    rw [cold_exp (F.positive i) hwp] at hh'
    have ht' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hh)) (show 0 ≤ 8*w by positivity)
    rw [neg_add,Real.exp_add,← mul_assoc] at ht'
    have htail := cold_tail (a := α) (by dsimp only [α]; positivity [F.hb]) hw (F.env.scale i.1)
    change envelope F x i t ≤ _
    rw [envelope,ite_eq_right (not_or.mpr ⟨by omega,hne⟩)]
    change mass F (x t) i ≤ 8*w*Real.exp (-(x t).Y i) at hh'
    have hξ := (hh'.trans ht').trans (mul_le_mul_of_nonneg_right htail (Real.exp_pos _).le)
    dsimp only [A]; rw [show -d*j= -(d*j) by ring]
    convert mul_le_mul_of_nonneg_left hξ (by norm_num : (0:ℝ) ≤ 8/7) using 1; ring)
  apply h.trans
  have hbase : 16 ≤ F.b^2*F.M^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right F.floor hMp.le,F.hM]
  have hdw : 1/d ≤ w := by
    rw [div_le_iff₀ hd]
    change 1 ≤ w*(F.b^2*F.M^2/(16*w))
    rw [show w*(F.b^2*F.M^2/(16*w))=F.b^2*F.M^2/16 by field_simp]; linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1+1/d by positivity) (show 1+1/d ≤ 2*w by linarith) 2
  dsimp only [A,delta]; change 2*((8/7)/w^8)*(1+1/d)^2 ≤ 16/w^2
  rw [show 2*((8/7)/w^8)*(1+1/d)^2=((16/7)*(1+1/d)^2)/w^8 by ring,div_le_div_iff₀ (pow_pos hwp 8) (pow_pos hwp 2)]
  have hp : w^4 ≤ w^8 := pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg w),hp,pow_nonneg hwp.le 8]

end LongTails.Proofs.SeparableLogisticColdSchedule

namespace LongTails.Proofs.SeparableLogisticPhysicalCurvature

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticSecants
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticColdSchedule
open scoped RealInnerProductSpace

variable {k : ℕ}

lemma guards (F : Model k) (x : ℕ → Node F) (t : ℕ) (hm : Move F (x t) (x (t+1)))
    (y : Space (Site k)) (hy : ∀ i,⟪y,rowVec F i⟫=score F (x (t+1)) i) :
    let a := (x (t+1)).p
    let d := curvature (rowVec F) F.m y
    16 ≤ d a ∧ (∀ i ≠ a,(8/7)*d i ≤ envelope F x i (t+1)) ∧
      (∑ i,envelope F x i (t+1)) ≤ 1/100 ∧ (∑ i ∈ Finset.univ.erase a,d i) ≤ 1/64 := by
  let v := x (t+1)
  let a := v.p
  let d := curvature (rowVec F) F.m y
  have he (i : Site k) : d i=mass F v i*(1-mass F v i/F.m i) := by
    dsimp only [d,curvature,SeparableLogisticSecants.slope]; rw [hy i]
    have hh : mass F v i/F.m i=Real.sigmoid (-(score F v i)) := by dsimp only [mass,score]; field_simp [(F.positive i).ne']
    rw [hh]; dsimp only [mass,score,v]; ring
  have hmpos (i : Site k) : 0 < mass F v i := mul_pos (F.positive i) (Real.sigmoid_pos _)
  have hdpos (i : Site k) : 0 ≤ d i := mul_nonneg (F.positive _).le (positive _).le
  have hub := hm.upper.trans (amplitude_cap F (x t) a)
  have hroom := F.env.room a.1
  change 2^20 ≤ F.b^2*F.w a.1 at hroom
  have hB := mul_le_mul_of_nonneg_right (show F.b ≤ 1 by linarith [F.small]) (mul_nonneg F.hb.le (F.wp a.1).le)
  have ha : F.b*F.w a.1/4 ≤ (x t).Y a := SeparableLogisticWarmState.amplitude F.env (x t).state hm.chosen
  have hmin : 32 ≤ mass F v a := by nlinarith only [hB,hroom,ha,hm.lower]
  have hlow : 16 ≤ d a := by
    have hh : 1/2 ≤ 1-mass F v a/F.m a := by
      have h := (div_le_iff₀ (F.positive a)).mpr (show mass F v a ≤ 1/2*F.m a by linarith only [hub])
      linarith only [h]
    rw [he]; nlinarith only [hmin,mul_le_mul_of_nonneg_left hh (hmpos a).le]
  have hr (i : Site k) (hi : i ≠ a) : (8/7)*d i ≤ envelope F x i (t+1) := by
    rw [envelope,ite_eq_right (not_or.mpr ⟨by omega,hi⟩),he]
    have hq := div_nonneg (hmpos i).le (F.positive i).le
    nlinarith only [mul_nonneg (hmpos i).le hq]
  have hw (i : Site k) : 8 ≤ F.w i.1 := SeparableLogisticWarmState.weight F.env _
  have hδ (i : Site k) : envelope F x i (t+1) ≤ delta F i := by
    unfold envelope; split
    · exact div_nonneg (by norm_num) (sq_nonneg _)
    next hi =>
      have hq := hm.cold i (not_or.mp hi).2
      have hh := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 8/7)
      apply hh.trans
      dsimp only [delta]
      rw [mul_one_div,div_le_div_iff₀ (pow_pos (F.wp _) 8) (pow_pos (F.wp _) 2)]
      have h := pow_le_pow_right₀ (show 1 ≤ F.w i.1 by linarith [hw i]) (show 2 ≤ 8 by decide)
      nlinarith only [h,pow_nonneg (F.wp i.1).le 2]
  have hsum := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hδ i)).trans (SeparableLogisticColdSchedule.total F)
  refine ⟨hlow,hr,hsum,?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ.erase a) fun i hi =>
    (show d i ≤ envelope F x i (t+1) by linarith only [hr i (Finset.mem_erase.mp hi).1,hdpos i])
  exact hh.trans (((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i _ _ =>
    envelope_pos F x i (t+1))).trans hsum).trans (by norm_num))

end LongTails.Proofs.SeparableLogisticPhysicalCurvature

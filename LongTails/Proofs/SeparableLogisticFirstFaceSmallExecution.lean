import LongTails.Algorithms.SeparableLogisticPrecisionRates
import LongTails.Proofs.SeparableLogisticFirstFaceSmallWindow
import LongTails.Proofs.SeparableLogisticFirstCollision
import LongTails.Proofs.SeparableLogisticFirstFaceSeparator
import LongTails.Proofs.SeparableLogisticCenteredFaceEnergy
import LongTails.Proofs.SeparableLogisticCenteredFacePrice

namespace LongTails.Proofs.SeparableLogisticFirstFaceSmallExecution

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution SeparableLogisticTrajectory SeparableLogisticNormalization
open scoped RealInnerProductSpace

export LongTails.Algorithms.SeparableLogisticPrecisionRates.Few (scale)

lemma success_extended {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (range : ((p.n:ℕ)≤13 ∧ (p.R/p.γ)^2≤16/5) ∨
      LongTails.Algorithms.SeparableLogisticPrecisionRates.centeredRange p)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let η := scale p*(p.n:ℝ)/p.R^2
    0<η ∧ ∀ (s : (gd p η).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p η) (fun _=>2^24*(p.n:ℕ)+4) s ξ) ≤ p.ε := by
  obtain ⟨hR,x,_,_,hx,_,hr⟩ := rows_scaled D hγ
  obtain ⟨u,hu,sep⟩ := SeparableLogisticFirstFaceSeparator.exact_margin D hγ
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let κ:ℝ:=1/65536
  let θ:=κ*m/(8*n)
  let T:=2^24*(p.n:ℕ)+4
  let B:=scale p
  have np : 0<n := by dsimp [n];exact_mod_cast p.n.pos
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have kp : 0<κ := by norm_num [κ]
  have tp : 0<θ := by dsimp only [θ];positivity
  have h1 : 2*10^6*n/m≤B := le_max_left _ _
  have h2 : 2^20/θ≤B := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 4/(θ*κ*m)≤B := (le_max_right _ _).trans (le_max_right _ _)
  have bp : 0<B := (div_pos (by positivity) mp).trans_le h1
  have budget : 1/(B*θ)≤1/2^20 := (div_le_iff₀ (mul_pos bp tp)).mpr (by
    linarith only [(div_le_iff₀ tp).mp h2])
  have cost : 1/(B*θ)≤κ*m/4 := (div_le_iff₀ (mul_pos bp tp)).mpr (by
    calc
      1≤B*(θ*κ*m)/4 := (le_div_iff₀ (by norm_num)).mpr (by simpa only [one_mul] using (div_le_iff₀ (mul_pos (mul_pos tp kp) mp)).mp h3)
      _=κ*m/4*(B*θ) := by ring)
  have sq : (p.R/p.γ)^2*(p.γ/p.R)^2=1 := by field_simp
  intro η
  refine ⟨by change 0<B*n/p.R^2;positivity,fun s ξ=>?_⟩
  rw [execute_stopped p D η O hO]
  suffices hit : ∃ j<T,loss D.val ((step D.val η)^[j] 0) ≤ p.ε by
    obtain ⟨j,hj,hs⟩ := hit
    exact stopped_reaches _ _ hj.le hs
  by_contra! miss
  have mass (t : ℕ) (ht : t<T) : m≤∑ i,weight x B t i := by
    have h := miss t ht
    rw [path_scaled D.val x hR.ne' hr B t] at h
    unfold loss at h
    simp_rw [score_scaled D.val x hR.ne' hr B] at h
    rw [lt_div_iff₀ np] at h
    simpa [m,n,Fintype.card_fin] using mass_of_failure x B p.ε t (by simpa [mul_comm] using h)
  have sep' (i) : p.γ/p.R≤⟪u,x i⟫ := by
    have h := sep i
    rw [hr i,real_inner_smul_right] at h
    exact (div_le_iff₀ hR).mpr (by linarith only [h])

  rcases range with ⟨few,bit⟩ | ⟨hn,nu,cases⟩
  · have gs : 5/16≤(p.γ/p.R)^2 := by nlinarith only [sq,mul_le_mul_of_nonneg_right bit (sq_nonneg (p.γ/p.R))]
    exact SeparableLogisticFirstFaceSmallWindow.stop x hx u hu (div_pos hγ hR) gs sep' p.n.pos few bp tp mp
      (κ:=κ) rfl ((div_le_iff₀ mp).mp h1) budget (by dsimp only [θ];field_simp;linarith)
      cost rfl mass
  rcases le_max_iff.mp cases with cu|collision
  · have n4 : (4:ℝ)≤n := by dsimp only [n];exact_mod_cast hn
    have n21 : n≤21 := by dsimp only [n];exact_mod_cast nu
    have top : (p.R/p.γ)^2≤5 := by
      have d : 8/(2*n-3)≤2 := (div_le_iff₀ (by linarith only [n4])).mpr (by linarith only [n4])
      change (p.R/p.γ)^2≤3+8/(2*n-3) at cu
      linarith only [d,cu]
    have gs : 1/5≤(p.γ/p.R)^2 := by nlinarith only [sq,mul_le_mul_of_nonneg_right top (sq_nonneg (p.γ/p.R))]
    apply SeparableLogisticFirstFaceSmallWindow.stop_of_contact x hx u hu (div_pos hγ hR) gs sep' p.n.pos bp tp mp
      (κ:=κ) rfl ((div_le_iff₀ mp).mp h1) budget (by dsimp only [θ];field_simp;linarith) cost rfl mass
    intro t i j ht endT ij su sw weak ci cj
    have energy:=SeparableLogisticCenteredFaceEnergy.bound x u ij (div_pos hγ hR).le gs hu hx sep' weak bp
      ((div_le_iff₀ mp).mp h1) ht (fun s _ st=>mass s (by omega))
    have sp:=Finset.sum_nonneg (s:=Finset.univ) (fun k _=>coeff_nonneg x B t k)
    exact SeparableLogisticCenteredFacePrice.exclude (x i) (x j) (point x B t) u n4 n21 sp su (div_pos hγ hR) sq cu
      hu (hx i) (hx j) (sep' i) (sep' j) sw weak (by rw [inner_add_right];linarith only [ci,cj]) energy

  · let c := (p.R/p.γ)^2
    let q := max 2 (3-4/c)+1/100
    have cp : 0<c := by dsimp only [c];positivity
    have inv : 4/c=4*(p.γ/p.R)^2 := (div_eq_iff cp.ne').mpr (by nlinarith only [sq])
    have q2 : 2≤q := by dsimp only [q];linarith only [le_max_left (2:ℝ) (3-4/c)]
    have q4 : q≤4 := by
      have cap : max 2 (3-4/c)≤3 := max_le (by norm_num) (by linarith only [div_nonneg (by norm_num : (0:ℝ)≤4) cp.le])
      dsimp only [q];linarith only [cap]
    have fee : 3-4*(p.γ/p.R)^2+1/100≤q := by
      rw [←inv];dsimp only [q];linarith only [le_max_right (2:ℝ) (3-4/c)]
    have qp : 0<q^2 := sq_pos_of_pos (by linarith only [q2])
    change c≤1+(99/25+2*n*q-(n-2)^2)/q^2 at collision
    have mul := (le_div_iff₀ qp).mp (show c-1≤(99/25+2*n*q-(n-2)^2)/q^2 by linarith only [collision])
    have reserve : (n-2)^2+(c-1)*q^2+1/25≤4+2*n*q := by linarith only [mul]
    have ceiling : (p.R/p.γ)^2≤5 := by
      change c≤5
      apply le_of_mul_le_mul_right (show c*q^2≤5*q^2 from ?_) qp
      nlinarith only [mul,sq_nonneg (n-2-q),mul_nonneg (show 0≤q-2 by linarith only [q2]) (show 0≤3*q+2 by linarith only [q2])]
    have saving : 1/100≤1+n*q/2-((n-2)/2)^2-(c-1)*q^2/4 := by linarith only [reserve]
    have gs:1/5≤(p.γ/p.R)^2:=by nlinarith only [sq,mul_le_mul_of_nonneg_right ceiling (sq_nonneg (p.γ/p.R))]
    apply SeparableLogisticFirstFaceSmallWindow.stop_of_contact x hx u hu (div_pos hγ hR) gs sep' p.n.pos bp tp mp
      (κ:=κ) rfl ((div_le_iff₀ mp).mp h1) budget (by dsimp only [θ];field_simp;linarith) cost rfl mass
    intro t i j ht endT ij _ _ _ ci cj
    have nθ:n*θ≤1/1000:=by
      have lim:m≤1/2:=min_le_left ..
      dsimp only [θ];field_simp;dsimp only [κ];nlinarith only [lim]
    have energy:=SeparableLogisticFirstCollision.history x hx u hu p.n.pos (div_pos hγ hR).le sq sep' q2 q4 fee saving bp
      ((div_le_iff₀ mp).mp h1) tp nθ (budget.trans (by norm_num)) ht
      (fun k hk=>mass k (by omega)) i j ij
    exact SeparableLogisticFirstCollision.excluded x hx u hu (div_pos hγ hR).le sq sep' q2 q4 saving t i j energy ci (cj.trans (by norm_num))

lemma success_of_range {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (range : ((p.n:ℕ)≤13 ∧ (p.R/p.γ)^2≤16/5) ∨
      (4≤(p.n:ℕ) ∧ (p.n:ℕ)≤21 ∧ (p.R/p.γ)^2≤3+8/(2*(p.n:ℝ)-3)))
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let η := scale p*(p.n:ℝ)/p.R^2
    0<η ∧ ∀ (s : (gd p η).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p η) (fun _=>2^24*(p.n:ℕ)+4) s ξ) ≤ p.ε := by
  rcases range with few | ⟨hn,nu,cap⟩
  · exact success_extended D hγ hε (Or.inl few) O hO
  · exact success_extended D hγ hε (Or.inr ⟨hn,nu,cap.trans (le_max_left ..)⟩) O hO

lemma success {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (few : (p.n:ℕ)≤13) (bit : (p.R/p.γ)^2≤16/5)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let η := scale p*(p.n:ℝ)/p.R^2
    0<η ∧ ∀ (s : (gd p η).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p η) (fun _=>2^24*(p.n:ℕ)+4) s ξ) ≤ p.ε := by
  exact success_of_range D hγ hε (Or.inl ⟨few,bit⟩) O hO

end LongTails.Proofs.SeparableLogisticFirstFaceSmallExecution

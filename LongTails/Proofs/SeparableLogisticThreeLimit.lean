import LongTails.Proofs.SeparableLogisticThreeWindow
import LongTails.Proofs.SeparableLogisticWindows
import LongTails.Algorithms.SeparableLogisticFixedSample

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThreeLimit

open SeparableLogisticTrajectory SeparableLogisticCoverage SeparableLogisticCounting
open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticPairLeak
open SeparableLogisticPairSteps SeparableLogisticRunSum SeparableLogisticLightWindow
open SeparableLogisticLightEpoch SeparableLogisticThreeWindow
open LongTails.Algorithms.SeparableLogisticFixedSample (three)

lemma count_from {ι : Type*} [DecidableEq ι] (touch : ℕ → Finset ι) (N H L b : ℕ) (hH : 0<H)
    (hL : 0<L) (hbase : ∀ (A : Finset ι) (s : ℕ),A.card=b+1 → s+L≤N → ¬confined touch A s L)
    (hmiss : ∀ (A : Finset ι) (s l : ℕ),0<l → s+H*l≤N → confined touch A s (H*l) → 2≤A.card →
      ∃ k<H,∃ i∈A,∀ j<l,i∉touch (s+k*l+j))
    (r : ℕ) (A : Finset ι) (s : ℕ) (hA : A.card=b+r+1) (hs : s+L*H^r≤N) :
    ¬confined touch A s (L*H^r) := by
  induction r generalizing s A with
  | zero =>
    simp only [pow_zero,mul_one] at hs ⊢
    exact hbase A s hA hs
  | succ r ih =>
    let l := L*H^r
    have hl : 0<l := by dsimp [l];positivity
    have he : L*H^(r+1)=H*l := by dsimp [l];ring
    rw [he] at hs ⊢
    intro hconf
    obtain ⟨k,hk,i,hi,hskip⟩ := hmiss A s l hl hs hconf (by omega)
    have hk' : k*l+l≤H*l := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right l (Nat.succ_le_of_lt hk)
    apply ih (A.erase i) (s+k*l) (by rw [Finset.card_erase_of_mem hi,hA];omega)
      (show s+k*l+l≤N by omega)
    intro j hj y hy
    apply Finset.mem_erase.mpr
    refine ⟨fun e => hskip j hj (e ▸ hy),?_⟩
    apply hconf (k*l+j) (by change j<l at hj;omega)
    simpa [Nat.add_assoc] using hy

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {γ : ℝ}

lemma sep_unit (z : Rows x γ) (hγ : 0<γ) (u : E) (hsep : ∀ i,γ≤⟪u,x i⟫) (i : ι) :
    γ≤⟪u,z.e i⟫ := by
  have s := hsep i
  rw [z.decomp i,real_inner_smul_right] at s
  have sn := nonneg_of_mul_nonneg_right (hγ.le.trans s) (hγ.trans_le (z.len i).1)
  exact s.trans (mul_le_of_le_one_left sn (z.len i).2)

lemma gap_low (z : Rows x γ) (hγ : 0≤γ) (u : E) (hu : ‖u‖=1) (sep : ∀ i,γ≤⟪u,z.e i⟫) (p q : ι) :
    2*γ^2≤gap z p q := by
  have h := real_inner_le_norm u (z.e p+z.e q)
  rw [hu,one_mul,inner_add_right] at h
  have nv : ‖z.e p+z.e q‖^2=2*gap z p q := by
    dsimp only [gap];rw [norm_add_sq_real,z.unit,z.unit];ring
  have sq := pow_le_pow_left₀ (by positivity : 0≤2*γ) (show 2*γ≤‖z.e p+z.e q‖ by
    linarith only [h,sep p,sep q]) 2
  nlinarith only [sq,nv]

lemma warm (z : Rows x γ) (hγ : 0<γ) {B θ : ℝ} (hB : 0<B) (hθ : 0<θ) (t : ℕ) (i : ι)
    (hot : θ≤weight x B t i) : z.score B t i≤1/(B*θ*γ) := by
  by_cases neg : z.score B t i≤0
  · exact neg.trans (by positivity)
  have vp := lt_of_not_ge neg
  change θ≤Real.sigmoid (-(B*⟪point x B t,x i⟫)) at hot
  rw [z.decomp,real_inner_smul_right,← mul_assoc,Real.sigmoid_def,neg_neg,inv_eq_one_div,
    le_div_iff₀ (by positivity)] at hot
  change θ*(1+Real.exp (B*z.l i*z.score B t i))≤1 at hot
  have ex := Real.add_one_le_exp (B*z.l i*z.score B t i)
  have len := (z.len i).1
  rw [le_div_iff₀ (by positivity)]
  have a : B*γ*z.score B t i≤B*z.l i*z.score B t i :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left len hB.le) vp.le
  nlinarith only [hot,ex,a,hθ,mul_le_mul_of_nonneg_left ex hθ.le,mul_le_mul_of_nonneg_left a hθ.le]

variable [DecidableEq ι]

lemma three_base (x : ι→E) {B θ m U : ℝ} (u : E) (hx : ∀ i,‖x i‖≤1) (hu : ‖u‖=1)
    (hsep : ∀ i,γ≤⟪u,x i⟫) (hγ : 0<γ) (hγ' : γ≤1) (hB : 0<B) (hθ : 0<θ) (hm : 0<m) (hm1 : m≤1)
    {s n T : ℕ} (hend : s+n+1≤T) (hfeas : ∀ t≤n,∀ i,0≤⟪point x B (s+t),x i⟫)
    (hmass : ∀ t<T,m≤∑ i,weight x B t i)
    (hsize : (Fintype.card ι:ℝ)*T*θ≤γ^3*m/160) (htau : 1/(B*θ)≤γ^4*m/32)
    (hU : total x B T≤U) {A : Finset ι} (hcard : A.card=3)
    (hconf : confined (touch x B θ) A s n) : (n:ℝ)≤three γ m U := by
  have ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀,_⟩ := ne
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z⟩ := rows x u hγ hx hu hsep
  have sepe := sep_unit z hγ u hsep
  have gl := gap_low z hγ.le u hu sepe
  obtain ⟨d⟩ := dual z A ⟨i₀,‹_›⟩ u hγ hu.le sepe
  have T1 : (1:ℝ)≤T := by exact_mod_cast (by omega : 1≤T)
  have card0 : (0:ℝ)≤Fintype.card ι := Nat.cast_nonneg _
  have g2 : γ^2≤1 := pow_le_one₀ hγ.le hγ'
  have g3 : γ^3≤γ := by nlinarith only [g2,hγ]
  have lamle : (Fintype.card ι:ℝ)*θ≤γ^3*m/160 :=
    le_trans (by nlinarith only [T1,mul_nonneg card0 hθ.le]) hsize
  have τle : 1/(B*θ*γ)≤γ^3*m/32 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity)).mp htau
    nlinarith only [this,hγ]
  have gm : γ^3*m≤γ*m := mul_le_mul_of_nonneg_right g3 hm.le
  have Cbig : 1≤1/γ^2 := by rw [le_div_iff₀ (by positivity)];linarith only [g2]
  have F : Frame z B θ (1/(B*θ*γ)) ((Fintype.card ι:ℝ)*θ) (γ*m/4) (1/γ^2) :=
    { warm := fun t i h => warm z hγ hB hθ t i h
      margin := hγ.le
      heat := le_rfl
      cool := hθ.le
      base := by positivity
      unit := by nlinarith only [hγ',hm1,hm,hγ]
      level := by positivity
      calm := by linarith only [τle,gm,mul_pos hγ hm]
      mild := by linarith only [lamle,gm,mul_pos hγ hm]
      small := fun p q _ => by
        have := mul_le_mul_of_nonneg_right (gl p q) (by positivity : 0≤γ*m/4)
        nlinarith only [this,τle,lamle]
      wide := fun p q _ => by
        rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
        linarith only [gl p q,sq_nonneg γ]
      big := Cbig }
  have stepfloor (t : ℕ) (ht : t<T) : γ*m≤z.used B (t+1)-z.used B t := by
    rw [← total_mass z B t (t+1)]
    have each : ∀ i∈Finset.univ,weight x B t i*γ≤mass z B t (t+1) i := fun i _ => by
      rw [step_mass]
      exact mul_le_mul_of_nonneg_left (z.len i).1 (Real.sigmoid_nonneg _)
    have := Finset.sum_le_sum each
    rw [← Finset.sum_mul] at this
    nlinarith only [this,hmass t ht,hγ]
  have cold (t : ℕ) (lo : s≤t) (hi : t<s+n) (i : ι) (iA : i∉A) : weight x B t i<θ := by
    by_contra! hot
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact iA (hconf j (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hot⟩))
  have spillle : spill z A B s (s+n)≤(Fintype.card ι:ℝ)*T*θ := by
    dsimp only [spill]
    have each : ∀ k∈Aᶜ,mass z B s (s+n) k≤T*θ := by
      intro k hk
      rw [← pieces z B s n k]
      have steps : ∀ j∈Finset.range n,mass z B (s+j) (s+j+1) k≤θ := fun j hj =>
        cold_mass z B (s+j) k (cold (s+j) (by omega) (by have := Finset.mem_range.mp hj;omega) k
          (Finset.mem_compl.mp hk))
      have := Finset.sum_le_sum steps
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at this
      have nT : (n:ℝ)≤T := by exact_mod_cast (by omega : n≤T)
      nlinarith only [this,nT,hθ]
    have := Finset.sum_le_sum each
    rw [Finset.sum_const,nsmul_eq_mul] at this
    have cc : ((Aᶜ).card:ℝ)≤Fintype.card ι := by exact_mod_cast Finset.card_le_univ _
    have tt : 0≤(T:ℝ)*θ := by positivity
    nlinarith only [this,cc,tt,mul_le_mul_of_nonneg_right cc tt]
  have K : Calm z B θ (γ*m/4) (1/γ^2) A s (s+n) :=
    { pos := fun t lo hi i => by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
        have h := hfeas j (by omega) i
        rw [z.decomp i,real_inner_smul_right] at h
        exact nonneg_of_mul_nonneg_right h (hγ.trans_le (z.len i).1)
      conf := fun t lo hi i iA => cold t lo hi i iA
      floor := fun t lo hi => by linarith only [stepfloor t (by omega)]
      ghost := by
        rw [show 2*(1/γ^2)*spill z A B s (s+n)=2*spill z A B s (s+n)/γ^2 by ring,
          div_le_iff₀ (by positivity)]
        nlinarith only [spillle,hsize,hγ,hm,mul_pos (mul_pos hγ hγ) (mul_pos hγ hm)] }
  have W := F.window d hcard n s (s+n) rfl K
  have U0 : 0≤U := le_trans (Finset.sum_nonneg fun i _ => coeff_nonneg x B _ i) hU
  have potb : d.pot B (s+n)≤1/γ^2*U := by
    have each : ∀ i∈Finset.univ,d.v i*z.score B (s+n) i≤d.v i*U := fun i _ => by
      refine mul_le_mul_of_nonneg_left ?_ (d.nonneg i)
      have a := real_inner_le_norm (point x B (s+n)) (z.e i)
      rw [z.unit,mul_one] at a
      exact a.trans ((norm_point_le x B hx _).trans ((total_mono x B (by omega)).trans hU))
    have := Finset.sum_le_sum each
    rw [← Finset.sum_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right d.size U0)
  have pota := pot_nonneg d K le_rfl (Nat.le_add_right s n)
  have m0 : 0<γ*m/4 := by positivity
  have ratio : (d.pot B (s+n)+γ*m/4)/(d.pot B s+γ*m/4)≤1+1/γ^2*U/(γ*m/4) := by
    rw [div_le_iff₀ (by linarith only [pota,m0]),show 1+1/γ^2*U/(γ*m/4)=(γ*m/4+1/γ^2*U)/(γ*m/4) by
      field_simp,div_mul_eq_mul_div,le_div_iff₀ m0]
    have cu : 0≤1/γ^2*U := by positivity
    nlinarith only [potb,pota,cu,m0,mul_nonneg cu pota]
  have lgr := Real.log_le_log (div_pos (by linarith only [pot_nonneg d K (Nat.le_add_right s n) le_rfl,m0])
    (by linarith only [pota,m0])) ratio
  have sp1 : 2*(1/γ^2)*spill z A B s (s+n)/(γ*m/4)≤1 := (div_le_one m0).mpr K.ghost
  have lg : 0≤Real.log (1/(γ*m/4)) := Real.log_nonneg (by
    rw [le_div_iff₀ m0];nlinarith only [hγ',hm1,hm,hγ])
  have Kc0 : 0≤2*(48*(1/γ^2))*(4+20*Real.log (1/(γ*m/4))) := by positivity
  unfold three
  have := mul_le_mul_of_nonneg_left (add_le_add lgr sp1) Kc0
  linarith only [W,this]

end LongTails.Proofs.SeparableLogisticThreeLimit

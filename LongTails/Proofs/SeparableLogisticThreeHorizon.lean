import LongTails.Proofs.SeparableLogisticThreeLimit
import LongTails.Proofs.SeparableLogisticMassWindows

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThreeHorizon

open SeparableLogisticTrajectory SeparableLogisticCoverage SeparableLogisticCounting
open SeparableLogisticThreeLimit
open LongTails.Algorithms.SeparableLogisticFixedSample (three)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

lemma three_nonneg {γ m U : ℝ} (hγ : 0<γ) (hγ' : γ≤1) (hm : 0<m) (hm1 : m≤1) (hU : 0≤U) :
    0≤three γ m U := by
  have m0 : 0<γ*m/4 := by positivity
  have lg : 0≤Real.log (1/(γ*m/4)) := Real.log_nonneg (by
    rw [le_div_iff₀ m0];nlinarith only [hγ',hm1,hm,hγ])
  have l2 : 0≤Real.log (1+1/γ^2*U/(γ*m/4)) := Real.log_nonneg (by
    have : 0≤1/γ^2*U/(γ*m/4) := by positivity
    linarith only [this])
  unfold three
  positivity

lemma window_limit3 (x : ι→E) {B θ γ m U : ℝ} (u : E) (hx : ∀ i,‖x i‖≤1) (hu : ‖u‖=1)
    (hsep : ∀ i,γ≤⟪u,x i⟫) (hγ : 0<γ) (hγ' : γ≤1) (hB : 0<B) (hθ : 0<θ) (hm : 0<m) (hm1 : m≤1)
    {s l K T L₃ : ℕ} (hend : s+l≤T) (hfeas : ∀ t<l,∀ i,0≤⟪point x B (s+t),x i⟫)
    (hmass : ∀ t<T,m≤∑ i,weight x B t i)
    (hsize : (Fintype.card ι:ℝ)*T*θ≤γ^3*m/160) (htau : 1/(B*θ)≤γ^4*m/32)
    (hghost : total x B T*((Fintype.card ι:ℝ)*T*θ)≤γ^2*m^2/4)
    (hgrowth : total x B T<(1+γ^2/2)^K*m) (hU : total x B T≤U) (hL : three γ m U+1<L₃)
    {A : Finset ι} {r : ℕ} (hcard : A.card=r+3) (hconf : confined (touch x B θ) A s l) :
    l<L₃*(K+1)^r := by
  let f := fun t => touch x B θ (s+t)
  have g2 : γ^2≤1 := pow_le_one₀ hγ.le hγ'
  have htau2 : 1/(B*θ)≤γ^2*m/4 := htau.trans (by
    nlinarith only [g2,mul_pos (pow_pos hγ 2) hm,mul_le_mul_of_nonneg_right g2 (mul_pos (pow_pos hγ 2) hm).le])
  have U0 : 0≤U := le_trans (Finset.sum_nonneg fun i _ => coeff_nonneg x B _ i) hU
  have t0 := three_nonneg hγ hγ' hm hm1 U0
  have L0 : 0<L₃ := by
    have : (0:ℝ)<L₃ := by linarith only [t0,hL]
    exact_mod_cast this
  have hbase (C : Finset ι) (a : ℕ) (hC : C.card=2+1) (ha : a+L₃≤l) : ¬confined f C a L₃ := by
    intro h
    have tb := three_base x u hx hu hsep hγ hγ' hB hθ hm hm1 (s:=s+a) (n:=L₃-1) (T:=T) (by omega)
      (fun t ht i => by simpa only [Nat.add_assoc] using hfeas (a+t) (by omega) i) hmass hsize htau hU
      hC (fun t ht => by simpa only [f,Nat.add_assoc] using h t (by omega))
    rw [Nat.cast_sub (by omega)] at tb
    push_cast at tb
    linarith only [tb,hL]
  have hmiss (C : Finset ι) (a w : ℕ) (hw : 0<w) (ha : a+(K+1)*w≤l)
      (hconf' : confined f C a ((K+1)*w)) (_ : 2≤C.card) :
      ∃ k<K+1,∃ i∈C,∀ j<w,i∉f (a+k*w+j) := by
    have hP : 0<(K+1)*w := Nat.mul_pos (by omega) hw
    have hC (t : ℕ) (hat : s+a≤t) (ht : t<s+a+(K+1)*w) : touch x B θ t⊆C := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hat
      simpa [f,Nat.add_assoc] using hconf' j (by omega)
    have he := missing_block x u hx hu hsep hγ hB hθ hm (s:=s+a) (l:=w) (K:=K) (T:=T) hw (by omega) C
      (hfeas a (by omega)) hC (hmass _ (by omega)) htau2 hghost hgrowth
    simpa [f,Nat.add_assoc] using he
  by_contra! hn
  apply count_from f l (K+1) L₃ 2 (by omega) L0 hbase hmiss r A 0 (by omega) (by simpa using hn)
  intro t ht
  simpa [f] using hconf t (by omega)

lemma horizon3 [Nonempty ι] (x : ι→E) (u : E) {B θ γ m U : ℝ} (hx : ∀ i,‖x i‖≤1) (hu : ‖u‖=1)
    (hsep : ∀ i,γ≤⟪u,x i⟫) (hg : 0<γ) (hg' : γ≤1) (hB : 0<B) (hθ : 0<θ) (hm : 0<m) (hm1 : m≤1)
    (K J T L₃ Q : ℕ) (hn : 4≤Fintype.card ι)
    (hsize : (Fintype.card ι:ℝ)*T*θ≤γ^3*m/160) (htau : 1/(B*θ)≤γ^4*m/32)
    (hghost : total x B T*((Fintype.card ι:ℝ)*T*θ)≤γ^2*m^2/4)
    (hgrowth : U<(1+γ^2/2)^K*m) (hU : total x B T≤U)
    (hJ : U<(1+γ^2/2)^J*max ((Fintype.card ι:ℝ)/2) (U*m))
    (hmass : ∀ t<T,m≤∑ i,weight x B t i) (hL : three γ m U+1<L₃) (hQ : γ^2*U≤Q)
    (hT : T=⌈U⌉₊+1+J*(Q*(L₃*(K+1)^(Fintype.card ι-4)))) : False := by
  let d := ⌈U⌉₊+1
  let W := L₃*(K+1)^(Fintype.card ι-4)
  let f := fun j : ℕ => d+j*(Q*W)
  let P := fun j => total x B (f j)
  have fJ : f J=T := hT.symm
  have fmono : Monotone f := fun i j h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have dT : d≤T := by rw [← fJ];exact Nat.le_add_right _ _
  have g2 : γ^2≤1 := pow_le_one₀ hg.le hg'
  have h₁ : (Fintype.card ι:ℝ)/2≤total x B d := by
    have h := total_mono x B (show 1≤d by dsimp only [d];omega)
    rw [show 1=0+1 by decide,total_succ] at h
    simpa [point,total,coeff,weight,div_eq_mul_inv] using h
  have h₂ : U*m≤total x B d := by
    have h₃ : U≤(d:ℝ) := le_trans (Nat.le_ceil U) (by exact_mod_cast Nat.le_succ _)
    exact (mul_le_mul_of_nonneg_right h₃ hm.le).trans
      (total_duration x B m d (fun t ht => hmass t (by omega)))
  have hstart : max ((Fintype.card ι:ℝ)/2) (U*m)≤P 0 := by
    change _≤total x B (d+0*(Q*W))
    rw [zero_mul,Nat.add_zero];exact max_le h₁ h₂
  have hlast : P J≤U := by change total x B (f J)≤U;rw [fJ];exact hU
  have hpow : 0≤(1+γ^2/2)^J := by positivity
  obtain ⟨j,hj,hcut⟩ := SeparableLogisticMassWindows.outer_block (P:=P) (a:=γ^2/2) (by positivity) J
    (hlast.trans_lt (hJ.trans_le (mul_le_mul_of_nonneg_left hstart hpow)))
  let a := f j
  have hab : f (j+1)=a+Q*W := by dsimp only [a,f];ring
  have aT : a+Q*W≤T := by rw [← hab,← fJ];exact fmono (by omega)
  have card4 : (4:ℝ)≤Fintype.card ι := by exact_mod_cast hn
  have Pj2 : 2≤P j := by
    have := total_mono x B (show d≤f j from Nat.le_add_right _ _)
    change total x B d≤P j at this
    linarith only [this,h₁,card4]
  have PjU : P j≤U := (total_mono x B (show f j≤T by rw [← fJ];exact fmono hj.le)).trans hU
  obtain ⟨i,hi⟩ := SeparableLogisticMassWindows.far_row x u hu hg hsep a (by
    change 0<P j;linarith only [Pj2])
  change γ^2*P j≤_ at hi
  have gp : 0<γ^2 := pow_pos hg 2
  have hfar : 1/(B*θ)≤γ^2/2*P j := by
    refine htau.trans ?_
    nlinarith only [g2,gp,hm1,hm,Pj2,mul_le_mul_of_nonneg_left Pj2 gp.le,
      mul_le_mul_of_nonneg_right g2 (mul_pos gp hm).le,mul_le_mul_of_nonneg_left hm1 gp.le]
  have untouched (t : ℕ) (lo : a≤t) (hi' : t<a+Q*W) : i∉touch x B θ t := by
    intro hk
    have htouched := margin_touched x hB hθ t i (Finset.mem_filter.mp hk).2
    have hmv := (abs_le.mp (margin_move x B hx lo i)).1
    have htime := total_mono x B hi'.le
    rw [← hab] at htime
    change total x B t≤P (j+1) at htime
    change -(total x B t-P j)≤_ at hmv
    linarith only [hi,hcut,hfar,htouched,hmv,htime]
  by_cases good : ∃ k<Q,∀ t<W,∀ i',0≤⟪point x B (a+k*W+t),x i'⟫
  · obtain ⟨k,hk,feas⟩ := good
    have inner : (k+1)*W≤Q*W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at inner
    have conf : confined (touch x B θ) (Finset.univ.erase i) (a+k*W) W := fun t ht y hy =>
      Finset.mem_erase.mpr ⟨by rintro rfl;exact untouched (a+k*W+t) (by omega) (by omega) hy,
        Finset.mem_univ _⟩
    have lim := window_limit3 x u hx hu hsep hg hg' hB hθ hm hm1 (s:=a+k*W) (l:=W) (K:=K) (T:=T)
      (L₃:=L₃) (by omega) feas hmass hsize htau hghost (hU.trans_lt hgrowth) hU hL
      (r:=Fintype.card ι-4) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ];omega) conf
    exact lt_irrefl _ lim
  · push Not at good
    have heavy : ∀ k≤Q,(k:ℝ)/2≤total x B (a+k*W)-total x B a := by
      intro k
      induction k with
      | zero => intro _;simp
      | succ k ih =>
        intro hk
        obtain ⟨t,tW,i',neg⟩ := good k (by omega)
        have hneg : 1/2≤weight x B (a+k*W+t) i' := by
          have hh := Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB.le neg.le))
          simpa only [weight,Real.sigmoid_zero,one_div] using hh
        have hm' := Finset.single_le_sum (f:=weight x B (a+k*W+t)) (fun k _ => Real.sigmoid_nonneg _)
          (Finset.mem_univ i')
        have m1 := total_mono x B (show a+k*W≤a+k*W+t by omega)
        have m2 := total_mono x B (show a+k*W+t+1≤a+(k+1)*W by rw [Nat.succ_mul];omega)
        rw [total_succ] at m2
        have := ih (by omega)
        push_cast
        linarith only [this,m1,m2,hm',hneg]
    have hq := heavy Q le_rfl
    rw [← hab] at hq
    change (Q:ℝ)/2≤P (j+1)-P j at hq
    nlinarith only [hq,hcut,hQ,PjU,mul_le_mul_of_nonneg_left PjU gp.le]

end LongTails.Proofs.SeparableLogisticThreeHorizon

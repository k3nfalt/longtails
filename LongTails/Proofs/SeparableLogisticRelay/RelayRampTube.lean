import LongTails.Proofs.SeparableLogisticRelay.RelayRampAccounting
namespace LogisticUniformCollision.Balanced
open Replay Real Set LogisticUniformRelay
lemma ramp_tube {B A:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (theta:0≤f.θ) (k:f.k=4)
    (H:1/8≤w.h) (s:0≤f.s) (base:2*A≤U f w B) (ap:0<A) (limit:2*U f w B≤B/100)
    (β:B*f.δ∈Icc (0:ℝ) (1/100)) (J:ℕ) (size:(2:ℝ)^J≤B/1000)
    (resource:(J:ℝ)/A+3*(2:ℝ)^J/B≤1/100) (short:(J:ℝ)/B≤1/100):
    let p:=orbit B f w
    ∀ i≤J,(∀ j < i,|u f (p j) B|≤(2:ℝ)^j) →
      (y f (p i) B-y f w B)∈Icc (-(B*f.δ)) (2*(B*f.δ)) ∧
      A≤U f (p i) B ∧ U f (p i) B≤2*U f w B ∧ (p i).h≤w.h+f.s/100:=by
  intro p
  have bp:0<B:=by linarith only [b]
  let q:=fun i a=>weights B f (p i) a
  have pay (i:ℕ) (il:i≤J) (hist:∀ j < i,|u f (p j) B|≤(2:ℝ)^j) (lo:∀ j < i,A≤U f (p j) B) (up:∀ j < i,U f (p j) B≤2*U f w B):
      (y f (p i) B-y f w B)∈Icc (-(B*f.δ)) (2*(B*f.δ)) ∧ (p i).h≤w.h+f.s/100:=by
    have ij:(i:ℝ)≤J:=by exact_mod_cast il
    have quiet (j:ℕ) (jl:j < i):0≤q j 2 ∧ B*q j 2≤1:=by
      have pw:(2:ℝ)^j≤(2:ℝ)^J:=pow_le_pow_right₀ (by norm_num) (jl.le.trans il)
      have r:|u f (p j) B|≤B/1000:=(hist j jl).trans (pw.trans size)
      have h:1/8≤(p j).h:=H.trans (Replay.height _ _ _ _ s).1
      have cap:U f (p j) B≤B:=(up j jl).trans (limit.trans (by linarith only [b]))
      exact ⟨(Reset.probabilities B f (p j) 2).1,geometric_cold C b h r cap⟩
    have cold:=cold_sum bp i quiet
    have small:(∑j∈Finset.range i,q j 2)≤1/100:=cold.2.trans ((div_le_div_of_nonneg_right ij bp.le).trans short)
    have total:∑j∈Finset.range i,q j 1≤101/100:=by
      cases i with
      | zero=>norm_num
      | succ n=>
        have pay:=ramp_weights (q:=fun j=>q j 1) (x:=fun j=>u f (p j) B) bp ap n
          (fun j le=>hist j (by omega))
          (fun j jl=>by
            have h:=ramp_dose (p j) (by linarith only [C.aa.1]) theta bp ap (lo j (by omega))
            rw [←show p (j+1)=realStep B f (p j) from at_step B f w j] at h
            exact h)
        have nle:n≤J:=by omega
        have nR:(n:ℝ)≤J:=by exact_mod_cast nle
        have pow:(2:ℝ)^n≤(2:ℝ)^J:=pow_le_pow_right₀ (by norm_num) nle
        have z:=div_le_div_of_nonneg_right nR ap.le
        have z':=div_le_div_of_nonneg_right (show 3*((2:ℝ)^n-1)≤3*(2:ℝ)^J by linarith only [pow]) bp.le
        have pr:q n 1≤1:=(Reset.probabilities B f (p n) 1).2
        rw [Finset.sum_range_succ]
        linarith only [pay,pr,z,z',resource]
    obtain ⟨en,h⟩:=integral B f w k i
    change y f (p i) B-y f w B=(B*f.δ)*((∑j∈Finset.range i,q j 1)-4*∑j∈Finset.range i,q j 2) at en
    change (p i).h-w.h=f.s*∑j∈Finset.range i,q j 2 at h
    have positive:0≤∑j∈Finset.range i,q j 1:=Finset.sum_nonneg fun j _=>(Reset.probabilities B f (p j) 1).1
    refine ⟨⟨?_,?_⟩,by nlinarith only [h,mul_le_mul_of_nonneg_left small s]⟩
    · nlinarith only [en,mul_le_mul_of_nonneg_left (show -(1:ℝ)≤(∑j∈Finset.range i,q j 1)-4*∑j∈Finset.range i,q j 2 by linarith only [positive,small]) β.1]
    · nlinarith only [en,mul_le_mul_of_nonneg_left (show (∑j∈Finset.range i,q j 1)-4*∑j∈Finset.range i,q j 2≤2 by linarith only [total,cold.1]) β.1]
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih=>
    intro il hist
    have old (j:ℕ) (jl:j < i):=ih j jl (jl.le.trans il) (fun l ll=>hist l (by omega))
    obtain ⟨en,h⟩:=pay i il hist (fun j jl=>(old j jl).2.1) (fun j jl=>(old j jl).2.2.1)
    obtain ⟨a,z⟩:=log_energy β.1 β.2 _ _ en
    exact ⟨en,(by change A≤Real.exp (y f (p i) B);apply le_trans _ a;change A≤U f w B/2;linarith only [base]),z,h⟩
end LogisticUniformCollision.Balanced

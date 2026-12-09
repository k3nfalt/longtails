import LongTails.Proofs.SeparableLogisticRelay.RelayRampChart

namespace LogisticUniformCollision.Balanced
open Replay Param Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting

lemma thermal_tube {B A:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (theta:0≤f.θ) (k:f.k=4)
    (H:1/8≤w.h) (s:0≤f.s) (base:2*A≤U f w B) (ap:0<A) (limit:2*U f w B≤B/100)
    (β:0≤B*f.δ) (J:ℕ) (size:(2:ℝ)^J≤B/1000)
    (resource:(J:ℝ)/A+3*(2:ℝ)^J/B≤1/100) (short:(J:ℝ)/B≤1/100)
    (pay1:(B*f.δ)*((J:ℝ)/A+3*(2:ℝ)^J/B)≤1/100) (pay2:4*(B*f.δ)*((J:ℝ)/B)≤1/100):
    let p:=orbit B f w
    ∀ i≤J,(∀ j ≤ i,|u f (p j) B|≤(2:ℝ)^j) →
      (y f (p i) B-y f w B)∈Icc (-(B*f.δ)) (2*(B*f.δ)) ∧
      A≤U f (p i) B ∧ U f (p i) B≤2*U f w B ∧ (p i).h≤w.h+f.s/100:=by
  intro p
  have bp:0<B:=by linarith only [b]
  let q:=fun i a=>weights B f (p i) a
  have pay (i:ℕ) (il:i≤J) (hist:∀ j ≤ i,|u f (p j) B|≤(2:ℝ)^j) (lo:∀ j < i,A≤U f (p j) B) (up:∀ j < i,U f (p j) B≤2*U f w B):
      (y f (p i) B-y f w B)∈Icc (-(B*f.δ)) (2*(B*f.δ)) ∧ (p i).h≤w.h+f.s/100 ∧ (y f (p i) B-y f w B)∈Icc (-(1/100:ℝ)) (2*(1/100)):=by
    have ij:(i:ℝ)≤J:=by exact_mod_cast il
    have quiet (j:ℕ) (jl:j < i):0≤q j 2 ∧ B*q j 2≤1:=by
      have pw:(2:ℝ)^j≤(2:ℝ)^J:=pow_le_pow_right₀ (by norm_num) (jl.le.trans il)
      have r:|u f (p j) B|≤B/1000:=(hist j jl.le).trans (pw.trans size)
      have h:1/8≤(p j).h:=H.trans (Replay.height _ _ _ _ s).1
      have cap:U f (p j) B≤B:=(up j jl).trans (limit.trans (by linarith only [b]))
      exact ⟨(Reset.probabilities B f (p j) 2).1,geometric_cold C b h r cap⟩
    have cold:=cold_sum bp i quiet
    have small:(∑j∈Finset.range i,q j 2)≤1/100:=cold.2.trans ((div_le_div_of_nonneg_right ij bp.le).trans short)
    have total:∑j∈Finset.range i,q j 1≤(J:ℝ)/A+3*(2:ℝ)^J/B:=by
      have total:=ramp_weights (q:=fun j=>q j 1) (x:=fun j=>u f (p j) B) bp ap i hist
        (fun j jl=>by
          have h:=ramp_dose (p j) (by linarith only [C.aa.1]) theta bp ap (lo j jl)
          rw [←show p (j+1)=realStep B f (p j) from at_step B f w j] at h
          exact h)
      have p:(2:ℝ)^i≤(2:ℝ)^J:=pow_le_pow_right₀ (by norm_num) il
      have d:=div_le_div_of_nonneg_right ij ap.le
      have e:=div_le_div_of_nonneg_right (show 3*((2:ℝ)^i-1)≤3*(2:ℝ)^J by linarith only [p]) bp.le
      linarith only [total,d,e]
    obtain ⟨en,h⟩:=integral B f w k i
    change y f (p i) B-y f w B=(B*f.δ)*((∑j∈Finset.range i,q j 1)-4*∑j∈Finset.range i,q j 2) at en
    change (p i).h-w.h=f.s*∑j∈Finset.range i,q j 2 at h
    have positive:0≤∑j∈Finset.range i,q j 1:=Finset.sum_nonneg fun j _=>(Reset.probabilities B f (p j) 1).1
    have neg:=mul_le_mul_of_nonneg_left (cold.2.trans (div_le_div_of_nonneg_right ij bp.le)) (show 0≤4*(B*f.δ) by linarith only [β])
    have rise:=mul_le_mul_of_nonneg_left total β
    have nh:=mul_nonneg β positive
    have nz:=mul_nonneg β cold.1
    refine ⟨⟨?_,?_⟩,by nlinarith only [h,mul_le_mul_of_nonneg_left small s],
      by nlinarith only [en,neg,pay2,nh],by nlinarith only [en,rise,pay1,nz]⟩
    · nlinarith only [en,mul_le_mul_of_nonneg_left (show -(1:ℝ)≤(∑j∈Finset.range i,q j 1)-4*∑j∈Finset.range i,q j 2 by linarith only [positive,small]) β]
    · nlinarith only [en,mul_le_mul_of_nonneg_left (show (∑j∈Finset.range i,q j 1)-4*∑j∈Finset.range i,q j 2≤2 by linarith only [total,resource,cold.1]) β]
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih=>
    intro il hist
    have old (j:ℕ) (jl:j < i):=ih j jl (jl.le.trans il) (fun l ll=>hist l (by omega))
    obtain ⟨en,h,narrow⟩:=pay i il hist (fun j jl=>(old j jl).2.1) (fun j jl=>(old j jl).2.2.1)
    obtain ⟨a,z⟩:=log_energy (β:=1/100) (by norm_num) le_rfl _ _ narrow
    exact ⟨en,(by change A≤Real.exp (y f (p i) B);apply le_trans _ a;change A≤U f w B/2;linarith only [base]),z,h⟩

lemma thermal_launch {B A:ℝ} (large:10^50≤B) (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w)
    (O:ℝ→Prop) (init:span (fun x=>(u (f x) (w x) B+1)/2) O)
    (J:ℕ) (geom:∀x,O x→Coeff (f x)) (θ:∀x,O x→(f x).θ∈Icc (0:ℝ) 1)
    (pitch:∀x,O x→(f x).k=4) (axial:∀x,O x→0≤(f x).s)
    (base:∀x,O x→2*A≤U (f x) (w x) B) (H:∀x,O x→1/8≤(w x).h)
    (β:∀x,O x→0≤B*(f x).δ) (min:1≤A)
    (limit:∀x,O x→2*U (f x) (w x) B≤B/100) (size:(2:ℝ)^J≤B/1000)
    (resource:(J:ℝ)/A+3*(2:ℝ)^J/B≤1/100) (short:(J:ℝ)/B≤1/100)
    (pay1:∀x,O x→(B*(f x).δ)*((J:ℝ)/A+3*(2:ℝ)^J/B)≤1/100)
    (pay2:∀x,O x→4*(B*(f x).δ)*((J:ℝ)/B)≤1/100):
    let p:=fun x i=>orbit B (f x) (w x) i
    span (fun x=>(u (f x) (p x J) B+(2:ℝ)^J)/(2*(2:ℝ)^J)) (fun x=>
      O x ∧ (∀ i < J,|u (f x) (p x i) B|≤(2:ℝ)^i ∧ U (f x) (p x i) B≤2*U (f x) (w x) B) ∧
      A≤U (f x) (p x J) B ∧ U (f x) (p x J) B≤2*U (f x) (w x) B ∧ (p x J).h≤(w x).h+(f x).s/100 ∧
      y (f x) (p x J) B-y (f x) (w x) B∈Icc (-(B*(f x).δ)) (2*(B*(f x).δ))):=by
  intro p
  let X:=fun i x=>u (f x) (p x i) B
  have ci (i:ℕ):Continuous (X i):=continuous_const.mul (iter f CF B w CW i).1
  have bp:0<B:=by linarith only [large]
  have ap:0<A:=by linarith only [min]
  have details (x:ℝ) (o:O x) (i:ℕ) (il:i≤J) (hist:∀ j ≤ i,|X j x|≤(2:ℝ)^j):=
    thermal_tube large (geom x o) (θ x o).1 (pitch x o) (H x o) (axial x o) (base x o) ap (limit x o) (β x o) J size resource short (pay1 x o) (pay2 x o) i il hist
  have flip (i:ℕ) (il:i<J) (x:ℝ) (o:O x) (hist:∀ j < i,|X j x|≤(2:ℝ)^j):
      (X i x= -((2:ℝ)^i)→(2:ℝ)^(i+1)≤X (i+1) x) ∧ (X i x=(2:ℝ)^i→X (i+1) x≤ -((2:ℝ)^(i+1))):=by
    have h:(1/8:ℝ)≤(p x i).h:=(H x o).trans (Replay.height (f x) _ _ _ (axial x o)).1
    have r:(2:ℝ)^i≤B/1000:=(pow_le_pow_right₀ (by norm_num) il.le).trans size
    have edge (raw:|X i x|≤(2:ℝ)^i) :
        (X i x=(2:ℝ)^i → u (f x) (realStep B (f x) (p x i)) B≤ -2*(2:ℝ)^i) ∧
        (X i x= -((2:ℝ)^i) → 2*(2:ℝ)^i≤u (f x) (realStep B (f x) (p x i)) B):=by
      have inside (j:ℕ) (le : j ≤ i):|X j x|≤(2:ℝ)^j:=by
        rcases le.eq_or_lt with h|h
        · subst j;exact raw
        · exact hist j h
      obtain ⟨_,lo,upper,_⟩:=details x o i il.le inside
      have cap:U (f x) (p x i) B≤B/100:=upper.trans (limit x o)
      exact ramp (geom x o) (θ x o) (one_le_pow₀ (by norm_num:(1:ℝ)≤2)) (min.trans lo)
        (by linarith only [cap]:100*U (f x) (p x i) B≤B) (by linarith only [r,large]:100*(2:ℝ)^i≤B)
        (geometric_cold (geom x o) large h (raw.trans r) (cap.trans (by linarith only [large])))
    have eq:p x (i+1)=realStep B (f x) (p x i):=at_step B (f x) (w x) i
    constructor
    · intro hx;change (2:ℝ)^(i+1)≤u (f x) (p x (i+1)) B;rw [eq,pow_succ,mul_comm]
      exact (edge (by rw [hx,abs_neg,abs_of_nonneg (by positivity)])).2 hx
    · intro hx;change u (f x) (p x (i+1)) B≤ -((2:ℝ)^(i+1));rw [eq,pow_succ,mul_comm]
      simpa only [neg_mul] using (edge (by rw [hx,abs_of_nonneg (by positivity)])).1 hx
  have initial:span (fun x=>(X 0 x+(2:ℝ)^0)/(2*(2:ℝ)^0)) O:=by simpa [p,X,orbit] using init
  obtain ⟨a,b,ab,ed,all⟩:=finite_strip X ci (fun i=>(2:ℝ)^i) (fun _=>by positivity) initial flip
  refine ⟨a,b,ab,ed,?_⟩
  intro x hx;obtain ⟨⟨o,hist⟩,raw⟩:=all x hx
  have inside (j:ℕ) (le : j ≤ J):|X j x|≤(2:ℝ)^j:=by
    rcases le.eq_or_lt with h|h
    · subst j
      have ends := raw
      change 0≤(X J x+(2:ℝ)^J)/(2*(2:ℝ)^J) ∧ (X J x+(2:ℝ)^J)/(2*(2:ℝ)^J)≤1 at ends
      have d : 0<2*(2:ℝ)^J:=by positivity
      have r:=(div_le_iff₀ d).mp ends.2
      have l:=(le_div_iff₀ d).mp ends.1
      exact abs_le.mpr ⟨by linarith only [l],by linarith only [r]⟩
    · exact hist j h
  obtain ⟨E,lo,hi,h⟩:=details x o J le_rfl inside
  exact ⟨⟨o,fun i il=>⟨hist i il,(details x o i il.le (fun j jh=>inside j (by omega))).2.2.1⟩,lo,hi,h,E⟩,raw⟩

end LogisticUniformCollision.Balanced

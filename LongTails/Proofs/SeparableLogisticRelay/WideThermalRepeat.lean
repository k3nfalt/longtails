import LongTails.Proofs.SeparableLogisticRelay.WideThermalEpoch
namespace LogisticUniformCollision.Balanced.Wide
open Param Replay Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting

lemma repeat_epochs {B β δ : ℝ} (big:10^50≤B) (dp:0<δ) (du:δ≤1/100) (scale:B*δ=β)
    (temp:2000≤log β) (band:1000*β≤log B) (size:exp 100≤log B) (M:ℕ)
    (f : ℝ→Frame) (w : ℝ→State) (CF : ContinuousFrame f) (CW : ContinuousState w)
    (O : ℝ→Prop) (entry : span (fun x=>(u (f x) (w x) B+1)/2) O)
    (g : ∀x,O x→ThermalCore B β (f x)) (pitch:∀x,O x→(f x).δ=δ)
    (odds : ∀x,O x→8*β≤U (f x) (w x) B ∧ 1600*U (f x) (w x) B≤B)
    (h : ∀x,O x→(w x).h∈Icc (1/8:ℝ) (23/100))
    (budget : ∀x,O x→(M:ℝ)*(f x).s≤2/100) :
    ∃x,O x ∧ ∀z<M*(1+duration β δ+rampTime B+4),∃a,
      1/(1+100*B*exp (β/100+1))≤weights B (f x) (orbit B (f x) (w x) z) a := by
  let K:=1+duration β δ+rampTime B+4
  let v:=fun x i=>orbit B (f x) (w x) i
  let P:=fun k x=>O x ∧ (8*β≤U (f x) (v x (k*K)) B ∧ 1600*U (f x) (v x (k*K)) B≤B) ∧
    (v x (k*K)).h∈Icc (1/8:ℝ) (23/100+2*(k:ℝ)*(f x).s) ∧
    ∀z<k*K,∃a,1/(1+100*B*exp (β/100+1))≤weights B (f x) (v x z) a
  have spans (k:ℕ) (le:k≤M):span (fun x=>(u (f x) (v x (k*K)) B+1)/2) (P k):=by
    induction k with
    | zero =>
      obtain ⟨a,d,ad,ed,q⟩:=entry
      refine ⟨a,d,ad,by simpa only [v,Nat.zero_mul,orbit,Function.iterate_zero,id_eq] using ed,?_⟩
      intro x hx
      obtain ⟨o,raw⟩:=q x hx
      refine ⟨?_,by simpa only [v,Nat.zero_mul,orbit,Function.iterate_zero,id_eq] using raw⟩
      exact ⟨o,by simpa only [v,Nat.zero_mul,orbit,Function.iterate_zero,id_eq] using odds x o,
        by simpa only [v,Nat.zero_mul,orbit,Function.iterate_zero,id_eq,Nat.cast_zero,mul_zero,zero_mul,add_zero] using h x o,
        by intro z hz;simp only [Nat.zero_mul,Nat.not_lt_zero] at hz⟩
    | succ k ih =>
      let base:=fun x=>v x (k*K)
      have cc:ContinuousState base:=iter f CF B w CW _
      have floor (x:ℝ) (o:P k x):(base x).h∈Icc (1/8:ℝ) (28/100):=by
        have hs:0≤(f x).s:=(g x o.1).s.1
        have kM:(k:ℝ)≤M:=by exact_mod_cast (Nat.le_succ k).trans le
        exact ⟨o.2.2.1.1,by change (v x (k*K)).h≤28/100;nlinarith only [o.2.2.1.2,
          (mul_le_mul_of_nonneg_right kM hs).trans (budget x o.1)]⟩
      obtain ⟨a,d,ad,ed,q⟩:=epoch big dp du scale temp band size f base CF cc (P k)
        (fun x o=>g x o.1) (fun x o=>pitch x o.1) floor (fun _ o=>o.2.1) (ih (by omega))
      have step (x:ℝ):v x ((k+1)*K)=orbit B (f x) (base x) K:=by
        dsimp only [v,base];rw [Nat.succ_mul,orbit_add]
      refine ⟨a,d,ad,by simpa only [step] using ed,?_⟩
      intro x hx
      obtain ⟨⟨o,epoch⟩,raw⟩:=q x hx
      refine ⟨⟨o.1,step x ▸ epoch.range,⟨?_,?_⟩,?_⟩,by simpa only [step] using raw⟩
      · rw [step];exact o.2.2.1.1.trans epoch.lower
      · rw [step,Nat.cast_succ]
        have prev:(base x).h≤23/100+2*(k:ℝ)*(f x).s:=o.2.2.1.2
        nlinarith only [prev,epoch.height]
      · intro z bound
        by_cases before:z<k*K
        · exact o.2.2.2 z before
        have remain:z-k*K<K:=by rw [Nat.succ_mul] at bound;omega
        dsimp only [v];rw [show z=k*K+(z-k*K) by omega,orbit_add]
        exact epoch.live _ remain
  obtain ⟨a,d,ad,_,q⟩:=spans M le_rfl
  have o:=(q a ⟨le_rfl,ad⟩).1
  exact ⟨a,o.1,o.2.2.2⟩

end LogisticUniformCollision.Balanced.Wide

import LongTails.Proofs.SeparableLogisticRelay.VariableThermalEpoch
namespace LogisticUniformCollision.Balanced.Wide.Variable
open Param Replay Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting

lemma repeat_epochs {B D δ ν:ℝ} (big:10^50≤B) (Dp:0<D) (dp:0<δ) (du:δ≤1/100) (cost:D≤B*δ)
    (temp:10000≤log D) (band:1000*D≤log B) (size:exp 100≤log B) (pay:600*δ*(log B)^2≤1)
    (error:exp (-B/1000)≤ν) (small:ν≤Reset.ε₀) (available:1≤ν*exp (log B-100)) (M:ℕ)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w)
    (O:ℝ→Prop) (entry:span (fun x=>(u (f x) (w x) B+1)/2) O)
    (g:∀x,O x→Cycle B D δ ν (f x))
    (odds:∀x,O x→8*(B*(f x).δ)≤U (f x) (w x) B ∧ 1600*U (f x) (w x) B≤B)
    (h:∀x,O x→100*log B≤B*(w x).h ∧ (w x).h≤22/100)
    (budget:∀x,O x→(M:ℝ)*(f x).s≤2/100):
    ∃x,O x ∧ ∀z<M*(1+duration D δ+rampTime B+4),∃a,
      1/(1+100*B*exp (D/100+1))≤weights B (f x) (orbit B (f x) (w x) z) a:=by
  have bp:0≤B:=by linarith only [big]
  let K:=1+duration D δ+rampTime B+4
  let v:=fun x i=>orbit B (f x) (w x) i
  let P:=fun k x=>O x ∧ (8*(B*(f x).δ)≤U (f x) (v x (k*K)) B ∧ 1600*U (f x) (v x (k*K)) B≤B) ∧
    (100*log B≤B*(v x (k*K)).h ∧ (v x (k*K)).h≤22/100+3*(k:ℝ)*(f x).s) ∧
    ∀z<k*K,∃a,1/(1+100*B*exp (D/100+1))≤weights B (f x) (v x z) a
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
      have floor (x:ℝ) (o:P k x):100*log B≤B*(base x).h ∧ (base x).h≤28/100:=by
        have hs:0≤(f x).s:=(g x o.1).axis
        have kM:(k:ℝ)≤M:=by exact_mod_cast (Nat.le_succ k).trans le
        exact ⟨o.2.2.1.1,by change (v x (k*K)).h≤28/100;nlinarith only [o.2.2.1.2,
          (mul_le_mul_of_nonneg_right kM hs).trans (budget x o.1)]⟩
      obtain ⟨a,d,ad,ed,q⟩:=epoch big Dp dp du cost temp band size pay error small available f base CF cc (P k)
        (fun x o=>g x o.1) floor (fun _ o=>o.2.1) (ih (by omega))
      have step (x:ℝ):v x ((k+1)*K)=orbit B (f x) (base x) K:=by
        dsimp only [v,base];rw [Nat.succ_mul,orbit_add]
      refine ⟨a,d,ad,by simpa only [step] using ed,?_⟩
      intro x hx
      obtain ⟨⟨o,epoch⟩,raw⟩:=q x hx
      refine ⟨⟨o.1,step x ▸ epoch.range,⟨?_,?_⟩,?_⟩,by simpa only [step] using raw⟩
      · rw [step];exact o.2.2.1.1.trans (mul_le_mul_of_nonneg_left epoch.lower bp)
      · rw [step,Nat.cast_succ]
        have prev:(base x).h≤22/100+3*(k:ℝ)*(f x).s:=o.2.2.1.2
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

end LogisticUniformCollision.Balanced.Wide.Variable

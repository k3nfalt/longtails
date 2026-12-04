import LongTails.Proofs.SeparableLogisticRelay.ShortWarmSelect

namespace LogisticUniformCollision.ShortSeed

open Replay Param Warm Real Set LongTails.Proofs.SeparableLogisticPlanarShooting

lemma low_prepare {B δ:ℝ} (big:10^8≤B) (noise:exp (-B/1000)≤1/1000000)
    (dp:0<δ) (dt:δ≤1/1000000)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (ready:∀x,O x→LowReady B (f x) (w x)) (same:∀x,O x→(f x).δ=δ)
    (start:∀x,O x→ -(1/1000000:ℝ)≤(w x).E ∧ W (w x) (f x)∈Icc (0:ℝ) (1/100000))
    (enter:span (fun x=>((w x).X (f x) B+8)/16) O) :
    let M:=⌊3/(418*δ)⌋₊
    let v:=fun x=>orbit B (f x) (w x) (3*M)
    span (fun x=>((v x).X (f x) B+8)/16) (fun x=>O x ∧
      W (v x) (f x)∈Icc (1871/10000:ℝ) (1879/10000) ∧
      (v x).E∈Icc (-(21/1000):ℝ) (-(19/1000):ℝ) ∧
      ∀t<3*M,(orbit B (f x) (w x) t).E≤3*δ) :=by
  intro M v
  let p:=fun (j:ℕ) (x:ℝ)=>orbit B (f x) (w x) (3*j)
  let P:=fun (j:ℕ) (x:ℝ)=>O x ∧
    (p j x).E-(w x).E∈Icc (-(2752/1000)*((j:ℝ)*δ)) (-(2748/1000)*((j:ℝ)*δ)) ∧
    W (p j x) (f x)-W (w x) (f x)∈Icc (2610/100*((j:ℝ)*δ)) (2615/100*((j:ℝ)*δ)) ∧
    ∀t<3*j,(orbit B (f x) (w x) t).E≤3*δ
  have pos:0<418*δ:=by positivity
  have floor : (M:ℝ)*(418*δ)≤3 :=(le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have ceil : 3<((M:ℝ)+1)*(418*δ):=(div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have step (j:ℕ) (x:ℝ) : p (j+1) x=orbit B (f x) (p j x) 3:=by
    dsimp only [p];rw [show 3*(j+1)=3*j+3 by omega,orbit_add]
  have span_j (j:ℕ) (le:j≤M):span (fun x=>((p j x).X (f x) B+8)/16) (P j):=by
    induction j with
    | zero =>
      simpa only [p,P,Nat.mul_zero,orbit,Function.iterate_zero,id_eq,sub_self,Nat.cast_zero,zero_mul,mul_zero,
        Icc_self,Set.mem_singleton_iff,implies_true,and_true,Nat.not_lt_zero,IsEmpty.forall_iff] using enter
    | succ j ih =>
      have cap:(j:ℝ)*δ≤3/418:=by
        have hj:(j:ℝ)≤M:=by exact_mod_cast (Nat.le_succ j).trans le
        nlinarith only [floor,mul_le_mul_of_nonneg_right hj dp.le]
      have nz:0≤(j:ℝ)*δ:=by positivity
      have ok (x:ℝ) (q:P j x):LowReady B (f x) (p j x):=by
        obtain ⟨o,E,W',_⟩:=q
        have g:=ready x o
        have h:=height (f x) B (w x) (3*j) g.geom.scale.1
        have z:=(start x o)
        have dn:(p j x).E≤(w x).E:=by linarith only [E.2,nz]
        exact ⟨g.geom,g.coeff,g.phase,g.delta,g.height.trans h.1,by linarith only [z.1,E.1,cap],
          (mul_le_mul_of_nonneg_left dn (by linarith only [big])).trans g.depth,by linarith only [z.2.2,W'.2,cap]⟩
      obtain ⟨a,b,ab,ends,h⟩:=low_select big noise f (p j) CF (iter f CF B w CW _) (P j) ok (ih (by omega))
      refine ⟨a,b,ab,by simpa only [step] using ends,?_⟩
      intro x hx
      obtain ⟨⟨q,en,ws⟩,raw⟩:=h x hx
      have g:=ok x q
      obtain ⟨o,ev,ww,past⟩:=q
      rw [same x o] at en ws
      refine ⟨⟨o,?_,?_,?_⟩,by simpa only [step] using raw⟩
      · rw [step,Nat.cast_succ]
        constructor <;> nlinarith only [en.1,en.2,ev.1,ev.2]
      · rw [step,Nat.cast_succ]
        constructor <;> nlinarith only [ws.1,ws.2,ww.1,ww.2]
      · intro t bound
        by_cases lt:t<3*j
        · exact past t lt
        let z:=t-3*j
        have small:z≤2:=by dsimp only [z];omega
        have grow (u:ℕ): (orbit B (f x) (p j x) u).E≤(p j x).E+(u:ℝ)*δ:=by
          induction u with
          | zero => simp [orbit]
          | succ u hi =>
            have eq:=(Reset.raw_step B (f x) (p j x) u).2.1
            change (orbit B (f x) (p j x) (u+1)).E=(orbit B (f x) (p j x) u).E+
              (f x).δ*(r B (f x) (p j x) u 1-(f x).k*r B (f x) (p j x) u 2) at eq
            rw [same x o,g.geom.pitch] at eq
            have yy:=(Reset.probabilities B (f x) (orbit B (f x) (p j x) u) 1).2
            have zz:=(Reset.probabilities B (f x) (orbit B (f x) (p j x) u) 2).1
            change r B (f x) (p j x) u 1≤1 at yy
            change 0≤r B (f x) (p j x) u 2 at zz
            rw [Nat.cast_succ]
            nlinarith only [eq,hi,mul_le_mul_of_nonneg_left yy dp.le,mul_nonneg dp.le zz]
        have add:t=3*j+z:=by dsimp only [z];omega
        have boundz:(z:ℝ)≤2:=by exact_mod_cast small
        have non:(p j x).E≤0:=nonpos_of_mul_nonpos_right (by linarith only [g.depth]) (by linarith only [big]:0<B)
        rw [add,orbit_add];change (orbit B (f x) (p j x) z).E≤3*δ
        linarith only [grow z,non,mul_le_mul_of_nonneg_right boundz dp.le,dp]
  obtain ⟨a,b,ab,ends,h⟩:=span_j M le_rfl
  refine ⟨a,b,ab,ends,?_⟩
  intro x hx
  obtain ⟨⟨o,en,ws,old⟩,raw⟩:=h x hx
  have z:=start x o
  have g:=ready x o
  have eneg : (w x).E≤0:=nonpos_of_mul_nonpos_right (by linarith only [g.depth]) (by linarith only [big]:0<B)
  exact ⟨⟨o,by change W (p M x) (f x)∈_;constructor <;> nlinarith only [ws.1,ws.2,z.2.1,z.2.2,floor,ceil,dt],
    by change (p M x).E∈_;constructor <;> nlinarith only [en.1,en.2,z.1,eneg,floor,ceil,dt],old⟩,raw⟩

end LogisticUniformCollision.ShortSeed

import LongTails.Proofs.SeparableLogisticRelay.RelayIgnitionStep
import LongTails.Proofs.SeparableLogisticRelay.RelayFiniteStrip
namespace LogisticUniformCollision.Balanced
open Replay Real Set LogisticUniformRelay
lemma at_step (B:ℝ) (f:Frame) (w:State) (i:ℕ):orbit B f w (i+1)=realStep B f (orbit B f w i):=Function.iterate_succ_apply' _ _ _
lemma prepared {B:ℝ} {f:Frame} {w:State} (large:10^50≤B) (lg:220≤Real.log B) (geo:Coeff f) (pitch:f.k=4)
    (d:0≤f.δ) (s:0≤f.s) (height:15/100≤w.h) (bot:-(68/100)*Real.log B≤y f w B)
    (K:ℕ) (tube:y f w B+(B*f.δ)*K≤41):
    let p:=orbit B f w
    ∀i≤K,(∀ j < i,|u f (p j) B|≤1) →
    y f w B≤y f (p i) B ∧ y f (p i) B≤y f w B+(B*f.δ)*i ∧
      100≤B*U f (p i) B ∧ 100*U f (p i) B≤B ∧ 15/100≤(p i).h:=by
  intro p
  have bp:0<B:=by linarith only [large]
  have bd:0≤B*f.δ:=mul_nonneg bp.le d
  have less (i:ℕ) (h:i≤K): y f w B+(B*f.δ)*i≤41:=by
    have hh:(i:ℝ)≤K:=by exact_mod_cast h
    linarith only [tube,mul_le_mul_of_nonneg_left hh bd]
  have start (i:ℕ) (h:i≤K) (hist:∀ j < i,|u f (p j) B|≤1):
      y f w B≤y f (p i) B ∧ y f (p i) B≤y f w B+(B*f.δ)*i:=by
    induction i with
    | zero=>simp [p,orbit]
    | succ i ih=>
      have lt:i<K:=by omega
      have old:=ih lt.le (fun j hj=>hist j (by omega))
      have top: y f (p i) B≤41:=old.2.trans (less i lt.le)
      obtain ⟨_,cap⟩:=thermal_range bp lg (bot.trans old.1) top
      have h0:15/100≤(p i).h:=height.trans (Replay.height f B w i s).1
      have raw:=hist i (by omega)
      have cold:=weak_cold geo large h0 raw top
      have rate:=weak_rate geo large raw cap cold pitch d
      rw [show p (i+1)=realStep B f (p i) from at_step B f w i]
      refine ⟨old.1.trans rate.2.2.2.2.1,?_⟩
      rw [Nat.cast_succ];linarith only [old.2,rate.2.2.2.2.2]
  intro i h hist
  obtain ⟨lo,hi⟩:=start i h hist
  obtain ⟨hot,warm⟩:=thermal_range bp lg (bot.trans lo) (hi.trans (less i h))
  exact ⟨lo,hi,hot,warm,height.trans (Replay.height f B w i s).1⟩
lemma terminal {B:ℝ} {f:Frame} {w:State} (large:10^50≤B) (lg:220≤Real.log B) (geo:Coeff f) (pitch:f.k=4)
    (d:0≤f.δ) (s:0≤f.s) (height:15/100≤w.h) (bot:-(68/100)*Real.log B≤y f w B)
    (β:B*f.δ≤1/1000) (K:ℕ) (cap:(K:ℝ)≤B/1000) (tube:y f w B+(B*f.δ)*K∈Icc (39:ℝ) 41):
    let p:=orbit B f w
    (∀ j < K,|u f (p j) B|≤1)→y f (p K) B∈Icc (0:ℝ) 41:=by
  intro p hist
  let Y:=fun i=>y f (p i) B;let q:=fun i=>weights B f (p i) 1;let r:=fun i=>weights B f (p i) 2
  let v:=fun i=>Real.exp (-f.a*u f (p i) B)
  have bp:0<B:=by linarith only [large]
  have bd:0≤B*f.δ:=mul_nonneg bp.le d
  have bounds (i:ℕ) (il:i≤K):=prepared large lg geo pitch d s height bot K tube.2 i il (fun j hj=>hist j (by omega))
  have top (i:ℕ) (il:i≤K):Y i≤41:=by
    have x: (i:ℝ)≤K:=by exact_mod_cast il
    change y f (p i) B≤41
    linarith only [(bounds i il).2.1,mul_le_mul_of_nonneg_left x bd,tube.2]
  have rate (i:ℕ) (il:i<K):v i∈Icc (0:ℝ) 4 ∧ q i=1/(1+Real.exp (Y i)*v i) ∧
      r i∈Icc (0:ℝ) (1/B) ∧ Y (i+1)=Y i+(B*f.δ)*(q i-4*r i) ∧ Y i≤Y (i+1) ∧ Y (i+1)≤Y i+B*f.δ:=by
    obtain ⟨_,_,_,max,h⟩:=bounds i il.le
    have cold:=weak_cold geo large h (hist i il) (top i il.le)
    dsimp only [Y,q,r,v];rw [show p (i+1)=realStep B f (p i) from at_step B f w i]
    exact weak_rate geo large (hist i il) max cold pitch d
  exact ignite bd β (by linarith only [large]) K Y r q v cap tube (fun i t=>(rate i t).2.2.2.2.1)
    (fun i t=>(rate i t).1) (fun i t=>(rate i t).2.1) (fun i t=>(rate i t).2.2.1) (by linarith only [large])
    (fun i t=>(rate i t).2.2.2.1) (top K le_rfl)
end LogisticUniformCollision.Balanced

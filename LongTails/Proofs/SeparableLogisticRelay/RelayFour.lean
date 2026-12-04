import LongTails.Proofs.SeparableLogisticRelay.RelayReset
namespace LogisticUniformCollision
namespace Reset
open Replay
structure Returning (B:ℝ) (f:Frame) (w:State) : Prop where
  first₁: First B f (orbit B f w 1)
  middle: Full B f (orbit B f w 2)
  first₃: First B f (orbit B f w 3)
  balance: |(orbit B f w 4).lam-(w.lam+1-weights B f w 1-f.θ)|≤12*ε₀
  energy: (orbit B f w 4).E-w.E∈Set.Icc (-(29/10)*f.δ) (-(26/10)*f.δ)
  height: (orbit B f w 4).h-w.h∈Set.Icc ((99/100)*f.s) ((101/100)*f.s)
lemma four {B:ℝ} {f:Frame} {w:State} (C:Coeff f) (b:0≤B) (no:Real.exp (-B/1000)≤ε₀)
    (k:f.k=4) (θ:f.θ∈Set.Icc (74/100:ℝ) (3/4))
    (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (s:f.s∈Set.Icc (0:ℝ) f.δ)
    (E:w.E∈Set.Icc (-1/1000:ℝ) (1/1000)) (h:w.h∈Set.Icc (1/8:ℝ) (3/10))
    (init:w.lam∈Set.Icc (-1/1000:ℝ) (1/1000))
    (start:weights B f w 0≤ε₀ ∧ weights B f w 1∈Set.Icc (18/100:ℝ) (32/100) ∧ weights B f w 2≤ε₀):
    Returning B f w :=by
  let u:=orbit B f w
  let z:=fun i=>weights B f (u i)
  have vals (i:ℕ) (j:Fin 3):z i j∈Set.Icc (0:ℝ) 1:=probabilities B f (u i) j
  have st (i:ℕ):(u (i+1)).lam=(u i).lam+z i 0-z i 1-f.θ*z i 2 ∧
      (u (i+1)).E=(u i).E+f.δ*(z i 1-4*z i 2) ∧ (u (i+1)).h=(u i).h+f.s*z i 2:=by
    simpa only [k] using raw_step B f w i
  have bd (i:ℕ) (ht:i≤4):(u i).E∈Set.Icc (-1/100:ℝ) (1/100) ∧ (u i).h∈Set.Icc (1/8:ℝ) (31/100):=band C k θ δ s E h ht
  change z 0 0≤ε₀ ∧ z 0 1∈Set.Icc _ _ ∧ z 0 2≤ε₀ at start
  have z0:=mul_nonneg (by linarith only [θ.1]:0≤f.θ) (vals 0 2).1
  have z1:=mul_le_mul (show f.θ≤1 by linarith only [θ.2]) start.2.2 (vals 0 2).1 zero_le_one
  have a:|(u 1).lam-(w.lam-z 0 1)|≤2*ε₀:=by
    have p:(u 1).lam=w.lam+z 0 0-z 0 1-f.θ*z 0 2:=(st 0).1
    rw [abs_le];dsimp only [ε₀] at *;constructor <;> nlinarith only [z0,z1,(vals 0 0).1,start.1,p]
  have a0:=abs_le.mp a
  have p1:=first C b no (bd 1 (by decide)).1 (bd 1 (by decide)).2
    (by dsimp only [ε₀] at a0;linarith only [a0.2,start.2.1.1,init.2])
  have l1:|(u 2).lam-(u 1).lam-1|≤3*ε₀:=by simpa only [u,orbit,show 2=1+1 by decide,Function.iterate_succ_apply'] using lam_one θ p1
  have l10:=abs_le.mp l1
  have p2:=full C b no (bd 2 (by decide)).1 (bd 2 (by decide)).2
    (by dsimp only [ε₀] at a0 l10;linarith only [a0.1,start.2.1.2,init.1,l10.1])
  have l2:|(u 3).lam-(u 2).lam+1+f.θ|≤3*ε₀:=by simpa only [u,orbit,show 3=2+1 by decide,Function.iterate_succ_apply'] using lam_full θ p2
  have l20:=abs_le.mp l2
  have p3:=first C b no (bd 3 (by decide)).1 (bd 3 (by decide)).2
    (by dsimp only [ε₀] at a0 l10 l20;linarith only [a0.2,start.2.1.1,init.2,l10.2,l20.2,θ.1])
  have l3:|(u 4).lam-(u 3).lam-1|≤3*ε₀:=by simpa only [u,orbit,show 4=3+1 by decide,Function.iterate_succ_apply'] using lam_one θ p3
  have l30:=abs_le.mp l3
  change 1-ε₀≤z 1 0 ∧ z 1 1≤ε₀ ∧ z 1 2≤ε₀ at p1
  change z 2 0≤ε₀ ∧ 1-ε₀≤z 2 1 ∧ 1-ε₀≤z 2 2 at p2
  change 1-ε₀≤z 3 0 ∧ z 3 1≤ε₀ ∧ z 3 2≤ε₀ at p3
  have es (j:ℕ):=(st j).2.1
  have hs (j:ℕ):=(st j).2.2
  have Eall:(u 4).E-w.E=f.δ*((z 0 1+z 1 1+z 2 1+z 3 1)-4*(z 0 2+z 1 2+z 2 2+z 3 2)):=by
    change (u 4).E-(u 0).E=_
    linarith only [es 0,es 1,es 2,es 3]
  have Hall:(u 4).h-w.h=f.s*(z 0 2+z 1 2+z 2 2+z 3 2):=by
    change (u 4).h-(u 0).h=_
    linarith only [hs 0,hs 1,hs 2,hs 3]
  refine ⟨p1,p2,p3,?_,?_,?_⟩
  · change |(u 4).lam-(w.lam+1-z 0 1-f.θ)|≤12*ε₀
    rw [abs_le];dsimp only [ε₀] at *;constructor <;> linarith only [a0.1,a0.2,l10.1,l10.2,l20.1,l20.2,l30.1,l30.2]
  · rw [Set.mem_Icc,Eall,mul_comm f.δ]
    constructor <;> apply mul_le_mul_of_nonneg_right _ δ.1 <;> dsimp only [ε₀] at * <;>
      linarith only [start.2.1.1,start.2.1.2,start.2.2,p1.2.1,p1.2.2,p2.2.1,p2.2.2,p3.2.1,p3.2.2,
        (vals 1 1).1,(vals 3 1).1,(vals 0 2).1,(vals 1 2).1,(vals 3 2).1,(vals 2 1).2,(vals 2 2).2]
  · rw [Set.mem_Icc,Hall,mul_comm f.s]
    constructor <;> apply mul_le_mul_of_nonneg_right _ s.1 <;> dsimp only [ε₀] at * <;>
      linarith only [p2.2.2,(vals 0 2).1,(vals 1 2).1,(vals 3 2).1,(vals 2 2).2,start.2.2,p1.2.2,p3.2.2]
end Reset
end LogisticUniformCollision

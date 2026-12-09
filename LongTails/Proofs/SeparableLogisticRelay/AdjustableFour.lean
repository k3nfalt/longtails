import LongTails.Proofs.SeparableLogisticRelay.AdjustableResetSigns
import LongTails.Proofs.SeparableLogisticRelay.AdjustableRecovery
namespace LogisticUniformCollision
namespace AdjustableReset
open Reset Replay
structure Return (B:ℝ) (f:Frame) (w:State) (ν:ℝ) : Prop where
  first₁: left B f (orbit B f w 1) ν
  middle: right B f (orbit B f w 2) ν
  first₃: left B f (orbit B f w 3) ν
  balance: |(orbit B f w 4).lam-(w.lam+1-weights B f w 1-f.θ)|≤12*Reset.ε₀
  energy: let v:=orbit B f w 4
          |(v.E+f.δ*v.lam)-(w.E+f.δ*w.lam)+(f.k-5/4)*f.δ|≤16*ν*f.δ
  height: (orbit B f w 4).h-w.h∈Set.Icc (0:ℝ) (2*f.s)
lemma four {B ν:ℝ} {f:Frame} {w:State} (C:Coeff f) (b:0≤B) (no:Real.exp (-B/1000)≤ν)
    (kr:f.k∈Set.Icc (5/4:ℝ) (13/10)) (th:f.θ=3/4) (nu:ν≤Reset.ε₀)
    (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (s:f.s∈Set.Icc (0:ℝ) f.δ)
    (E:w.E∈Set.Icc (-1/1000:ℝ) (1/1000)) (h:w.h∈Set.Icc (0:ℝ) (3/10))
    (init:w.lam∈Set.Icc (-1/1000:ℝ) (1/1000))
    (start:weights B f w 0≤ν ∧ weights B f w 1∈Set.Icc (18/100:ℝ) (32/100) ∧ weights B f w 2≤ν):
    Return B f w ν :=by
  have θ:f.θ∈Set.Icc (74/100:ℝ) (3/4):=by rw [th];norm_num
  have pos:0≤ν:=(Real.exp_pos _).le.trans no
  have lf {p:State} (t:left B f p ν):First B f p:=⟨(sub_le_sub_left nu _).trans t.1,t.2.1.trans nu,t.2.2.trans nu⟩
  have rt {p:State} (t:right B f p ν):Full B f p:=⟨t.1.trans nu,(sub_le_sub_left nu _).trans t.2.1,(sub_le_sub_left nu _).trans t.2.2⟩
  let u:=orbit B f w
  let z:=fun i=>weights B f (u i)
  have vals (i:ℕ) (j:Fin 3):z i j∈Set.Icc (0:ℝ) 1:=probabilities B f (u i) j
  have st (i:ℕ):(u (i+1)).lam=(u i).lam+z i 0-z i 1-f.θ*z i 2 ∧
      (u (i+1)).E=(u i).E+f.δ*(z i 1-f.k*z i 2) ∧ (u (i+1)).h=(u i).h+f.s*z i 2:=by
    exact raw_step B f w i
  have bd (i:ℕ) (ht:i≤4):(u i).E∈Set.Icc (-(1/100):ℝ) (1/100) ∧ (u i).h∈Set.Icc (0:ℝ) (31/100):=by
    have m:=motion B f w i ⟨by linarith only [kr.1],by linarith only [kr.2]⟩ δ.1 s.1
    have ii:(i:ℝ)≤4:=by exact_mod_cast ht
    have a:=mul_le_mul ii δ.2 δ.1 (by norm_num:(0:ℝ)≤4)
    have z:=mul_le_mul ii (s.2.trans δ.2) s.1 (by norm_num:(0:ℝ)≤4)
    exact ⟨⟨by nlinarith only [m.1,E.1,a],by linarith only [m.2.1,E.2,a]⟩,
      ⟨h.1.trans m.2.2.1,by linarith only [m.2.2.2,h.2,z]⟩⟩
  change z 0 0≤ν ∧ z 0 1∈Set.Icc _ _ ∧ z 0 2≤ν at start
  have z0:=mul_nonneg (by linarith only [θ.1]:0≤f.θ) (vals 0 2).1
  have z1:=mul_le_mul (show f.θ≤1 by linarith only [θ.2]) start.2.2 (vals 0 2).1 zero_le_one
  have a:|(u 1).lam-(w.lam-z 0 1)|≤2*ε₀:=by
    have p:(u 1).lam=w.lam+z 0 0-z 0 1-f.θ*z 0 2:=(st 0).1
    rw [abs_le];dsimp only [ε₀] at *;constructor <;> nlinarith only [z0,z1,(vals 0 0).1,start.1,p,nu]
  have a0:=abs_le.mp a
  have p1:=(shifted C b no (bd 1 (by decide)).1 (bd 1 (by decide)).2).1
    (by dsimp only [ε₀] at a0;linarith only [a0.2,start.2.1.1,init.2])
  have l1:|(u 2).lam-(u 1).lam-1|≤3*ε₀:=by simpa only [u,orbit,show 2=1+1 by decide,Function.iterate_succ_apply'] using lam_one θ (lf p1)
  have l10:=abs_le.mp l1
  have p2:=(shifted C b no (bd 2 (by decide)).1 (bd 2 (by decide)).2).2
    (by dsimp only [ε₀] at a0 l10;linarith only [a0.1,start.2.1.2,init.1,l10.1])
  have l2:|(u 3).lam-(u 2).lam+1+f.θ|≤3*ε₀:=by simpa only [u,orbit,show 3=2+1 by decide,Function.iterate_succ_apply'] using lam_full θ (rt p2)
  have l20:=abs_le.mp l2
  have p3:=(shifted C b no (bd 3 (by decide)).1 (bd 3 (by decide)).2).1
    (by dsimp only [ε₀] at a0 l10 l20;linarith only [a0.2,start.2.1.1,init.2,l10.2,l20.2,θ.1])
  have l3:|(u 4).lam-(u 3).lam-1|≤3*ε₀:=by simpa only [u,orbit,show 4=3+1 by decide,Function.iterate_succ_apply'] using lam_one θ (lf p3)
  have l30:=abs_le.mp l3
  change 1-ν≤z 1 0 ∧ z 1 1≤ν ∧ z 1 2≤ν at p1
  change z 2 0≤ν ∧ 1-ν≤z 2 1 ∧ 1-ν≤z 2 2 at p2
  change 1-ν≤z 3 0 ∧ z 3 1≤ν ∧ z 3 2≤ν at p3
  have sum₁:|(∑i:Fin 4,weights B f (orbit B f w i) 0)-2|≤4*ν:=by
    rw [Fin.sum_univ_four,abs_le]
    change _≤z 0 0+z 1 0+z 2 0+z 3 0-2 ∧ z 0 0+z 1 0+z 2 0+z 3 0-2≤4*ν
    constructor <;> linarith only [start.1,p1.1,p2.1,p3.1,(vals 0 0).1,(vals 1 0).2,(vals 2 0).1,(vals 3 0).2,pos]
  have sum₃:|(∑i:Fin 4,weights B f (orbit B f w i) 2)-1|≤4*ν:=by
    rw [Fin.sum_univ_four,abs_le]
    change _≤z 0 2+z 1 2+z 2 2+z 3 2-1 ∧ z 0 2+z 1 2+z 2 2+z 3 2-1≤4*ν
    constructor <;> linarith only [start.2.2,p1.2.2,p2.2.2,p3.2.2,(vals 0 2).1,(vals 1 2).1,(vals 2 2).2,(vals 3 2).1,pos]
  have energy:=recovered (by rw [th];ring : f.k+f.θ=2+(f.k-5/4)) δ.1
    (show f.k-5/4∈Set.Icc (0:ℝ) 1 from ⟨by linarith only [kr.1],by linarith only [kr.2]⟩) (show 0≤4*ν by positivity) sum₁ sum₃
  refine ⟨p1,p2,p3,?_,?_,?_⟩
  · change |(u 4).lam-(w.lam+1-z 0 1-f.θ)|≤12*ε₀
    rw [abs_le];constructor <;> linarith only [a0.1,a0.2,l10.1,l10.2,l20.1,l20.2,l30.1,l30.2,show 0≤ε₀ by norm_num [ε₀]]
  · convert energy using 1; ring
  · have hs (i:ℕ):=(st i).2.2
    have eq:(u 4).h-w.h=f.s*(z 0 2+z 1 2+z 2 2+z 3 2):=by change (u 4).h-(u 0).h=_;linarith only [hs 0,hs 1,hs 2,hs 3]
    rw [Set.mem_Icc,eq]
    have off:z 0 2+z 1 2+z 2 2+z 3 2≤2:=by dsimp only [ε₀] at nu;linarith only [start.2.2,p1.2.2,p3.2.2,(vals 2 2).2,nu]
    exact ⟨by positivity [s.1,(vals 0 2).1,(vals 1 2).1,(vals 2 2).1,(vals 3 2).1],by simpa only [mul_comm f.s 2] using mul_le_mul_of_nonneg_left off s.1⟩
end AdjustableReset
end LogisticUniformCollision

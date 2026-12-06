import LongTails.Proofs.SeparableLogisticNestedPair.PhysicalPivots
import LongTails.Proofs.SeparableLogisticNestedPair.LaunchContraction

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting
variable {Q : ℝ}
open SeparableLogisticMixedPivots (lower)
open SeparableLogisticMixedBurn (Good terminal)
open SeparableLogisticMixedBurnScores (pos)
open Startup (integerState)
open ModularRead (excess)
noncomputable section
variable {K P burn : ℕ} {τ δ r c B : ℝ} {N : ℤ} {x : Controls K P τ c Q}

lemma Aligned.raw_burn (D : Aligned x δ r B N burn) {j : ℕ} (hj : j<burn) (i : Fin 5) :
    let w:=physical δ r N c x
    let z:=readout δ r N c x (w.coefficients N burn (j+1)) i
    let h:=(ModularRead.stepWeights N (excess N j) (integerState N j) i)
    if h=1 then z≤ -(w.b/(32*(ModularRead.M N:ℝ))) else w.b/(32*(ModularRead.M N:ℝ))≤z := by
  let w:=physical δ r N c x
  let f:=projected δ r x
  let X:=integerState N j
  let e:=excess N j
  let v:=slope N x
  let y:=launch x true
  let z:=launch x false
  let a:=FiveGram.burnWeights X e
  let Y:=FiveGram.meanRaw w.Kx v (helper N x) a
  let F:=FiveGram.fastRaw w.Kx w.h a
  have hn : 100≤N:=by linarith only [D.integers]
  have hn' : 0<(N:ℝ):=by exact_mod_cast (show (0:ℤ)<N by omega)
  have sg:=D.live j hj
  have ch:=ModularRead.chart hn D.odd D.live hj
  let m:ℝ:=ModularRead.M N
  have mp:0<m:=by dsimp only [m];exact_mod_cast (ModularRead.factorBounds hn).1
  have m1:1≤m:=by dsimp only [m];exact_mod_cast (show 1≤ModularRead.M N from (ModularRead.factorBounds hn).1)
  have W:=tuned D.S x
  have PC:=physicalPrice D.S.core D.S.size D.S.separated D.S.time.noise.le x
  have V:=source D.S.size x
  have kt0 : w.Kx≤δ/200:=PC.2.1
  have kt : w.Kx≤1/100000:=by linarith only [kt0,D.S.core.tiny]
  have bs : w.b≤1/1000:=by linarith only [W.bk,W.ku]
  have range:=ModularRead.burnRange hn sg.1 ch.2.1 ch.2.2 (launch_range x true) (launch_range x false) W.kp W.ku
  change |Y|≤16*w.Kx ∧ |F|≤1 at range
  have signs:=SeparableLogisticShiftedScores.signs D.cert sg.1 sg.2
  let d:=δ*((1-δ)^2)^P/12
  have dp : 32*w.b≤d:=by dsimp only [d];rw [mul_comm δ];have slope : 20*w.b≤τ := (slope_room D.S x).1;linarith only [slope,D.S.time.floor,W.bp]
  have dp2 : 32*w.Kx*v≤d:=by rw [mul_assoc];exact dp
  have ou (s:ℝ):=FiveGram.outerSign (s:=s) W.kp.le V.2.2.1.le (V.2.2.2.1.trans (by norm_num)) W.ku range.1 dp2
    (by linarith only [dp,W.bp])
  have ci:=FiveGram.oldCore f X e
  have eq:=burn_counts w N burn (fun j hj=>(D.live j hj).1) j hj.le
  change w.coefficients N burn (j+1)=a at eq
  dsimp only
  change (if ModularRead.stepWeights N e X i=1 then readout δ r N c x (w.coefficients N burn (j+1)) i≤ -(w.b/(32*(ModularRead.M N:ℝ)))
    else w.b/(32*(ModularRead.M N:ℝ))≤readout δ r N c x (w.coefficients N burn (j+1)) i)
  rw [eq]
  have e0 : FiveGram.score f w.Kx v (helper N x) w.h a 0=(1-w.Kx*v^2)*(pos f X).x-v*Y := by
    rw [FiveGram.score,ci.1];change _+ -(v)*Y+0/(1-w.Kx)*F=_;ring
  have e1 : FiveGram.score f w.Kx v (helper N x) w.h a 1=(1-w.Kx*v^2)*f.score₂ (pos f X)-v*Y := by
    rw [FiveGram.score,ci.2.1];change _+ -(v)*Y+0/(1-w.Kx)*F=_;ring
  have e2 : FiveGram.score f w.Kx v (helper N x) w.h a 2=(1-w.Kx*v^2)*f.score₃ (pos f X)+helper N x*Y+w.h/(1-w.Kx)*F := by
    rw [FiveGram.score,ci.2.2];rfl
  have hr := FiveGram.robust W.kp.le kt (by rw [abs_of_pos V.2.2.1];exact V.2.2.2.1)
    (show |helper N x|≤2 from abs_le.mpr (by dsimp only [helper];constructor <;> linarith only [V.2.2.1,V.2.2.2.1]))
    (W.hb.trans (by linarith only [W.bk,W.bp])) range.1 range.2 e2
  have hh:=FiveGram.helperBurn D.cert sg.1
  have ne:ModularRead.value N e X≠0:=ch.1
  have mcap:(100:ℝ)*m≤N:=by
    have b:=(BurnScale.bounds D.S.size).2.2.2
    change m≤(N:ℝ)/100 at b
    linarith only [b]
  have norm:=LaunchContraction.feedback burn (B:=B) D.S x D.S.depth (by positivity : 0<3*m)
    (by linarith only [mcap,mp] : 8*(3*m)≤N)
  have cy:feedback δ r c B N burn x (.inl 3)=y:=D.launch_eq 3
  have cz:feedback δ r c B N burn x (.inl 4)=z:=D.launch_eq 4
  rw [cy,cz] at norm
  have elu:1/(100*(3*m))≤1/(256*m):=one_div_le_one_div_of_le (by positivity) (by linarith only [mp])
  have bound (a:ℝ) (low:a≤1/(100*(3*m))):w.b*a≤w.b/(256*m):=by
    rw [←mul_one_div];exact mul_le_mul_of_nonneg_left (low.trans elu) W.bp.le
  have ycap:=bound y norm.1
  have zcap:=bound z norm.2
  have rb := ModularRead.calibratedBias hn (launch_range x true).1 (launch_range x false).1 w.Kx
  change ModularRead.bias N w.Kx (w.b*y) (w.b*z)=w.b at rb
  have rb' : ModularRead.bias N w.Kx (w.b*z) (w.b*y)=w.b:=by simpa only [ModularRead.bias,add_comm (w.b*y) (w.b*z)] using rb
  have saf (y' z' : ℝ) (fy:0≤y') (fz:0≤z') (uy:w.b*y'≤w.b/(256*m)) (uz:w.b*z'≤w.b/(256*m))
      (cal:ModularRead.bias N w.Kx (w.b*y') (w.b*z')=w.b) := by
    have hf:=ModularRead.safe hn sg.1 ch.2.2 (mul_nonneg W.bp.le fy) (mul_nonneg W.bp.le fz) (cal.symm ▸ W.bp)
      (cal.symm ▸ uy) (cal.symm ▸ uz)
    rw [cal] at hf
    exact hf
  have A:=saf y z (launch_range x true).1 (launch_range x false).1 ycap zcap rb
  have A':=saf z y (launch_range x false).1 (launch_range x true).1 zcap ycap rb'
  have gross:w.b/(32*m)≤w.b/32:=div_le_div_of_nonneg_left W.bp.le (by norm_num) (by linarith only [m1])
  have pair:=ModularRead.rowPair (K:=w.Kx) hn (launch_range x true).1 (launch_range x false).1 X e
  change Y+F=_ ∧ Y-F=_ at pair
  have hidden (b:Bool) : FiveGram.score f w.Kx v (helper N x) w.h a (if b then 3 else 4)=
      if b then Y+F else Y-F := by
    rw [physical_hidden w f v (helper N x) rfl rfl (W.ku.trans_lt (by norm_num)),w.hidden_physical v (helper N x) rfl rfl]
  change (if ModularRead.stepWeights N e X i=1 then FiveGram.score f w.Kx v (helper N x) w.h a i≤ -(w.b/(32*(ModularRead.M N:ℝ)))
    else w.b/(32*(ModularRead.M N:ℝ))≤FiveGram.score f w.Kx v (helper N x) w.h a i)
  have sign0:=signs.1
  have sign1:=signs.2.1
  change (if X.t=1 then d≤(pos f X).x else (pos f X).x≤ -d) at sign0
  change (if X.t=1 ∨ X.t= -1 ∧ SeparableLogisticShiftedBurn.index N X<0 then f.score₂ (pos f X)≤ -d else d≤f.score₂ (pos f X)) at sign1
  by_cases a0:i=0
  · subst i
    rw [e0]
    by_cases t:X.t=1 <;> simp [ModularRead.stepWeights,t] at sign0 ⊢
    · linarith only [(ou _).1 sign0,dp,W.bp,gross]
    · linarith only [(ou _).2 sign0,dp,W.bp,gross]
  by_cases a1:i=1
  · subst i
    rw [e1]
    by_cases t:X.t=1 ∨ X.t= -1 ∧ SeparableLogisticShiftedBurn.index N X<0 <;> simp [ModularRead.stepWeights,t] at sign1 ⊢
    · linarith only [(ou _).2 sign1,dp,W.bp,gross]
    · linarith only [(ou _).1 sign1,dp,W.bp,gross]
  by_cases a2:i=2
  · subst i
    by_cases t:X.t=1 <;> simp [ModularRead.stepWeights,t]
    · linarith only [hr.1 (hh.1 t),bs,gross]
    · have tr:X.t≤ -1:=by have vals:=sg.1.1;change X.t= -3 ∨ X.t= -1 ∨ X.t=1 at vals;omega
      linarith only [hr.2 (hh.2 tr),bs,gross]
  by_cases a3:i=3
  · subst i
    rw [show FiveGram.score f w.Kx v (helper N x) w.h a 3=Y+F from hidden true,pair.1]
    by_cases k:ModularRead.value N e X<0 <;> simp [ModularRead.stepWeights,k]
    · exact A.1 k
    · exact A.2 (lt_of_le_of_ne (le_of_not_gt k) ne.symm)
  have a4:i=4:=by omega
  subst i
  rw [show FiveGram.score f w.Kx v (helper N x) w.h a 4=Y-F from hidden false,pair.2]
  by_cases k:ModularRead.value N e X<0 <;> simp [ModularRead.stepWeights,k]
  · exact A'.1 k
  · exact A'.2 (lt_of_le_of_ne (le_of_not_gt k) ne.symm)


lemma Prepared.raw_burn (D : Prepared x δ r B N burn) {j : ℕ} (hj : j<burn) (i : Fin 5) :
    let w:=physical δ r N c x
    let z:=readout δ r N c x (w.coefficients N burn (j+1)) i
    let h:=(ModularRead.stepWeights N (excess N j) (integerState N j) i)
    if h=1 then z≤ -(w.b/(32*(ModularRead.M N:ℝ))) else w.b/(32*(ModularRead.M N:ℝ))≤z := D.aligned.raw_burn hj i

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting

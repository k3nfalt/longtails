import LongTails.Proofs.SeparableLogisticIsotonic.CutGeometry

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutIteration

open LogisticRenewal.Thermal CutGeometry CutRecurse CutTree CutLiquid

lemma iterate (k J:ℕ) {C c D f g s u:ℝ}
    (cp:1≤c) (cap:c+5*k≤C) (fmin:(2:ℝ)^k*f≤c) (fp:26+2*(D+12*k)≤f) (dp:0≤D)
    (gp:8≤g) (sp:0≤s) (up:0<u) (ut:u≤1/16) (leaf:4*(g+s)*(1+1/u)^2≤f)
    (gr:12*C≤Real.exp (g/8)) (amp:64*C≤Real.exp (g/2)) (ang:(C+5)^2≤Real.exp g)
    (fit:C*Real.exp (g+s*2^k)<(2:ℝ)^(J+1)) :
    let A:=Real.exp (g+s*2^k)
    let B:=2*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2
    W A c≤(4*C*Real.exp (2*(g+s)*u)*(8*B)^k)*W (Real.exp (2*g*k)*A) (c-D) := by
  let H:=C+5
  let B:=2*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2
  let t (i:ℕ):=g+s*2^i
  let x (i:ℕ):=Real.exp (t i)
  let m (i:ℕ):=Real.exp (2*g*i)
  let R0:=4*C*Real.exp (2*(g+s)*u)
  let R (i:ℕ):=R0*(8*B)^i
  have C1:1≤C:=by linarith only [cp,cap,Nat.cast_nonneg (α:=ℝ) k]
  have h1:1≤H:=by dsimp [H];linarith only [C1]
  have f1:1≤f:=by linarith only [fp,dp,Nat.cast_nonneg (α:=ℝ) k]
  have g0:0≤g:=by linarith
  have B1:1≤B:=by
    dsimp only [B]
    have a:=Nat.cast_nonneg (α:=ℝ) ⌈C⌉₊
    have b:=Nat.cast_nonneg (α:=ℝ) J
    nlinarith only [a,b,sq_nonneg (J:ℝ),mul_nonneg a (sq_nonneg ((J:ℝ)+2))]
  have t0(i:ℕ):g≤t i:=by dsimp [t];exact le_add_of_nonneg_right (by positivity)
  have x1(i:ℕ):1≤x i:=Real.one_le_exp (g0.trans (t0 i))
  have m1(i:ℕ):1≤m i:=Real.one_le_exp (by positivity)
  have R1:1≤R0:=by
    dsimp only [R0]
    have one:1≤Real.exp (2*(g+s)*u):=Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le (by linarith only [C1]) one
  have r1(i:ℕ):1≤R i:=one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ (by linarith only [B1]))
  have tn(i:ℕ):t (i+1)=2*t i-g:=by dsimp [t];rw [pow_succ];ring
  have xm(i:ℕ)(h:i≤k):x i≤x k:=by dsimp [x,t];apply Real.exp_le_exp.mpr;gcongr; norm_num
  have eq0:t 0=g+s:=by simp [t]
  have step:=recursion (H:=H) (C:=C) (E:=1) (D:=D) k J x m R (fun i _=>x1 i) (fun i _=>m1 i)
    (fun i _=>r1 i) f1 dp fp (by rfl) (show 2*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤B by rfl)
    (zero_le_one.trans B1)
  have ini:∀v:ℝ,f≤v→v≤C→W (x 0) v≤R 0*W (m 0*x 0) (v-(D+12*k)):=by
    intro v v1 v2
    have vc:0≤v:=(zero_le_one.trans f1).trans v1
    have cc:=Balance.cap (A:=x 0) (C:=v) (mul_nonneg (Real.exp_pos _).le vc)
    have floor0:2*(g+s)*(1+1/u)^2≤v-(D+12*k):=by linarith only [leaf,fp,v1]
    have ri:=liquid (by linarith only [gp,sp]) up ut floor0
    change W (x 0) v ≤ _
    have q:W (x 0) v≤C*x 0:=by dsimp only [W];rw [mul_comm C];exact cc.trans (mul_le_mul_of_nonneg_left v2 (Real.exp_pos _).le)
    apply q.trans
    simp only [x,eq0,R,m,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul,pow_zero,mul_one,R0]
    calc
      _ ≤ C*(4*Real.exp (2*(g+s)*u)*W (Real.exp (g+s)) (v-(D+12*k))):=mul_le_mul_of_nonneg_left ri (zero_le_one.trans C1)
      _ = _:=by ring
  specialize step ini
  have level:∀i<k,let a:=x (i+1);let b:=Real.sqrt a;
      max a (C*b)<(2:ℝ)^(J+1) ∧ 64*C*a/b≤x i ∧ 6*C*b≤x i ∧
      H^2*m i*(x i)^2≤m (i+1)*a ∧ 4*B*R i+1≤R (i+1):=by
    intro i ik
    dsimp only
    have xp:=Real.exp_pos (t (i+1)/2)
    have b:Real.sqrt (x (i+1))=Real.exp (t (i+1)/2):=(Real.exp_half _).symm
    rw [b]
    have sj:x (i+1)/Real.exp (t (i+1)/2)=Real.exp (t (i+1)/2):=by
      dsimp only [x];rw [←Real.exp_sub];congr 1;ring
    have ab:64*C*Real.exp (t (i+1)/2)≤x i:=by
      calc
        _ ≤ Real.exp (g/2)*Real.exp (t (i+1)/2):=by gcongr
        _ = _:=by rw [←Real.exp_add,tn];dsimp only [x];congr 1;ring
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply lt_of_le_of_lt _ fit
      apply max_le
      · exact (xm _ ik).trans (by nlinarith only [mul_le_mul_of_nonneg_right C1 (Real.exp_pos (t k)).le] )
      · apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans C1)
        apply le_trans _ (xm _ ik)
        apply Real.exp_le_exp.mpr;change t (i+1)/2 ≤ t (i+1);linarith only [gp,t0 (i+1)]
    · rw [mul_div_assoc,sj];exact ab
    · apply le_trans _ ab;gcongr;linarith only [C1]
    · calc
        _ ≤ Real.exp g*m i*(x i)^2:=by gcongr
        _ = _:=by
          dsimp only [x,m]
          rw [sq,←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_add,tn,Nat.cast_add_one];congr 1;ring
    · dsimp only [R];rw [pow_succ]
      have prod:=one_le_mul_of_one_le_of_one_le B1 (r1 i)
      dsimp only [R] at prod
      nlinarith only [prod]
  specialize step level
  have fall:∀i<k,∀v:ℝ,2^(i+1)*f≤v→v+5*((i+1:ℕ):ℝ)≤C→
      let a:=x (i+1);let b:=Real.sqrt a;let d:=D+12*((k-(i+1):ℕ):ℝ)
      v*a/b+v*b+Real.sqrt ((v*a/b)*(v*a))≤1*W (H^2*m i*(x i)^2) (v-d):=by
    intro i ik v pay ceil
    dsimp only
    rw [one_mul]
    let d:=D+12*((k-(i+1):ℕ):ℝ)
    have sub:((k-(i+1):ℕ):ℝ)≤k:=Nat.cast_le.mpr (Nat.sub_le ..)
    have dd:2*d≤f:=by dsimp only [d];linarith only [sub,fp]
    have less:=room g0 leaf pay (zero_le_one.trans f1) dd
    have vv:f≤v:=(by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=i+1) (by norm_num : (1:ℝ)≤2)) (zero_le_one.trans f1):f≤_).trans pay
    have v0:0≤v:=(zero_le_one.trans f1).trans vv
    have vC:v≤C:=by linarith only [ceil,Nat.cast_nonneg (i+1) (α:=ℝ)]
    have rr:=raw (gp.trans (t0 (i+1))) v0 vC (gr.trans (Real.exp_le_exp.mpr (by linarith only [t0 (i+1)]))) up ut less
    apply rr.trans
    apply mono (Real.exp_pos _) _ (by linarith only [f1,vv,dd]) le_rfl
    have small:x (i+1)≤(x i)^2:=by
      dsimp only [x];rw [sq,←Real.exp_add,tn,Real.exp_le_exp];linarith only [g0]
    apply small.trans
    have one:1≤H^2*m i:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (m1 i)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one (sq_nonneg (x i))
  have res:=step fall k le_rfl c fmin cap
  simpa only [Nat.sub_self,Nat.cast_zero,mul_zero,add_zero] using res

end LongTails.Proofs.SeparableLogisticIsotonic.CutIteration

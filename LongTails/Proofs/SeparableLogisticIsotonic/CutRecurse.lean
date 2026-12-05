import LongTails.Proofs.SeparableLogisticIsotonic.CutTree

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutRecurse

open LogisticRenewal.Thermal CutTree CutSplit

lemma recursion (k J:ℕ) (x m R:ℕ→ℝ) {C f D E B H:ℝ}
    (z1:∀i≤k,1≤x i) (m1:∀i≤k,1≤m i) (r1:∀i≤k,1≤R i) (f1:1≤f)
    (dp:0≤D) (fp:26+2*(D+12*k)≤f) (cap:C+5≤H)
    (P:2*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤B) (bp:0≤B)
    (initial:∀c:ℝ,f≤c → c≤C → W (x 0) c≤R 0*W (m 0*x 0) (c-(D+12*k)))
    (level:∀i<k, let a:=x (i+1); let b:=Real.sqrt a;
      max a (C*b)<(2:ℝ)^(J+1) ∧ 64*C*a/b≤x i ∧ 6*C*b≤x i ∧
      H^2*m i*(x i)^2≤m (i+1)*a ∧ 4*B*R i+E≤R (i+1))
    (fallback:∀i<k,∀c:ℝ,2^(i+1)*f≤c → c+5*((i+1:ℕ):ℝ)≤C →
      let a:=x (i+1); let b:=Real.sqrt a; let d:=D+12*((k-(i+1):ℕ):ℝ)
      c*a/b+c*b+Real.sqrt ((c*a/b)*(c*a))≤E*W (H^2*m i*(x i)^2) (c-d)) :
    ∀i≤k,∀c:ℝ,2^i*f≤c → c+5*(i:ℝ)≤C →
      W (x i) c≤R i*W (m i*x i) (c-(D+12*((k-i:ℕ):ℝ))) := by
  intro i
  induction i with
  | zero=>
    intro _ c le hi
    simp only [pow_zero,one_mul] at le
    simp only [Nat.cast_zero,mul_zero,add_zero] at hi
    simpa only [Nat.sub_zero] using initial c le hi
  | succ i ih=>
    intro ik c cfloor top
    have ii:i<k:=ik
    let a:=x (i+1)
    let b:=Real.sqrt a
    let d:=D+12*((k-(i+1):ℕ):ℝ)
    have dn:0≤d:=by dsimp only [d];positivity
    have h1:1≤H:=by
      have cmin:f≤c:=(by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=i+1) (by norm_num : (1:ℝ)≤2)) (zero_le_one.trans f1):f≤2^(i+1)*f).trans cfloor
      have pos:0≤((i+1:ℕ):ℝ):=Nat.cast_nonneg _
      linarith only [cmin,f1,top,pos,cap]
    have cmax:c≤C:=by linarith only [top,Nat.cast_nonneg (i+1) (α:=ℝ)]
    have fl:f≤c:=(by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=i+1) (by norm_num : (1:ℝ)≤2)) (zero_le_one.trans f1):f≤2^(i+1)*f).trans cfloor
    have c1:=f1.trans fl
    have a1:1≤a:=z1 _ ik
    have b1:1≤b:=by dsimp only [b];simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt a1
    have ba:b≤a:=by
      have eq:=Real.sq_sqrt (zero_le_one.trans a1)
      change b^2=a at eq
      nlinarith only [eq,b1,mul_nonneg (sub_nonneg.mpr b1) (zero_le_one.trans b1)]
    obtain ⟨ar,store0,store1,charge,add⟩:=level i ii
    have bp':0<b:=zero_lt_one.trans_le b1
    have fit:max a (c*b)<(2:ℝ)^(J+1):=(max_le_max_left a (mul_le_mul_of_nonneg_right cmax bp'.le)).trans_lt ar
    obtain ⟨q,qn,qmax,upper⟩:=split b1 ba c1 fit
    have lc:0≤q+5:=by linarith
    have rc:0≤c-q+4:=by linarith
    have lod:(64*c*a/b)≤x i:=le_trans (by gcongr) store0
    have hid:6*c*b≤x i:=le_trans (by gcongr) store1
    have s1:=mono (show 0<64*c*a/b by positivity) lod lc le_rfl
    have s2:=mono (show 0<6*c*b by positivity) hid rc le_rfl
    have bins:2*((⌈c⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤B:=by
      apply le_trans _ P;gcongr
    let raw:=c*a/b+c*b+Real.sqrt ((c*a/b)*(c*a))
    have split':W a c≤B*(W (x i) (q+5)+1)*(W (x i) (c-q+4)+1)+raw:=by
      change _≤B*(W (x i) (q+5)+1)*(W (x i) (c-q+4)+1)+(c*a/b+c*b+Real.sqrt ((c*a/b)*(c*a)))
      rw [show B*(W (x i) (q+5)+1)*(W (x i) (c-q+4)+1)+(c*a/b+c*b+Real.sqrt ((c*a/b)*(c*a)))=B*(W (x i) (q+5)+1)*(W (x i) (c-q+4)+1)+c*a/b+c*b+Real.sqrt ((c*a/b)*(c*a)) by ring]
      apply upper.trans;dsimp [W] at s1 s2 ⊢;gcongr
    have depths:26+2*d≤c:=by
      have dk:(↑(k-(i+1):ℕ):ℝ)≤k:=(Nat.cast_le (α:=ℝ)).mpr (Nat.sub_le ..)
      dsimp only [d];linarith only [fp,fl,dk]
    have nx:d+12=D+12*((k-i:ℕ):ℝ):=by
      have a:k-i=(k-(i+1))+1:=by omega
      rw [a,Nat.cast_add_one];dsimp [d];ring
    have replaces (u:ℝ) (u1:c/2≤u) (u2:u≤c+5):W (x i) u≤R i*W (m i*x i) (u-(d+12)):=by
      rw [nx]
      apply ih (Nat.le_of_lt ii) u
      · rw [pow_succ] at cfloor;nlinarith only [cfloor,u1]
      · rw [Nat.cast_add_one] at top;linarith only [u2,top]
    have late:=fallback i ii c cfloor top
    have get:=two_children (x:=x i) (a:=a) (c:=c) (C:=E) (P:=q)
      (z1 _ ii.le) qn qmax (by linarith only [cmax,cap]) bp (m1 _ ii.le) (r1 _ ii.le) depths dn split' replaces late
    apply get.trans
    apply mul_le_mul add _ (Nat.cast_nonneg _) (zero_le_one.trans (r1 _ ik))
    have xp:=zero_lt_one.trans_le (z1 i ii.le)
    have mp:=zero_lt_one.trans_le (m1 i ii.le)
    have hp:=zero_lt_one.trans_le h1
    exact mono (mul_pos (mul_pos (sq_pos_of_pos hp) mp) (sq_pos_of_pos xp)) charge (by linarith only [depths,dn]) le_rfl

end LongTails.Proofs.SeparableLogisticIsotonic.CutRecurse

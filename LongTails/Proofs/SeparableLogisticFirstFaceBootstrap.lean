import LongTails.Proofs.SeparableLogisticTrajectory

namespace LogisticUniformFaceBootstrap

lemma first {n a D : ℝ} (hn : 14≤n) (ha : 91/100≤a) (dp : 0≤D)
    (low : n*(1-a^2)≤403/100)
    (bill : a^2*D^2≤(n*(1-a^2)+145/100)*D+2+n/100) :
    D≤8+n/500 := by
  by_contra! huge
  have a2 : 8281/10000≤a^2 := by nlinarith [sq_nonneg (a-91/100)]
  have d8 : 8≤D := by linarith
  have q1:=mul_le_mul_of_nonneg_right a2 (sq_nonneg D)
  have q2:=mul_le_mul_of_nonneg_right huge.le dp
  have q3:=mul_le_mul_of_nonneg_right d8 (show 0≤n by linarith)
  nlinarith only [q1,q2,q3,bill,d8,mul_le_mul_of_nonneg_right low dp,hn]

lemma first_support {n a D S W : ℝ} (hn : 14≤n) (ha : 91/100≤a) (au : a≤1)
    (dp : 0≤D) (mass : S=n/2+D) (nw : a*S≤W) (low : n*(1-a^2)≤403/100)
    (du : D≤8+n/500) : S-W≤179/100 ∧ D≤59/100*W := by
  have np : 0≤n := by linarith
  have al : 0≤1-a := by linarith
  have b1 : n*(1-a)≤212/100 := by
    have h:=mul_le_mul_of_nonneg_right (show 191/100≤1+a by linarith) (mul_nonneg np al)
    nlinarith only [h,low]
  constructor
  · have ub := mul_le_mul_of_nonneg_right du al
    rw [mass] at nw ⊢
    linarith only [nw,b1,ub,ha]
  · have ext := mul_le_mul_of_nonneg_right ha (show 0≤S by linarith)
    linarith only [ext,nw,du,hn,mass]

lemma second {n a D : ℝ} (hn : 14≤n) (ha : 91/100≤a) (dp : 0≤D)
    (bill : a^2*D^2≤(1055/100-n*a^2)*D+2+n/100) :
    D≤21/10 ∧ (18≤n → D≤53/100) := by
  have a2 : 8281/10000≤a^2 := by nlinarith [sq_nonneg (a-91/100)]
  have hp : 0≤n := by linarith
  have ap := mul_le_mul_of_nonneg_right a2 (mul_nonneg hp dp)
  have ds := mul_nonneg (sq_nonneg a) (sq_nonneg D)
  have scalar (t : ℝ) (hn' : t≤n) (h : 0≤8281/10000*t-1055/100)
      (u : ℝ) (hu : 0<u) (pos : (8281/10000*t-1055/100)*u ≥ 2+t/100)
      (slope : 1/100≤8281/10000*u) : D≤u := by
    by_contra! no
    have ft : 0<8281/10000*n-1055/100 := by linarith only [hn]
    have inc:=mul_lt_mul_of_pos_right no ft
    have shift:=mul_nonneg (show 0≤n-t by linarith) (show 0≤8281/10000*u-1/100 by linarith)
    nlinarith only [ap,bill,ds,inc,shift,pos]
  exact ⟨scalar 14 hn (by norm_num) (21/10) (by norm_num) (by norm_num) (by norm_num),
    fun h=>scalar 18 h (by norm_num) (53/100) (by norm_num) (by norm_num) (by norm_num)⟩

lemma terminal {n a D S W : ℝ} (hn : 14≤n) (ha : 91/100≤a) (au : a≤1)
    (dp : 0≤D) (mass : S=n/2+D) (nw : a*S≤W) (low : n*(1-a^2)≤403/100)
    (du : D≤21/10) (dsmall : 18≤n → D≤53/100) :
    (n≤17 → S-W≤96/100) ∧ (18≤n → S-W≤112/100 ∧ D≤7/100*W) := by
  have np : 0≤n := by linarith
  have al : 0≤1-a := by linarith
  have b1 : n*(1-a)≤212/100 := by
    have h:=mul_le_mul_of_nonneg_right (show 191/100≤1+a by linarith) (mul_nonneg np al)
    nlinarith only [h,low]
  constructor
  · intro hi
    have z:=mul_le_mul_of_nonneg_right ha (show 0≤S by linarith)
    linarith only [mass,du,z,nw,hi]
  · intro hf
    have ds:=dsmall hf
    have ub:=mul_le_mul_of_nonneg_right ds al
    have z:=mul_le_mul_of_nonneg_right ha (show 0≤S by linarith)
    have wl := z.trans nw
    rw [mass] at nw wl ⊢
    constructor
    · linarith only [nw,b1,ub,ha]
    · linarith only [wl,hf,ds,dp]

lemma small {n a D S W : ℝ} (hn : n≤13) (np : 0<n) (ha : 912/1000≤a) (dp : 0≤D)
    (mass : S=n/2+D) (nw : a*S≤W) (wb : W^2≤n^2/4+n*D+S^2/10000) :
    S-W≤98/100 := by
  have sp : 0<S := by linarith
  have z:=mul_le_mul_of_nonneg_right ha sp.le
  have wz:=mul_self_le_mul_self (by positivity : 0≤912/1000*S) (z.trans nw)
  have ds : D≤412/1000*S := by
    by_contra! no
    have q:=mul_self_lt_mul_self (by positivity : 0≤412/1000*S) no
    nlinarith only [wz,wb,q,congrArg (fun r:ℝ=>r^2) mass,sq_nonneg S]
  linarith only [z,nw,hn,mass,ds]

end LogisticUniformFaceBootstrap

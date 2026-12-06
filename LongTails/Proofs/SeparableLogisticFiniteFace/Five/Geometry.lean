import LongTails.Proofs.SeparableLogisticFiniteFace.Geometry

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma cloudSum (x y z : E) :
    9 - ‖x+y+z‖^2 =
      (1-‖x‖^2)+(1-‖y‖^2)+(1-‖z‖^2)+
      2*((1-⟪x,y⟫)+(1-⟪x,z⟫)+(1-⟪y,z⟫)) := by
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left]
  ring

private lemma ipOne {x y : E} (hx : ‖x‖≤1) (hy : ‖y‖≤1) : ⟪x,y⟫≤1 :=
  (real_inner_le_norm ..).trans (by simpa using mul_le_mul hx hy (norm_nonneg _) (by norm_num : (0:ℝ)≤1))

lemma variance (x y z v:E) (a b c:ℝ) (ha:0≤a) (hb:0≤b) (hc:0≤c)
    (average:(a+b+c) • v=a • x+b • y+c • z) :
    a*(1-‖x‖^2)+b*(1-‖y‖^2)+c*(1-‖z‖^2)≤(a+b+c)*(1-‖v‖^2) := by
  have eq:=congrArg (fun p : E => ⟪p,v⟫) average
  simp only [real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq] at eq
  have px:=mul_nonneg ha (sq_nonneg ‖x-v‖)
  have py:=mul_nonneg hb (sq_nonneg ‖y-v‖)
  have pz:=mul_nonneg hc (sq_nonneg ‖z-v‖)
  rw [norm_sub_sq_real] at px py pz
  linarith only [px,py,pz,eq]

lemma cloudRead (x y z v:E) (a b c:ℝ)
    (hx:‖x‖≤1) (hy:‖y‖≤1) (hz:‖z‖≤1)
    (ha:0≤a) (hb:0≤b) (hc:0≤c) (au:a≤1) (bu:b≤1) (cu:c≤1)
    (average:(a+b+c) • v=a • x+b • y+c • z) :
    (a+b+c)*(1+‖v‖^2-2*⟪v,x⟫)≤9-‖x+y+z‖^2 := by
  have eq:=congrArg (fun p : E => ⟪p,x⟫) average
  simp only [real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq] at eq
  rw [real_inner_comm x y,real_inner_comm x z] at eq
  have dx:0≤1-‖x‖^2:=sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg x) hx 2)
  have dy:0≤1-‖y‖^2:=sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg y) hy 2)
  have dz:0≤1-‖z‖^2:=sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg z) hz 2)
  have xy:=sub_nonneg.mpr (ipOne hx hy)
  have xz:=sub_nonneg.mpr (ipOne hx hz)
  have yz:=sub_nonneg.mpr (ipOne hy hz)
  rw [cloudSum]
  nlinarith only [variance x y z v a b c ha hb hc average,eq,dy,dz,yz,
    mul_nonneg hb dy,mul_nonneg hc dz,mul_nonneg (sub_nonneg.mpr au) dx,
    mul_nonneg (sub_nonneg.mpr bu) xy,mul_nonneg (sub_nonneg.mpr cu) xz]

lemma cloudMissing (x y z v:E) (a b c:ℝ)
    (hx:‖x‖≤1) (hy:‖y‖≤1) (hz:‖z‖≤1)
    (au:a≤1) (bu:b≤1) (cu:c≤1)
    (average:(a+b+c) • v=a • x+b • y+c • z) :
    (a+b+c)*(3-⟪v,x+y+z⟫)≤9-‖x+y+z‖^2 := by
  have eq:=congrArg (fun p : E => ⟪p,x+y+z⟫) average
  simp only [real_inner_smul_left,inner_add_left] at eq
  have l (p:E) (sz:‖p‖≤1) : 0≤3-⟪p,x+y+z⟫ := by
    simp only [inner_add_right]
    linarith only [ipOne sz hx,ipOne sz hy,ipOne sz hz]
  have iq:‖x+y+z‖^2=⟪x,x+y+z⟫+⟪y,x+y+z⟫+⟪z,x+y+z⟫ := by
    rw [←real_inner_self_eq_norm_sq];simp only [inner_add_left]
  nlinarith only [eq,iq,mul_nonneg (sub_nonneg.mpr au) (l x hx),
    mul_nonneg (sub_nonneg.mpr bu) (l y hy),mul_nonneg (sub_nonneg.mpr cu) (l z hz)]

lemma cloudDense (x y z v:E) (a b c:ℝ)
    (hx:‖x‖≤1) (hy:‖y‖≤1) (hz:‖z‖≤1) (hv:‖v‖≤1)
    (hb:0≤b) (hc:0≤c) (bu:b≤1) (cu:c≤1)
    (average:(a+b+c) • v=a • x+b • y+c • z) :
    (a+b+c)*‖v‖^2-2≤(a+b+c-2)*⟪v,x⟫ := by
  have eq:=congrArg (fun p : E => ⟪v,p⟫) average
  simp only [real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq] at eq
  nlinarith only [eq,mul_nonneg hb (sub_nonneg.mpr (ipOne hv hy)),
    mul_nonneg hc (sub_nonneg.mpr (ipOne hv hz)),
    mul_nonneg (show 0≤2-b-c by linarith only [bu,cu]) (sub_nonneg.mpr (ipOne hv hx))]

end LongTails.Proofs.SeparableLogisticFiniteFace.Five

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma counter (x y : E) (u v:ℝ) (hu:0≤u) (hv:0≤v) (uu:u≤1) (vu:v≤1) :
    ‖u • x+v • y‖^2-2*⟪(1/2:ℝ) • (x+y),u • x+v • y⟫ ≤
      max 0 (-⟪x,y⟫)*(u+v) := by
  rw [norm_add_sq_real,norm_smul,norm_smul]
  simp only [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv]
  rw [real_inner_comm x y]
  have a:=mul_nonneg (mul_nonneg hu (sub_nonneg.mpr uu)) (sq_nonneg ‖x‖)
  have b:=mul_nonneg (mul_nonneg hv (sub_nonneg.mpr vu)) (sq_nonneg ‖y‖)
  have uv:0≤u+v-2*u*v:=by nlinarith only [mul_nonneg hu (sub_nonneg.mpr vu),mul_nonneg hv (sub_nonneg.mpr uu)]
  rcases le_total 0 ⟪x,y⟫ with sign|sign
  · rw [max_eq_left (neg_nonpos.mpr sign)]
    nlinarith only [a,b,mul_nonneg uv sign]
  · rw [max_eq_right (neg_nonneg.mpr sign)]
    nlinarith only [a,b,mul_nonneg (mul_nonneg hu hv) (neg_nonneg.mpr sign)]

lemma bilinear (s t u v k r:ℝ) (hu:0≤u) (hv:0≤v) (uu:u≤1) (vu:v≤1)
    (sc:s≤1) (tc:t≤1) (sa:-k≤s) (ta:-k≤t) (base:-(s+t)≤r) (kr:k≤r) (rp:0≤r) :
    2*(u*s+v*t)-(s+t)≤r+u+v := by
  have h0:=mul_nonneg (mul_nonneg (sub_nonneg.mpr uu) (sub_nonneg.mpr vu)) (show 0≤r+s+t by linarith only [base])
  have h1:=mul_nonneg (mul_nonneg hu (sub_nonneg.mpr vu)) (show 0≤r+1-s+t by linarith only [sc,ta,kr])
  have h2:=mul_nonneg (mul_nonneg hv (sub_nonneg.mpr uu)) (show 0≤r+1+s-t by linarith only [tc,sa,kr])
  have h3:=mul_nonneg (mul_nonneg hu hv) (show 0≤r+2-s-t by linarith only [sc,tc,rp])
  linarith only [h0,h1,h2,h3]

private lemma heavySide {s t u v k r : ℝ} (hs:t≤s) (_sa:-k≤s) (ta:-k≤t) (sum:s+t=-2*r)
    (hu:0≤u) (hv:0≤v) (uu:u≤1) :
    u*s+v*t≤max 0 (k-2*r)+max 0 (-2*r)*max 0 (u+v-1) := by
  have sup:s≤max 0 (k-2*r):= (by linarith only [ta,sum] : s≤k-2*r).trans (le_max_right ..)
  have ts:t≤max 0 (-2*r):=by
    rcases le_total s 0 with neg|pos
    · exact (hs.trans neg).trans (le_max_left ..)
    · exact (by linarith only [pos,sum] :t≤-2*r).trans (le_max_right ..)
  by_cases w:u+v≤1
  · have a:=mul_le_mul_of_nonneg_left sup hu
    have b:=mul_le_mul_of_nonneg_left (hs.trans sup) hv
    have c:=mul_le_mul_of_nonneg_right w (le_max_left 0 (k-2*r))
    rw [max_eq_left (show u+v-1≤0 by linarith only [w])]
    nlinarith only [a,b,c]
  · have a:=mul_nonneg (sub_nonneg.mpr uu) (sub_nonneg.mpr hs)
    have b:=mul_le_mul_of_nonneg_left ts (show 0≤u+v-1 by linarith only [w])
    rw [max_eq_right (show 0≤u+v-1 by linarith only [w])]
    nlinarith only [a,b,sup]

lemma reach {s t u v k r : ℝ} (sc:s≤1) (tc:t≤1) (sa:-k≤s) (ta:-k≤t)
    (sum:s+t=-2*r) (hu:0≤u) (hv:0≤v) (uu:u≤1) (vu:v≤1) :
    u*s+v*t≤min (u+v) (min (max 0 (k-2*r)*(u+v))
      (max 0 (k-2*r)+max 0 (-2*r)*max 0 (u+v-1))) := by
  refine le_min ?_ (le_min ?_ ?_)
  · nlinarith only [mul_le_mul_of_nonneg_left sc hu,mul_le_mul_of_nonneg_left tc hv]
  · have s':s≤max 0 (k-2*r):=(by linarith only [ta,sum]:s≤k-2*r).trans (le_max_right ..)
    have t':t≤max 0 (k-2*r):=(by linarith only [sa,sum]:t≤k-2*r).trans (le_max_right ..)
    nlinarith only [mul_le_mul_of_nonneg_left s' hu,mul_le_mul_of_nonneg_left t' hv]
  · rcases le_total t s with h|h
    · exact heavySide h sa ta sum hu hv uu
    · simpa [add_comm] using heavySide h ta sa (by linarith only [sum]) hv hu vu

end LongTails.Proofs.SeparableLogisticFiniteFace.Five

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def old (x y:E) (w:Fin 5→ℝ) : E := w 0 • x + w 1 • y
def young (i j k:E) (w:Fin 5→ℝ) : E := w 2 • i + w 3 • j + w 4 • k
def co (w:Fin 5→ℝ) : ℝ := w 0+w 1
def ho (w:Fin 5→ℝ) : ℝ := w 2+w 3+w 4
def all (x y i j k:E) (w:Fin 5→ℝ) : E := old x y w+young i j k w

lemma ymNorm (i j k:E) (w:Fin 5→ℝ) (pos:∀n,0≤w n) (sz:‖i‖≤1) (sj:‖j‖≤1) (sk:‖k‖≤1) :
    ‖young i j k w‖≤ho w := by
  have h:=norm_add_le (w 2 • i+w 3 • j) (w 4 • k)
  have f:=norm_add_le (w 2 • i) (w 3 • j)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pos _)] at h f
  unfold young ho
  nlinarith only [h,f,mul_le_mul_of_nonneg_left sz (pos 2),
    mul_le_mul_of_nonneg_left sj (pos 3),mul_le_mul_of_nonneg_left sk (pos 4)]
lemma kineticPrior (x y i j k:E) (w:Fin 5→ℝ) (pos:∀n,0≤w n) (cap:∀n,w n≤1)
    (si:‖i‖≤1) (sj:‖j‖≤1) (sk:‖k‖≤1) (sx:‖x‖≤1) (sy:‖y‖≤1)
    (raw:∀ h∈({i,j,k}:Set E),-(64103/100000:ℝ)≤⟪x,h⟫ ∧ -(64103/100000:ℝ)≤⟪y,h⟫ ∧
      -(⟪x,h⟫+⟪y,h⟫)≤66668/100000) :
    let W:=all x y i j k w
    ‖W‖^2-2*⟪(1/2:ℝ) • (x+y),W⟫≤
       max 0 (-⟪x,y⟫)*co w + (ho w)^2 + (66668/100000:ℝ)*ho w+co w*ho w := by
  classical
  intro W
  have each (h:E) (hh:h∈({i,j,k}:Set E)) (sz:‖h‖≤1) :
      2*(⟪old x y w,h⟫-⟪(1/2:ℝ) • (x+y),h⟫)≤66668/100000+co w := by
    have sc:⟪x,h⟫≤1:=(real_inner_le_norm ..).trans (by simpa using mul_le_mul sx sz (norm_nonneg _) (by norm_num: (0:ℝ)≤1))
    have tc:⟪y,h⟫≤1:=(real_inner_le_norm ..).trans (by simpa using mul_le_mul sy sz (norm_nonneg _) (by norm_num: (0:ℝ)≤1))
    have ⟨p,q,r⟩:=raw h hh
    have f:=bilinear (⟪x,h⟫) (⟪y,h⟫) _ _ (64103/100000) (66668/100000)
      (pos 0) (pos 1) (cap 0) (cap 1) sc tc p q r (by norm_num) (by norm_num)
    dsimp only [old,co];simp only [inner_add_left,real_inner_smul_left];linarith only [f]
  have l:=mul_le_mul_of_nonneg_left (each i (by simp) si) (pos 2)
  have m:=mul_le_mul_of_nonneg_left (each j (by simp) sj) (pos 3)
  have n:=mul_le_mul_of_nonneg_left (each k (by simp) sk) (pos 4)
  have a:=counter x y _ _ (pos 0) (pos 1) (cap 0) (cap 1)
  change ‖old x y w‖^2-2*⟪(1/2:ℝ) • (x+y),old x y w⟫≤max 0 (-⟪x,y⟫)*co w at a
  have d:=pow_le_pow_left₀ (norm_nonneg _) (ymNorm i j k w pos si sj sk) 2
  dsimp only [W,all]
  rw [norm_add_sq_real,inner_add_right]
  simp only [young,inner_add_right,real_inner_smul_right,ho] at d ⊢
  linarith only [a,d,l,m,n]

lemma kineticNow (x y i j k v:E) (w:Fin 5→ℝ) (pos:∀n,0≤w n) (cap:∀n,w n≤1)
    (sx:⟪x,v⟫≤1) (sy:⟪y,v⟫≤1) (xl:-(64103/100000:ℝ)≤⟪x,v⟫) (yl:-(64103/100000:ℝ)≤⟪y,v⟫)
    (avg:young i j k w=ho w • v) (r:ℝ) (rr:r= -⟪(1/2:ℝ) • (x+y),v⟫) :
    let W:=all x y i j k w
    let E:=min (co w) (min (max 0 (64103/100000-2*r)*co w)
      (max 0 (64103/100000-2*r)+max 0 (-2*r)*max 0 (co w-1)))
    ‖W‖^2-2*⟪(1/2:ℝ) • (x+y),W⟫≤max 0 (-⟪x,y⟫)*co w+
      (ho w)^2*‖v‖^2+2*ho w*r+2*ho w*E := by
  intro W e
  have r2:⟪x,v⟫+⟪y,v⟫=-2*r:=by
    rw [rr,real_inner_smul_left,inner_add_left];ring
  have f:=reach sx sy xl yl r2 (pos 0) (pos 1) (cap 0) (cap 1)
  change w 0*⟪x,v⟫+w 1*⟪y,v⟫≤e at f
  have hp:0≤ho w:=by unfold ho;positivity [pos 2,pos 3,pos 4]
  have z:=mul_le_mul_of_nonneg_left f hp
  have a:=counter x y _ _ (pos 0) (pos 1) (cap 0) (cap 1)
  change ‖old x y w‖^2-2*⟪(1/2:ℝ) • (x+y),old x y w⟫≤max 0 (-⟪x,y⟫)*co w at a
  dsimp only [W,all]
  rw [avg,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,inner_add_right,real_inner_smul_right,
    real_inner_smul_right]
  have e0 : ⟪old x y w,v⟫=w 0*⟪x,v⟫+w 1*⟪y,v⟫ := by
    simp only [old,inner_add_left,real_inner_smul_left]
  rw [e0,←neg_eq_iff_eq_neg.mpr rr]
  nlinarith only [a,z]

end LongTails.Proofs.SeparableLogisticFiniteFace.Five

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma normFloor (U x:E) (uc:‖U‖^2≤39/7+1/10^15) {v:ℝ}
    (pv:0≤v) (gain:v≤⟪U,x⟫) : v^2≤(39/7+1/10^15)*‖x‖^2 := by
  have a:=pow_le_pow_left₀ pv (gain.trans (real_inner_le_norm ..)) 2
  rw [mul_pow] at a
  exact a.trans (mul_le_mul_of_nonneg_right uc (sq_nonneg _))

lemma floorZ (U x:E) (uc:‖U‖^2≤39/7+1/10^15) (gain:1≤⟪U,x⟫) :
    (17948/100000:ℝ)≤‖x‖^2 := by
  have h:=normFloor U x uc zero_le_one gain
  linarith only [h]

lemma lowerDot (U x y:E) (uc:‖U‖^2≤39/7+1/10^15) (xx:‖x‖≤1) (yy:‖y‖≤1)
    (gx:1≤⟪U,x⟫) (gy:1≤⟪U,y⟫) : -(64103/100000:ℝ)≤⟪x,y⟫ := by
  have f:=normFloor U (x+y) uc (by norm_num:0≤(2:ℝ))
    (by rw [inner_add_right];linarith only [gx,gy])
  rw [norm_add_sq_real] at f
  nlinarith only [f,pow_le_pow_left₀ (norm_nonneg _) xx 2,pow_le_pow_left₀ (norm_nonneg _) yy 2]

lemma meanDot (U e y:E) (uc:‖U‖^2≤39/7+1/10^15) (en:‖e‖^2≤(1+1/10^15)/2)
    (yy:‖y‖≤1) (ge:1≤⟪U,e⟫) (gy:1≤⟪U,y⟫) : -(33334/100000:ℝ)≤⟪e,y⟫ := by
  have f:=normFloor U (e+(5/8:ℝ) • y) uc (by norm_num:0≤(13/8:ℝ))
    (by rw [inner_add_right,real_inner_smul_right];linarith only [ge,gy])
  rw [norm_add_sq_real,norm_smul,real_inner_smul_right] at f
  norm_num [Real.norm_eq_abs] at f
  nlinarith only [f,en,pow_le_pow_left₀ (norm_nonneg _) yy 2]

lemma coefficients {c a p:ℝ} (cu:c≤39/7+1/10^15) (ap:0<a)
    (ang:a≤(1+p)/2) (pk:p≤1/10^15) :
    c-1/a≤357144/100000 ∧ (c-1/a)*max 0 (-p)≤100001/100000 := by
  constructor
  · have cap:a≤(1+1/10^15)/2:=by linarith only [ang,pk]
    have inv: 1999999/1000000≤1/a:=(le_div_iff₀ ap).mpr (by linarith only [cap])
    linarith only [cu,inv]
  · rcases le_total 0 p with pp|pp
    · rw [max_eq_left (neg_nonpos.mpr pp)];norm_num
    · rw [max_eq_right (neg_nonneg.mpr pp)]
      have bp:0≤-p:=neg_nonneg.mpr pp
      have b1:0<1+p:=by linarith only [ang,ap]
      have ainv : 2/(1+p)≤1/a := (div_le_div_iff₀ b1 ap).mpr (by linarith only [ang])
      have bound:(c-1/a)*(-p)≤(28/5-2/(1+p))*(-p) :=
        mul_le_mul_of_nonneg_right (by linarith only [cu,ainv]) bp
      refine bound.trans ?_
      apply (le_of_mul_le_mul_right ?_ b1)
      have eq: (28/5-2/(1+p))*(-p)*(1+p)=(28/5)*(1+p)*(-p)-2*(-p) := by
        field_simp;ring
      rw [eq]
      nlinarith only [sq_nonneg (56*p+23),b1.le]

end LongTails.Proofs.SeparableLogisticFiniteFace.Five

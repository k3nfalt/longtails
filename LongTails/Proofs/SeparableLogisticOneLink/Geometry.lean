import LongTails.Proofs.SeparableLogisticNestedPair.FiveRows
import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticNestedPair.FiveCalibration

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkGram
open LongTails.Proofs.SeparableLogisticMixedEpoch
open LongTails.Proofs.SeparableLogisticMixedRows (Space)
open scoped RealInnerProductSpace
noncomputable section

def old (f : Frame) (i : Fin 5) : Space :=
  ![LongTails.Proofs.SeparableLogisticMixedRows.row f 0,
    LongTails.Proofs.SeparableLogisticMixedRows.row f 1,
    LongTails.Proofs.SeparableLogisticMixedRows.row f 2,0,0] i
def slow (v u : ℝ) : Fin 5 → ℝ := ![-v,0,u,1,1]
def tilt (K h : ℝ) : Fin 5 → ℝ := ![0,0,h,1-K,-(1-K)]
abbrev E := EuclideanSpace ℝ (Fin 5)
def pack (p : Space) (s t : ℝ) : E := WithLp.toLp 2 ![p 0,p 1,p 2,s,t]
lemma dot (p q : Space) (s t u v : ℝ) :
    ⟪pack p s t,pack q u v⟫=⟪p,q⟫+s*u+t*v := by
  simp [pack,PiLp.inner_apply,Fin.sum_univ_succ]
  ring
def row (f : Frame) (L K v u h : ℝ) (i : Fin 5) : E :=
  pack (Real.sqrt (L) • old f i) (Real.sqrt K*slow v u i) (tilt K h i/Real.sqrt (1-K))
def entry (f : Frame) (L K v u h : ℝ) (i j : Fin 5) :=
  (L)*⟪old f i,old f j⟫ + K*slow v u i*slow v u j + tilt K h i*tilt K h j/(1-K)
lemma rowGram (f : Frame) {L K v u h : ℝ} (kn:0≤K) (ku:K<1) (scale:0≤L) (i j : Fin 5) :
    ⟪row f L K v u h i,row f L K v u h j⟫=entry f L K v u h i j := by
  rw [row,row,dot,real_inner_smul_left,real_inner_smul_right]
  have hk:=Real.sq_sqrt kn
  have hs:=Real.sq_sqrt scale
  have hd:=Real.sq_sqrt (sub_nonneg.mpr ku.le)
  have hn:=Real.sqrt_pos.mpr (sub_pos.mpr ku)
  dsimp only [entry]
  rw [div_mul_div_comm,←sq,hd]
  nlinarith only [congrArg (fun y:ℝ=>y*⟪old f i,old f j⟫) hs,
    congrArg (fun y:ℝ=>y*slow v u i*slow v u j) hk]

def top (f : Frame) (T U : ℝ) := U+T*f.b+f.k*(1+f.a*T)
def coeffH (f : Frame) (T U : ℝ) := top f T U/f.s
def coeffR (f : Frame) (T U : ℝ) := (1+f.a*T)/f.m+f.k*coeffH f T U
def coeffL (f : Frame) (T U : ℝ) := T+f.a*coeffR f T U+f.b*coeffH f T U
def weighted (f : Frame) (T U : ℝ) := T^2+(1+f.a*T)^2/f.m+(top f T U)^2/f.s
lemma coeff (f : Frame) {T U : ℝ} (mp:0<f.m) (sp:0<f.s) :
    let l:=coeffL f T U
    let r:=coeffR f T U
    let d:=coeffH f T U
    l-f.a*r-f.b*d=T ∧ -f.a*l+r+f.d*d=1 ∧ -f.b*l+f.d*r+f.z*d=U ∧
    T*l+r+U*d=weighted f T U := by
  have mn:1-f.a^2≠0:=mp.ne'
  dsimp only [coeffL,coeffR,coeffH,weighted,top,Frame.d,Frame.m,Frame.z]
  constructor
  · ring
  constructor
  · field_simp [mn,sp.ne'];ring
  constructor <;> field_simp [mn,sp.ne'] <;> ring

def outer (f : Frame) (L _K v u : ℝ) : Fin 3 → ℝ :=
  fun i => ![coeffL f (1+v) (1-u),coeffR f (1+v) (1-u),coeffH f (1+v) (1-u)] i/(L)
def countS (f : Frame) (L K v u : ℝ) := 1/K+v*outer f L K v u 0-u*outer f L K v u 2
def countD (f : Frame) (L K v u h : ℝ) := -h*outer f L K v u 2/(1-K)
def dual (f : Frame) (L K v u h : ℝ) : Fin 5 → ℝ :=
  ![outer f L K v u 0,outer f L K v u 1,outer f L K v u 2,
    (countS f L K v u+countD f L K v u h)/2,(countS f L K v u-countD f L K v u h)/2]
def price (f : Frame) (L K v u : ℝ) := 1/K+weighted f (1+v) (1-u)/(L)

lemma sums (f : Frame) {L K v u h : ℝ} (kp:0<K) (ku:K<1) :
    ∑i,dual f L K v u h i*slow v u i=1/K ∧ ∑i,dual f L K v u h i*tilt K h i=0 := by
  simp [Fin.sum_univ_succ,dual,slow,tilt,countS,countD]
  constructor
  · ring
  · field_simp [(sub_pos.mpr ku).ne'];ring
lemma mass (f : Frame) {L K v u h : ℝ} (mpos:0<f.m) (sp:0<f.s) :
    ∑i,dual f L K v u h i=price f L K v u := by
  have z:=(coeff f (T:=1+v) (U:=1-u) mpos sp).2.2.2
  simp [Fin.sum_univ_succ,dual,countS,price,outer]
  rw [←z];ring
lemma intercepts (f : Frame) {L K v u h : ℝ} (kp:0<K) (ku:K<1) (mpos:0<f.m) (sp:0<f.s)
    (mp:0≤f.m) (scale:0<L) (j : Fin 5) :
    ∑i,dual f L K v u h i*entry f L K v u h i j=1 := by
  let q:=dual f L K v u h
  let κ:=L
  have split : ∑i,q i*entry f L K v u h i j =
      κ*(∑i,q i*⟪old f i,old f j⟫)+K*slow v u j*(∑i,q i*slow v u i)+
        (tilt K h j/(1-K))*(∑i,q i*tilt K h i) := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold entry; dsimp [κ];ring
  obtain ⟨es,et⟩ := sums f (v:=v) (u:=u) (h:=h) kp ku
  change ∑i,q i*entry f L K v u h i j=1
  rw [split,es,et,mul_zero,add_zero]
  have part : K*slow v u j*(1/K)=slow v u j := by field_simp
  rw [part]
  have co:=coeff f (T:=1+v) (U:=1-u) mpos sp
  have normG (i:Fin 3) : ‖LongTails.Proofs.SeparableLogisticMixedRows.row f i‖^2 =
      LongTails.Proofs.SeparableLogisticMixedRows.gram f i i := by
    rw [←real_inner_self_eq_norm_sq,LongTails.Proofs.SeparableLogisticMixedRows.row_gram f mp sp.le]
  have what (j : Fin 5) : κ*(∑i,q i*⟪old f i,old f j⟫) =
      ![1+v,1,1-u,0,0] j := by
    dsimp only [κ,q]
    fin_cases j <;>
      simp [Fin.sum_univ_succ,dual,old,outer,
        LongTails.Proofs.SeparableLogisticMixedRows.row_gram f mp sp.le,
        normG,LongTails.Proofs.SeparableLogisticMixedRows.gram] <;>
      (field_simp [scale.ne'];nlinarith only [co.1,co.2.1,co.2.2.1])
  rw [what]
  fin_cases j <;> simp [slow]

lemma positive (f : Frame) {L K v u h : ℝ} (kp:0<K) (ku:K≤1/2)
    (vp:0≤v) (un:u≤ -1) (hs:|h|≤1/2) (mpos:0<f.m) (ang:f.a∈Set.Ico (0:ℝ) 1)
    (bp:0≤f.b) (km:0≤f.k) (sp:0<f.s) (scale:0<L) (j : Fin 5) :
    0≤dual f L K v u h j := by
  have tn:0≤1+v:=by linarith
  have pp:0≤top f (1+v) (1-u):=by
    unfold top
    positivity [show 0≤1-u by linarith only [un],ang.1]
  have H:0≤coeffH f (1+v) (1-u):=div_nonneg pp sp.le
  have R:0≤coeffR f (1+v) (1-u):=add_nonneg (div_nonneg (by positivity [ang.1]) mpos.le) (mul_nonneg km H)
  have left:0≤coeffL f (1+v) (1-u):=add_nonneg (add_nonneg tn (mul_nonneg ang.1 R)) (mul_nonneg bp H)
  have old (i : Fin 3) : 0≤outer f L K v u i:=by fin_cases i <;> simp [outer]; all_goals positivity
  have hu:0<1-K:=by linarith
  have s : outer f L K v u 2≤countS f L K v u:=by
    dsimp only [countS]
    nlinarith only [one_div_pos.mpr kp,mul_nonneg vp (old 0),
      mul_nonneg (show 0≤ -1-u by linarith) (old 2)]
  have d:|countD f L K v u h|≤outer f L K v u 2:=by
    rw [countD,abs_div,abs_mul,abs_neg,abs_of_nonneg (old 2),abs_of_nonneg hu.le,div_le_iff₀ hu]
    nlinarith only [mul_le_mul_of_nonneg_right (hs.trans (show 1/2≤1-K by linarith)) (old 2)]
  have b:=abs_le.mp (d.trans s)
  fin_cases j <;> simp [dual] <;> first | apply old | linarith

lemma calibrate {c K W:ℝ} (Kp:0<K) (Wpos:0<W) (room:1/K<c) :
    let L:=W/(c-1/K)
    0<L ∧ 1/K+W/L=c := by
  intro L
  have p:=sub_pos.mpr room
  constructor
  · exact div_pos Wpos p
  dsimp only [L]; field_simp; ring

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkGram

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkGram
open LongTails.Proofs.SeparableLogisticMixedEpoch
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace
noncomputable section

lemma radius_bounds (f : Frame) {L K v u h : ℝ} (kp:0<K) (ku:K≤1/2) (scale:0<L)
    (un:|u|≤2) (hs:|h|≤K) (mp:0≤f.m) (sp:0<f.s) (room:L*f.z≤1-6*K) (rowRoom:L+K*v^2≤1) :
    (∀i, ‖row f L K v u h i‖≤1) ∧ ‖row f L K v u h 3‖=1 := by
  have k1:K<1:=by linarith
  have dn:0<1-K:=by linarith
  have e (i:Fin 5) : ‖row f L K v u h i‖^2=entry f L K v u h i i := by
    rw [←real_inner_self_eq_norm_sq,rowGram f kp.le k1 scale.le]
  have normG (i:Fin 3) : ‖LongTails.Proofs.SeparableLogisticMixedRows.row f i‖^2 =
      LongTails.Proofs.SeparableLogisticMixedRows.gram f i i := by
    rw [←real_inner_self_eq_norm_sq,LongTails.Proofs.SeparableLogisticMixedRows.row_gram f mp sp.le]
  have uk:u^2≤4:=by nlinarith only [sq_le_sq' (abs_le.mp un).1 (abs_le.mp un).2]
  have part : h*h/(1-K)≤K:=by
    apply (div_le_iff₀ dn).mpr
    have hsq := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
    nlinarith only [hsq,mul_le_mul_of_nonneg_left ku kp.le]
  have three : entry f L K v u h 3 3=1 := by simp [entry,old,slow,tilt]
  have all (i : Fin 5) : entry f L K v u h i i≤1:=by
    fin_cases i <;> simp [entry,old,slow,tilt,normG,LongTails.Proofs.SeparableLogisticMixedRows.gram]
    all_goals first | (nlinarith only [room,part,mul_le_mul_of_nonneg_left uk kp.le,
                         rowRoom,mul_nonneg kp.le (sq_nonneg v),kp.le]) |
      (field_simp [dn.ne']; ring_nf; rfl)
  constructor
  · intro i; nlinarith only [e i,all i,sq_nonneg (‖row f L K v u h i‖-1)]
  · nlinarith only [e 3,three,norm_nonneg (row f L K v u h 3),sq_nonneg (‖row f L K v u h 3‖-1)]

def index {p:Params} (hn:(p.n:ℕ)=5):Fin 5 ≃ Fin p.n := finCongr hn.symm
def embed {p:Params} (hn:(p.n:ℕ)=5):E →ₗᵢ[ℝ] Point p :=
  LongTails.Proofs.SeparableLogisticReplication.embed (p:=⟨5,0,0,0⟩) (index hn).toEmbedding
def data {p:Params} (hn:(p.n:ℕ)=5) (f:Frame) (L K v u h : ℝ) : Data p :=
  ⟨fun i=>p.R • embed hn (row f L K v u h ((index hn).symm i)),fun _=>true⟩
lemma signed_data {p:Params} (hn:(p.n:ℕ)=5) (f:Frame) (L K v u h : ℝ) (i : Fin p.n) :
    signed (data hn f L K v u h) i=p.R • embed hn (row f L K v u h ((index hn).symm i)):=rfl

lemma exact {p:Params} (hn:(p.n:ℕ)=5) (f:Frame) {L K v u h g : ℝ}
    (kp:0<K) (ku:K≤1/2) (vn:0≤v) (un:u≤ -1) (ub:|u|≤2) (hs:|h|≤K) (scale:0<L)
    (mpos:0<f.m) (ang:f.a∈Set.Ico (0:ℝ) 1) (bp:0≤f.b) (km:0≤f.k) (mp:0≤f.m) (sp:0<f.s)
    (room:L*f.z≤1-6*K) (rowRoom:L+K*v^2≤1) (gp:0<g) (rp:0<p.R) (actual:p.R*g=p.γ) (fee:price f L K v u*g^2=1) :
    margin (data hn f L K v u h)=p.γ ∧ radius (data hn f L K v u h)=p.R := by
  let r:=row f L K v u h
  let q:=dual f L K v u h
  let z:=∑i,q i • r i
  have k1:K<1:=by linarith
  have reads (i : Fin 5) : ⟪z,r i⟫=1:=by
    dsimp only [z,r,q];simp only [sum_inner,real_inner_smul_left,rowGram f kp.le k1 scale.le]; exact intercepts f kp k1 mpos sp mp scale i
  have zs:‖z‖^2=price f L K v u:=by
    rw [←real_inner_self_eq_norm_sq,show ⟪z,z⟫=⟪z,∑i,q i • r i⟫ from rfl,inner_sum]
    simp only [real_inner_smul_right,reads,mul_one]; exact mass f mpos sp
  have one:‖g • embed hn z‖=1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos gp,LinearIsometry.norm_map]
    nlinarith only [fee,zs,congrArg (fun t:ℝ=>t*g^2) zs,mul_nonneg gp.le (norm_nonneg z)]
  have non:=positive f kp ku vn un (hs.trans ku) mpos ang bp km sp scale
  obtain ⟨fit,eq⟩:=radius_bounds f kp ku scale ub hs mp sp room rowRoom
  constructor
  · rw [←actual]
    apply margin_of_barycenter _ (g • embed hn z) (index hn) (fun i=>g^2*q i) (mul_nonneg rp.le gp.le) one
    · intro i;rw [signed_data,real_inner_smul_left,real_inner_smul_right,LinearIsometry.inner_map_map];change p.R*g ≤ g*(p.R*⟪z,r _⟫)
      rw [reads];ring_nf;exact le_rfl
    · intro i;exact mul_nonneg (sq_nonneg g) (non i)
    · rw [←Finset.mul_sum,show ∑i,q i=price f L K v u from mass f mpos sp];linarith only [fee,mul_comm (g^2) (price f L K v u)]
    · simp only [signed_data,Equiv.symm_apply_apply,smul_smul]
      have scale_row (i : Fin 5) : (g^2*q i*p.R) • embed hn (r i)=(p.R*g^2) • embed hn (q i • r i):=by
        rw [map_smul,smul_smul];congr 1; ring
      change ∑ i,(g^2*q i*p.R) • embed hn (r i)=(p.R*g*g) • embed hn z
      simp only [scale_row,←Finset.smul_sum,←map_sum];congr 1;ring
  · apply radius_of_witness _ _ (index hn 3)
    · change p.R≤‖p.R • embed hn (r ((index hn).symm (index hn 3)))‖
      rw [Equiv.symm_apply_apply,norm_smul,LinearIsometry.norm_map,Real.norm_eq_abs,abs_of_pos rp,show ‖r 3‖=1 from eq,mul_one]
    · intro i; change ‖p.R • embed hn (r _)‖≤p.R
      rw [norm_smul,LinearIsometry.norm_map,Real.norm_eq_abs,abs_of_pos rp]
      exact mul_le_of_le_one_right rp.le (fit _)

lemma sideGram (f:Frame) {L K v u h:ℝ} (kp:0<K) (ku:K<1) (lp:0<L)
    (hm:0≤f.m) (hs:0≤f.s) :
    let r:=row f L K v u h
    ⟪r 0,r 3⟫= -(K*v) ∧ ⟪r 0,r 4⟫= -(K*v) ∧
    ⟪r 1,r 3⟫=0 ∧ ⟪r 1,r 4⟫=0 ∧
    ⟪r 1,r 0⟫= -L*f.a ∧ ⟪r 1,r 1⟫=L ∧
    ⟪r 2,r 3⟫=K*u+h ∧ ⟪r 2,r 4⟫=K*u-h ∧
    ⟪r 3,r 3⟫=1 ∧ ⟪r 4,r 4⟫=1 ∧ ⟪r 3,r 4⟫= -(1-2*K) := by
  dsimp only
  simp only [rowGram f kp.le ku lp.le]
  have norms (i:Fin 3) : ‖LongTails.Proofs.SeparableLogisticMixedRows.row f i‖^2=LongTails.Proofs.SeparableLogisticMixedRows.gram f i i:=by
    rw [←real_inner_self_eq_norm_sq,LongTails.Proofs.SeparableLogisticMixedRows.row_gram f hm hs]
  simp [entry,old,slow,tilt,norms,
    LongTails.Proofs.SeparableLogisticMixedRows.row_gram f hm hs,
    LongTails.Proofs.SeparableLogisticMixedRows.gram]
  have non:1-K≠0:=(sub_pos.mpr ku).ne'
  repeat' apply And.intro
  all_goals field_simp [non] <;> ring
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkGram

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkGram
open SeparableLogisticShiftedScale (frame)
open SeparableLogisticShiftedShape (Scale)
noncomputable section

lemma feeInterval {δ r a β κ v:ℝ} (S:Scale δ r a) (hb:|β|≤1) (hk:|κ|≤1)
    (vn:0≤v) (vs:v≤1/100) :
    let f:=frame δ r β κ
    let w:=weighted f (1+v) (3-17*v/8)
    1/(2*δ)≤w ∧ w≤11/δ :=by
  intro f w
  have C:SeparableLogisticMixedGates.Box f δ:=(S.bounds hb hk).1
  have u:0≤f.a:=by rw [C.angle];linarith only [S.tiny]
  have ul:f.a<1:=by rw [C.angle];linarith only [S.pos]
  have d:1-f.a=δ:=by rw [C.angle];ring
  have e:f.m=(1-f.a)*(1+f.a):=by unfold SeparableLogisticMixedEpoch.Frame.m;ring
  have m0:0<f.m:=by rw [e,d];positivity [S.pos]
  have s0:0≤f.s:=C.schur.1
  have tt:0≤1+v:=by linarith
  have a1:1≤(1+f.a*(1+v))^2:=by nlinarith only [mul_nonneg u tt,sq_nonneg (f.a*(1+v))]
  have w1:1/(2*δ)≤(1+f.a*(1+v))^2/f.m:=by
    rw [div_le_div_iff₀ (by positivity [S.pos]) m0,e,d]
    nlinarith only [mul_le_mul_of_nonneg_right a1 S.pos.le,mul_le_mul_of_nonneg_left ul.le S.pos.le]
  have t0:0≤top f (1+v) (3-17*v/8):=by
    dsimp [top]; have b:=C.first.1;have k:=C.multiple.1
    positivity [show 0≤3-17*v/8 by linarith,show 0≤f.b by linarith,show 0≤f.k by linarith]
  have r:top f (1+v) (3-17*v/8)≤FiveGram.top f (1+v) (3-25*v/8):=by
    unfold top FiveGram.top
    nlinarith only [mul_le_mul_of_nonneg_right C.multiple.1 vn,vn]
  have cone := div_le_div_of_nonneg_right (pow_le_pow_left₀ t0 r 2) s0
  have first:(1+f.a*(1+v))^2≤((1+f.a)*(1+v))^2:=by
    apply pow_le_pow_left₀ (by positivity);linarith only [vn]
  have hc: (1+v)^2+((1+f.a)*(1+v))^2/f.m=2*(1+v)^2/(1-f.a):=by
    rw [e];field_simp [show 1-f.a≠0 by linarith,show 1+f.a≠0 by linarith];ring
  obtain ⟨_,hi⟩:=FiveGram.feeBounds S hb hk vn vs
  change FiveGram.weighted f (1+v) (1-(-2+25*v/8))≤11/δ at hi
  rw [show 1-(-2+25*v/8)=3-25*v/8 by ring] at hi
  change (1/(2*δ)≤_+_+_) ∧ (_+_+_≤11/δ)
  constructor
  · linarith only [w1,sq_nonneg (1+v),div_nonneg (sq_nonneg (top f (1+v) (3-17*v/8))) s0]
  · exact (add_le_add ((add_le_add_right (div_le_div_of_nonneg_right first m0.le) _).trans_eq hc) cone).trans hi

lemma feeScale {δ c j W:ℝ} (dp:0<δ) (jpos:0<j) (jc:2*j≤c)
    (pitch:1000≤c*δ ∧ c*δ≤10^7) (wp:1/(2*δ)≤W) (wh:W≤11/δ):
    let L:=W/(c-j)
    1/(10:ℝ)^9≤L ∧ L≤1/2 :=by
  intro L
  have den:0<c-j:=by linarith
  refine ⟨?_,?_⟩
  · rw [le_div_iff₀ den]
    have lo:1≤W*(2*δ):=(div_le_iff₀ (by positivity)).mp wp
    apply (mul_le_mul_iff_left₀ dp).mp
    nlinarith only [lo,pitch.2,mul_nonneg jpos.le dp.le]
  · rw [div_le_iff₀ den]
    have hi :=(le_div_iff₀ dp).mp wh
    apply (mul_le_mul_iff_left₀ dp).mp
    nlinarith only [hi,pitch.1,mul_le_mul_of_nonneg_right jc dp.le]

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkGram

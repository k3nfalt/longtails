import LongTails.Proofs.SeparableLogisticMixedData
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticNestedPair.FiveGram
open LongTails.Proofs.SeparableLogisticMixedEpoch
open LongTails.Proofs.SeparableLogisticMixedRows (Space)
open scoped RealInnerProductSpace
noncomputable section

def old (f : Frame) (i : Fin 5) : Space :=
  ![LongTails.Proofs.SeparableLogisticMixedRows.row f 0,
    LongTails.Proofs.SeparableLogisticMixedRows.row f 1,
    LongTails.Proofs.SeparableLogisticMixedRows.row f 2,0,0] i
def slow (v u : ℝ) : Fin 5 → ℝ := ![-v,-v,u,1,1]
def tilt (K h : ℝ) : Fin 5 → ℝ := ![0,0,h,1-K,-(1-K)]
abbrev E := EuclideanSpace ℝ (Fin 5)
def pack (p : Space) (s t : ℝ) : E := WithLp.toLp 2 ![p 0,p 1,p 2,s,t]
lemma dot (p q : Space) (s t u v : ℝ) :
    ⟪pack p s t,pack q u v⟫=⟪p,q⟫+s*u+t*v := by
  simp [pack,PiLp.inner_apply,Fin.sum_univ_succ]
  ring
def row (f : Frame) (K v u h : ℝ) (i : Fin 5) : E :=
  pack (Real.sqrt (1-K*v^2) • old f i) (Real.sqrt K*slow v u i) (tilt K h i/Real.sqrt (1-K))
def entry (f : Frame) (K v u h : ℝ) (i j : Fin 5) :=
  (1-K*v^2)*⟪old f i,old f j⟫ + K*slow v u i*slow v u j + tilt K h i*tilt K h j/(1-K)
lemma rowGram (f : Frame) {K v u h : ℝ} (kn:0≤K) (ku:K<1) (scale:0≤1-K*v^2) (i j : Fin 5) :
    ⟪row f K v u h i,row f K v u h j⟫=entry f K v u h i j := by
  rw [row,row,dot,real_inner_smul_left,real_inner_smul_right]
  have hk:=Real.sq_sqrt kn
  have hs:=Real.sq_sqrt scale
  have hd:=Real.sq_sqrt (sub_nonneg.mpr ku.le)
  have hn:=Real.sqrt_pos.mpr (sub_pos.mpr ku)
  dsimp only [entry]
  rw [div_mul_div_comm,←sq,hd]
  nlinarith only [congrArg (fun y:ℝ=>y*⟪old f i,old f j⟫) hs,
    congrArg (fun y:ℝ=>y*slow v u i*slow v u j) hk]

def top (f : Frame) (T U : ℝ) := U+T*(f.b+f.k*(1+f.a))
def coeffH (f : Frame) (T U : ℝ) := top f T U/f.s
def coeffR (f : Frame) (T U : ℝ) := T/(1-f.a)+f.k*coeffH f T U
def coeffL (f : Frame) (T U : ℝ) := T+f.a*coeffR f T U+f.b*coeffH f T U
def weighted (f : Frame) (T U : ℝ) := 2*T^2/(1-f.a)+(top f T U)^2/f.s
lemma coeff (f : Frame) {T U : ℝ} (ang:f.a<1) (sp:0<f.s) :
    let l:=coeffL f T U
    let r:=coeffR f T U
    let d:=coeffH f T U
    l-f.a*r-f.b*d=T ∧ -f.a*l+r+f.d*d=T ∧ -f.b*l+f.d*r+f.z*d=U ∧
    T*(l+r)+U*d=weighted f T U := by
  dsimp only [coeffL,coeffR,coeffH,weighted,top,Frame.d,Frame.m,Frame.z]
  have ap:1-f.a ≠ 0 := (sub_pos.mpr ang).ne'
  constructor
  · ring
  constructor
  · field_simp [ap,sp.ne'];ring
  constructor <;> field_simp [ap,sp.ne'] <;> ring

def outer (f : Frame) (K v u : ℝ) : Fin 3 → ℝ :=
  fun i => ![coeffL f (1+v) (1-u),coeffR f (1+v) (1-u),coeffH f (1+v) (1-u)] i/(1-K*v^2)
def countS (f : Frame) (K v u : ℝ) := 1/K+v*(outer f K v u 0+outer f K v u 1)-u*outer f K v u 2
def countD (f : Frame) (K v u h : ℝ) := -h*outer f K v u 2/(1-K)
def dual (f : Frame) (K v u h : ℝ) : Fin 5 → ℝ :=
  ![outer f K v u 0,outer f K v u 1,outer f K v u 2,
    (countS f K v u+countD f K v u h)/2,(countS f K v u-countD f K v u h)/2]
def price (f : Frame) (K v u : ℝ) := 1/K+weighted f (1+v) (1-u)/(1-K*v^2)

lemma sums (f : Frame) {K v u h : ℝ} (kp:0<K) (ku:K<1) :
    ∑i,dual f K v u h i*slow v u i=1/K ∧ ∑i,dual f K v u h i*tilt K h i=0 := by
  simp [Fin.sum_univ_succ,dual,slow,tilt,countS,countD]
  constructor
  · ring
  · field_simp [(sub_pos.mpr ku).ne'];ring
lemma mass (f : Frame) {K v u h : ℝ} (ang:f.a<1) (sp:0<f.s) :
    ∑i,dual f K v u h i=price f K v u := by
  have z:=(coeff f (T:=1+v) (U:=1-u) ang sp).2.2.2
  simp [Fin.sum_univ_succ,dual,countS,price,outer]
  rw [←z];ring
lemma intercepts (f : Frame) {K v u h : ℝ} (kp:0<K) (ku:K<1) (ang:f.a<1) (sp:0<f.s)
    (mp:0≤f.m) (scale:0<1-K*v^2) (j : Fin 5) :
    ∑i,dual f K v u h i*entry f K v u h i j=1 := by
  let q:=dual f K v u h
  let κ:=1-K*v^2
  have split : ∑i,q i*entry f K v u h i j =
      κ*(∑i,q i*⟪old f i,old f j⟫)+K*slow v u j*(∑i,q i*slow v u i)+
        (tilt K h j/(1-K))*(∑i,q i*tilt K h i) := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold entry; dsimp [κ];ring
  obtain ⟨es,et⟩ := sums f (v:=v) (u:=u) (h:=h) kp ku
  change ∑i,q i*entry f K v u h i j=1
  rw [split,es,et,mul_zero,add_zero]
  have part : K*slow v u j*(1/K)=slow v u j := by field_simp
  rw [part]
  have co:=coeff f (T:=1+v) (U:=1-u) ang sp
  have normG (i:Fin 3) : ‖LongTails.Proofs.SeparableLogisticMixedRows.row f i‖^2 =
      LongTails.Proofs.SeparableLogisticMixedRows.gram f i i := by
    rw [←real_inner_self_eq_norm_sq,LongTails.Proofs.SeparableLogisticMixedRows.row_gram f mp sp.le]
  have what (j : Fin 5) : κ*(∑i,q i*⟪old f i,old f j⟫) =
      ![1+v,1+v,1-u,0,0] j := by
    dsimp only [κ,q]
    fin_cases j <;>
      simp [Fin.sum_univ_succ,dual,old,outer,
        LongTails.Proofs.SeparableLogisticMixedRows.row_gram f mp sp.le,
        normG,LongTails.Proofs.SeparableLogisticMixedRows.gram] <;>
      (field_simp [scale.ne'];nlinarith only [co.1,co.2.1,co.2.2.1])
  rw [what]
  fin_cases j <;> simp [slow]

lemma positive (f : Frame) {K v u h : ℝ} (kp:0<K) (ku:K≤1/2)
    (vp:0≤v) (un:u≤ -1) (hs:|h|≤1/2) (ang:f.a∈Set.Ico (0:ℝ) 1)
    (bp:0≤f.b) (km:0≤f.k) (sp:0<f.s) (scale:0<1-K*v^2) (j : Fin 5) :
    0≤dual f K v u h j := by
  have tn:0≤1+v:=by linarith
  have pp:0≤top f (1+v) (1-u):=by
    unfold top
    exact add_nonneg (by linarith) (mul_nonneg tn (add_nonneg bp (mul_nonneg km (by linarith only [ang.1]))))
  have H:0≤coeffH f (1+v) (1-u):=div_nonneg pp sp.le
  have R:0≤coeffR f (1+v) (1-u):=add_nonneg (div_nonneg tn (sub_nonneg.mpr ang.2.le)) (mul_nonneg km H)
  have L:0≤coeffL f (1+v) (1-u):=add_nonneg (add_nonneg tn (mul_nonneg ang.1 R)) (mul_nonneg bp H)
  have old (i : Fin 3) : 0≤outer f K v u i:=by fin_cases i <;> simp [outer]; all_goals positivity
  have hu:0<1-K:=by linarith
  have s : outer f K v u 2≤countS f K v u:=by
    dsimp only [countS]
    nlinarith only [one_div_pos.mpr kp,mul_nonneg vp (add_nonneg (old 0) (old 1)),
      mul_nonneg (show 0≤ -1-u by linarith) (old 2)]
  have d:|countD f K v u h|≤outer f K v u 2:=by
    rw [countD,abs_div,abs_mul,abs_neg,abs_of_nonneg (old 2),abs_of_nonneg hu.le,div_le_iff₀ hu]
    nlinarith only [mul_le_mul_of_nonneg_right (hs.trans (show 1/2≤1-K by linarith)) (old 2)]
  have b:=abs_le.mp (d.trans s)
  fin_cases j <;> simp [dual] <;> first | apply old | linarith

end
end LongTails.Proofs.SeparableLogisticNestedPair.FiveGram

namespace LongTails.Proofs.SeparableLogisticNestedPair.FiveGram
noncomputable section

def chosen (c A v : ℝ) := 2/(c-A+v^2+Real.sqrt ((c-A+v^2)^2-4*c*v^2))
lemma chosen_price {c A v : ℝ} (cap:16≤c) (fit:0≤A ∧ A≤c/2) (small:v^2≤1) :
    let K:=chosen c A v
    0<K ∧ K≤4/c ∧ K<1 ∧ 0<1-K*v^2 ∧ 1/K+A/(1-K*v^2)=c := by
  let d:=c-A+v^2
  have cp:0<c:=by linarith
  have dlow:c/2≤d:=by dsimp [d];linarith only [fit.2,sq_nonneg v]
  have dp:0<d:=by linarith
  have sq:(c/2)^2≤d^2:=sq_le_sq' (by linarith) dlow
  have vc:=mul_le_mul_of_nonneg_left small cp.le
  have disc:0≤d^2-4*c*v^2:=by nlinarith only [sq,mul_nonneg (sub_nonneg.mpr cap) cp.le,vc]
  let t:=Real.sqrt (d^2-4*c*v^2)
  have tt:t^2=d^2-4*c*v^2:=Real.sq_sqrt disc
  have tn:0≤t:=Real.sqrt_nonneg _
  have dt:0<d+t:=by linarith
  intro K
  have eq:K=2/(d+t):=rfl
  have kp:0<K:=eq ▸ div_pos (by norm_num) dt
  have ku:K≤4/c:=by rw [eq,div_le_div_iff₀ dt cp];linarith only [dlow,tn]
  have k4:K≤1/4:=ku.trans ((div_le_iff₀ cp).mpr (by linarith))
  have pos:0<1-K*v^2:=by nlinarith only [mul_le_mul_of_nonneg_left small kp.le,k4]
  have times : K*(d+t)=2 := (eq_div_iff dt.ne').mp eq
  have quad : K^2*c*v^2-K*d+1=0 := by
    rw [eq]
    field_simp [dt.ne']
    nlinarith only [tt]
  refine ⟨kp,ku,by linarith,pos,?_⟩
  field_simp [kp.ne',pos.ne']
  dsimp only [d] at quad
  nlinarith only [quad]
lemma continuous_chosen {X:Type*} [TopologicalSpace X] {c : ℝ} (cp:0<c) (A v:X→ℝ)
    (ac:Continuous A) (vc:Continuous v) (budget:∀x,A x≤c/2) :
    Continuous (fun x=>chosen c (A x) (v x)) := by
  unfold chosen
  apply Continuous.div continuous_const
  · fun_prop
  · intro x
    have lo:=budget x
    have nn:=Real.sqrt_nonneg ((c-A x+v x^2)^2-4*c*v x^2)
    nlinarith only [lo,cp,sq_nonneg (v x),nn]

end
end LongTails.Proofs.SeparableLogisticNestedPair.FiveGram

namespace LongTails.Proofs.SeparableLogisticNestedPair.FiveGram
open LongTails.Proofs.SeparableLogisticMixedEpoch
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace
noncomputable section

lemma radius_bounds (f : Frame) {K v u h : ℝ} (kp:0<K) (ku:K≤1/2) (scale:0<1-K*v^2)
    (un:|u|≤2) (hs:|h|≤K) (mp:0≤f.m) (sp:0<f.s) (room:f.z≤1-6*K) :
    (∀i, ‖row f K v u h i‖≤1) ∧ ‖row f K v u h 3‖=1 := by
  have k1:K<1:=by linarith
  have dn:0<1-K:=by linarith
  have e (i:Fin 5) : ‖row f K v u h i‖^2=entry f K v u h i i := by
    rw [←real_inner_self_eq_norm_sq,rowGram f kp.le k1 scale.le]
  have normG (i:Fin 3) : ‖LongTails.Proofs.SeparableLogisticMixedRows.row f i‖^2 =
      LongTails.Proofs.SeparableLogisticMixedRows.gram f i i := by
    rw [←real_inner_self_eq_norm_sq,LongTails.Proofs.SeparableLogisticMixedRows.row_gram f mp sp.le]
  have uk:u^2≤4:=by nlinarith only [sq_le_sq' (abs_le.mp un).1 (abs_le.mp un).2]
  have z0:0≤f.z:=by
    have eq:=normG (2:Fin 3)
    change _=f.z at eq
    rw [←eq]; positivity
  have part : h*h/(1-K)≤K:=by
    apply (div_le_iff₀ dn).mpr
    have hsq := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
    nlinarith only [hsq,mul_le_mul_of_nonneg_left ku kp.le]
  have three : entry f K v u h 3 3=1 := by simp [entry,old,slow,tilt]
  have all (i : Fin 5) : entry f K v u h i i≤1:=by
    fin_cases i <;> simp [entry,old,slow,tilt,normG,LongTails.Proofs.SeparableLogisticMixedRows.gram]
    all_goals first | (nlinarith only [room,part,mul_le_mul_of_nonneg_left uk kp.le,
                         mul_nonneg (mul_nonneg kp.le (sq_nonneg v)) z0,kp.le]) |
      (field_simp [dn.ne']; ring_nf; rfl)
  constructor
  · intro i; nlinarith only [e i,all i,sq_nonneg (‖row f K v u h i‖-1)]
  · nlinarith only [e 3,three,norm_nonneg (row f K v u h 3),sq_nonneg (‖row f K v u h 3‖-1)]

def index {p:Params} (hn:(p.n:ℕ)=5):Fin 5 ≃ Fin p.n := finCongr hn.symm
def embed {p:Params} (hn:(p.n:ℕ)=5):E →ₗᵢ[ℝ] Point p :=
  LongTails.Proofs.SeparableLogisticReplication.embed (p:=⟨5,0,0,0⟩) (index hn).toEmbedding
def data {p:Params} (hn:(p.n:ℕ)=5) (f:Frame) (K v u h : ℝ) : Data p :=
  ⟨fun i=>p.R • embed hn (row f K v u h ((index hn).symm i)),fun _=>true⟩
lemma signed_data {p:Params} (hn:(p.n:ℕ)=5) (f:Frame) (K v u h : ℝ) (i : Fin p.n) :
    signed (data hn f K v u h) i=p.R • embed hn (row f K v u h ((index hn).symm i)):=rfl

lemma exact {p:Params} (hn:(p.n:ℕ)=5) (f:Frame) {K v u h g : ℝ}
    (kp:0<K) (ku:K≤1/2) (vn:0≤v) (un:u≤ -1) (ub:|u|≤2) (hs:|h|≤K) (scale:0<1-K*v^2)
    (ang:f.a∈Set.Ico (0:ℝ) 1) (bp:0≤f.b) (km:0≤f.k) (mp:0≤f.m) (sp:0<f.s)
    (room:f.z≤1-6*K) (gp:0<g) (rp:0<p.R) (actual:p.R*g=p.γ) (fee:price f K v u*g^2=1) :
    margin (data hn f K v u h)=p.γ ∧ radius (data hn f K v u h)=p.R := by
  let r:=row f K v u h
  let q:=dual f K v u h
  let z:=∑i,q i • r i
  have k1:K<1:=by linarith
  have reads (i : Fin 5) : ⟪z,r i⟫=1:=by
    dsimp only [z,r,q];simp only [sum_inner,real_inner_smul_left,rowGram f kp.le k1 scale.le]; exact intercepts f kp k1 ang.2 sp mp scale i
  have zs:‖z‖^2=price f K v u:=by
    rw [←real_inner_self_eq_norm_sq,show ⟪z,z⟫=⟪z,∑i,q i • r i⟫ from rfl,inner_sum]
    simp only [real_inner_smul_right,reads,mul_one]; exact mass f ang.2 sp
  have one:‖g • embed hn z‖=1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos gp,LinearIsometry.norm_map]
    nlinarith only [fee,zs,congrArg (fun t:ℝ=>t*g^2) zs,mul_nonneg gp.le (norm_nonneg z)]
  have non:=positive f kp ku vn un (hs.trans ku) ang bp km sp scale
  obtain ⟨fit,eq⟩:=radius_bounds f kp ku scale ub hs mp sp room
  constructor
  · rw [←actual]
    apply margin_of_barycenter _ (g • embed hn z) (index hn) (fun i=>g^2*q i) (mul_nonneg rp.le gp.le) one
    · intro i;rw [signed_data,real_inner_smul_left,real_inner_smul_right,LinearIsometry.inner_map_map];change p.R*g ≤ g*(p.R*⟪z,r _⟫)
      rw [reads];ring_nf;exact le_rfl
    · intro i;exact mul_nonneg (sq_nonneg g) (non i)
    · rw [←Finset.mul_sum,show ∑i,q i=price f K v u from mass f ang.2 sp];linarith only [fee,mul_comm (g^2) (price f K v u)]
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
end
end LongTails.Proofs.SeparableLogisticNestedPair.FiveGram

namespace LongTails.Proofs.SeparableLogisticNestedPair.FiveGram
open LongTails.Proofs.SeparableLogisticMixedEpoch
open scoped RealInnerProductSpace
noncomputable section

def meanRaw (K v u : ℝ) (counts : Fin 5 → ℝ) :=
  K*(counts 3+counts 4-v*(counts 0+counts 1)+u*counts 2)
def fastRaw (K h : ℝ) (counts : Fin 5 → ℝ) := (1-K)*(counts 3-counts 4)+h*counts 2

def coreReads (f : Frame) (n : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![n 0-f.a*n 1-f.b*n 2,-f.a*n 0+n 1+f.d*n 2,-f.b*n 0+f.d*n 1+f.z*n 2,0,0]

lemma rowRead (f : Frame) {K v u h : ℝ} (kp:0<K) (ku:K<1) (scale:0<1-K*v^2)
    (mp:0≤f.m) (sp:0≤f.s) (n : Fin 5 → ℝ) (j : Fin 5) :
    ⟪∑i,n i • row f K v u h i,row f K v u h j⟫ =
      (1-K*v^2)*coreReads f n j+slow v u j*meanRaw K v u n+
        (tilt K h j/(1-K))*fastRaw K h n := by
  simp only [sum_inner,real_inner_smul_left,rowGram f kp.le ku scale.le]
  have normG (i:Fin 3) : ‖LongTails.Proofs.SeparableLogisticMixedRows.row f i‖^2 =
      LongTails.Proofs.SeparableLogisticMixedRows.gram f i i := by
    rw [←real_inner_self_eq_norm_sq,LongTails.Proofs.SeparableLogisticMixedRows.row_gram f mp sp]
  fin_cases j <;>
    simp [entry,coreReads,Fin.sum_univ_succ,old,slow,tilt,meanRaw,fastRaw,
      normG,LongTails.Proofs.SeparableLogisticMixedRows.row_gram f mp sp,LongTails.Proofs.SeparableLogisticMixedRows.gram] <;>
    field_simp [(sub_pos.mpr ku).ne'] <;> ring

end
end LongTails.Proofs.SeparableLogisticNestedPair.FiveGram

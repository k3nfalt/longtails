import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import LongTails.Proofs.SeparableLogisticInstances
import LongTails.Proofs.SeparableLogisticReplication

namespace LongTails.Proofs.SeparableLogisticPairExtension

noncomputable section

structure Tilt where
  plus : ℝ
  minus : ℝ

def Tilt.mean (u:Tilt):=(u.plus+u.minus)/2
def Tilt.skew (u:Tilt):=(u.plus-u.minus)/2
def Tilt.unit (u:Tilt) (k:ℝ):=1-k*u.mean^2-k^2*u.skew^2/(1-k)
def Tilt.cost (u:Tilt) (k C:ℝ):=1/k+C*(1+u.mean)^2/u.unit k
def Tilt.correction (u:Tilt) (k p m:ℝ):= -u.mean*((p+m)/2)-k*u.skew/(1-k)*((p-m)/2)
def tilt (S y z:ℝ):Tilt:=⟨1/(S+y),1/(S+z)⟩

lemma launch {S y z k:ℝ} (sp:0<S) (yp:0≤y) (zp:0≤z) :
    let u:=tilt S y z
    k-k*u.plus*S=k*u.plus*y ∧ k-k*u.minus*S=k*u.minus*z := by
  intro u
  have lp:0<S+y:=by linarith
  have rp:0<S+z:=by linarith
  dsimp only [u,tilt]
  constructor <;> field_simp <;> ring

lemma Tilt.balance {u:Tilt} (up:0≤u.plus) (um:0≤u.minus) :
    |u.skew|≤u.mean := by dsimp only [mean,skew];rw [abs_le];constructor <;> linarith

lemma Tilt.cold {u:Tilt} {k p m A:ℝ} (up:0≤u.plus) (um:0≤u.minus)
    (kp:0<k) (ku:k≤1/2) (pw:0≤p) (mw:0≤m) (cp:p≤A) (cm:m≤A) :
    -(u.mean*A)≤u.correction k p m ∧ u.correction k p m≤0 := by
  have pos:0<1-k:=by linarith
  have sn:0≤u.mean:=(abs_nonneg _).trans (u.balance up um)
  have range:=abs_le.mp (u.balance up um)
  have h:k*u.skew/(1-k)∈Set.Icc (-u.mean) u.mean:=by
    rw [Set.mem_Icc,le_div_iff₀ pos,div_le_iff₀ pos]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left range.1 kp.le,
      mul_le_mul_of_nonneg_left range.2 kp.le,mul_le_mul_of_nonneg_right ku sn]
  let a:=u.mean+k*u.skew/(1-k)
  let b:=u.mean-k*u.skew/(1-k)
  have an:0≤a:=by dsimp [a];linarith only [h.1]
  have bn:0≤b:=by dsimp [b];linarith only [h.2]
  have eq:u.correction k p m= -(a*p+b*m)/2:=by dsimp [correction,a,b];ring
  have d:a+b=2*u.mean:=by dsimp [a,b];ring
  rw [eq]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left cp an,mul_le_mul_of_nonneg_left cm bn,congrArg (fun x:ℝ=>x*A) d]
  · linarith only [mul_nonneg an pw,mul_nonneg bn mw]

lemma Tilt.dual {u:Tilt} {k C:ℝ} (up:0≤u.plus) (um:0≤u.minus)
    (kp:0<k) (ku:k≤1/2) (cp:0≤C) (valid:0<u.unit k) :
    let A:=C*(1+u.mean)/u.unit k
    let s:=1/k+u.mean*A
    let d:=k*u.skew/(1-k)*A
    0≤(s+d)/2 ∧ 0≤(s-d)/2 ∧ A+(s+d)/2+(s-d)/2=u.cost k C := by
  intro A s d
  have pos:0<1-k:=by linarith
  have sn:0≤u.mean:=(abs_nonneg _).trans (u.balance up um)
  have ap:0≤A:=div_nonneg (mul_nonneg cp (by linarith)) valid.le
  have range:=abs_le.mp (u.balance up um)
  have h:k*u.skew/(1-k)∈Set.Icc (-u.mean) u.mean:=by
    rw [Set.mem_Icc,le_div_iff₀ pos,div_le_iff₀ pos]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left range.1 kp.le,
      mul_le_mul_of_nonneg_left range.2 kp.le,mul_le_mul_of_nonneg_right ku sn]
  refine ⟨?_,?_,?_⟩
  · dsimp only [s,d];nlinarith only [mul_le_mul_of_nonneg_right h.1 ap,one_div_nonneg.mpr kp.le]
  · dsimp only [s,d];nlinarith only [mul_le_mul_of_nonneg_right h.2 ap,one_div_nonneg.mpr kp.le]
  · dsimp only [A,s,cost];ring

lemma tilt_range {S y z:ℝ} (sp:2≤S) (yl:0≤y) (zl:0≤z) (yu:y≤S) (zu:z≤S) :
    let u:=tilt S y z
    1/(2*S)≤u.plus ∧ u.plus≤1/S ∧ 1/(2*S)≤u.minus ∧ u.minus≤1/S := by
  intro u
  have pos:0<S:=by linarith
  exact ⟨one_div_le_one_div_of_le (by positivity) (by change S+y≤2*S;linarith),
    one_div_le_one_div_of_le pos (by change S≤S+y;linarith),
    one_div_le_one_div_of_le (by positivity) (by change S+z≤2*S;linarith),
    one_div_le_one_div_of_le pos (by change S≤S+z;linarith)⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension

namespace LongTails.Proofs.SeparableLogisticPairExtension

open scoped RealInnerProductSpace
noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def extend {n : ℕ} (x : Space n) (s t : ℝ) : Space (n+2) :=
  WithLp.toLp 2 (Fin.cons s (Fin.cons t (fun i => x i)))

lemma extend_dot {n : ℕ} (x y : Space n) (s t a b : ℝ) :
    ⟪extend x s t,extend y a b⟫=s*a+t*b+⟪x,y⟫ := by
  simp [extend,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

def lifted {n : ℕ} (u : Tilt) (k : ℝ) (x : Space n) :=
  extend (Real.sqrt (u.unit k) • x) (-Real.sqrt k*u.mean) (-(k*u.skew)/Real.sqrt (1-k))

def extra (n : ℕ) (k e : ℝ) := extend (0 : Space n) (Real.sqrt k) (e*Real.sqrt (1-k))

lemma lifted_dot {n : ℕ} (u : Tilt) {k : ℝ} (kp : 0≤k) (ku : k<1)
    (valid : 0≤u.unit k) (x y : Space n) :
    ⟪lifted u k x,lifted u k y⟫=u.unit k*⟪x,y⟫+(1-u.unit k) := by
  rw [lifted,lifted,extend_dot,real_inner_smul_left,real_inner_smul_right]
  have hn:=Real.sqrt_pos.mpr (sub_pos.mpr ku)
  have hs:=Real.sq_sqrt (sub_nonneg.mpr ku.le)
  rw [div_mul_div_comm,←sq (Real.sqrt (1-k)),hs]
  have eq:(Real.sqrt k)^2=k:=Real.sq_sqrt kp
  have su:=(Real.sq_sqrt valid)
  have corr:1-u.unit k=k*u.mean^2+k^2*u.skew^2/(1-k):=by unfold Tilt.unit;ring
  rw [corr]
  linear_combination (u.mean^2)*eq+⟪x,y⟫*su

lemma lifted_extra {n : ℕ} (u : Tilt) {k : ℝ} (kp : 0≤k) (ku : k<1)
    (x : Space n) (e : ℝ) :
    ⟪lifted u k x,extra n k e⟫= -k*(u.mean+e*u.skew) := by
  rw [lifted,extra,extend_dot,inner_zero_right,add_zero]
  have hn:Real.sqrt (1-k)≠0:=(Real.sqrt_pos.mpr (sub_pos.mpr ku)).ne'
  have sq:=Real.sq_sqrt kp
  have cancel: (-(k*u.skew)/Real.sqrt (1-k))*(e*Real.sqrt (1-k))= -(k*u.skew)*e:=by
    field_simp
  rw [cancel]
  linear_combination -u.mean*sq

lemma extra_dot (n : ℕ) {k : ℝ} (kp : 0≤k) (ku : k≤1) (e f : ℝ) :
    ⟪extra n k e,extra n k f⟫=k+e*f*(1-k) := by
  rw [extra,extra,extend_dot,inner_zero_right,add_zero]
  linear_combination Real.sq_sqrt kp + e*f*Real.sq_sqrt (sub_nonneg.mpr ku)

def plusRead (u : Tilt) (k S P M : ℝ) := P+(2*k-1)*M-k*u.plus*S
def minusRead (u : Tilt) (k S P M : ℝ) := (2*k-1)*P+M-k*u.minus*S
def oldRead (u : Tilt) (k S P M g : ℝ) :=
  u.unit k*g+(1-u.unit k)*S-k*u.plus*P-k*u.minus*M

lemma score (u : Tilt) {k : ℝ} (ku : k<1) (S P M g : ℝ) :
    oldRead u k S P M g =
      u.unit k*g+u.correction k (plusRead u k S P M) (minusRead u k S P M) := by
  unfold oldRead Tilt.correction plusRead minusRead Tilt.unit Tilt.mean Tilt.skew
  field_simp [(sub_pos.mpr ku).ne']
  ring

lemma witness (u : Tilt) {k C : ℝ} (kp : 0<k) (ku : k<1) (valid : 0<u.unit k) :
    let a:=(1+u.mean)/u.unit k
    let A:=C*a
    let s:=1/k+u.mean*A
    let d:=k*u.skew/(1-k)*A
    let P:=(s+d)/2
    let M:=(s-d)/2
    plusRead u k A P M=1 ∧ minusRead u k A P M=1 ∧ oldRead u k A P M a=1 := by
  intro a A s d P M
  have eqs:plusRead u k A P M=1 ∧ minusRead u k A P M=1 := by
    dsimp only [plusRead,minusRead,P,M,s,d,Tilt.mean,Tilt.skew]
    constructor <;> field_simp [kp.ne',(sub_pos.mpr ku).ne'] <;> ring
  refine ⟨eqs.1,eqs.2,?_⟩
  rw [score u ku,eqs.1,eqs.2]
  dsimp only [a,Tilt.correction]
  field_simp [valid.ne',(sub_pos.mpr ku).ne']
  ring

end
end LongTails.Proofs.SeparableLogisticPairExtension

namespace LongTails.Proofs.SeparableLogisticPairExtension

noncomputable section

def adjust (u : Tilt) (C c k : ℝ) := 1/(c-C*(1+u.mean)^2/u.unit k)

lemma priceBox {k c C : ℝ} {u : Tilt} (c8 : 8≤c) (cheap : 16*C≤c) (cp : 0≤C)
    (range : k∈Set.Icc (1/c) (2/c)) (p : u.plus∈Set.Icc (0:ℝ) 1)
    (m : u.minus∈Set.Icc (0:ℝ) 1) :
    0<k ∧ k≤1/4 ∧ 1/2≤u.unit k ∧ u.unit k≤1 ∧ adjust u C c k∈Set.Icc (1/c) (2/c) := by
  have pos : 0<c:=by linarith
  have kp : 0<k:=(one_div_pos.mpr pos).trans_le range.1
  have ku : k≤1/4:=range.2.trans ((div_le_iff₀ pos).mpr (by linarith))
  have dp:0<1-k:=by linarith
  have a : u.mean∈Set.Icc (0:ℝ) 1:=by
    dsimp [Tilt.mean];constructor <;> linarith only [p.1,p.2,m.1,m.2]
  have d:=abs_le.mp ((u.balance p.1 m.1).trans a.2)
  have ds:=sq_le_sq' d.1 d.2
  have asq:=sq_le_sq' (a:=u.mean) (by linarith only [a.1] : -(1:ℝ)≤u.mean) a.2
  have sec : k^2*u.skew^2/(1-k)≤k := by
    rw [div_le_iff₀ dp]
    nlinarith only [mul_le_mul_of_nonneg_left ds (sq_nonneg k),mul_le_mul_of_nonneg_left ku kp.le]
  have fit : 1/2≤u.unit k := by
    dsimp only [Tilt.unit]
    nlinarith only [sec,mul_le_mul_of_nonneg_left asq kp.le,ku]
  have high : u.unit k≤1 := by
    dsimp only [Tilt.unit]
    linarith only [mul_nonneg kp.le (sq_nonneg u.mean),div_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg u.skew)) dp.le]
  have unitpos : 0<u.unit k:=by linarith
  let E:=C*(1+u.mean)^2/u.unit k
  have ep : 0≤E:=div_nonneg (mul_nonneg cp (sq_nonneg _)) unitpos.le
  have top : (1+u.mean)^2≤(2:ℝ)^2:=sq_le_sq' (by linarith only [a.1]) (by linarith only [a.2])
  have bound : E≤8*C := by
    apply (div_le_iff₀ unitpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left top cp,mul_le_mul_of_nonneg_right fit cp]
  have room : 0<c-E:=by linarith only [bound,cheap,pos]
  refine ⟨kp,ku,fit,high,?_,?_⟩
  · exact one_div_le_one_div_of_le room (by linarith only [ep])
  · change 1/(c-E)≤2/c
    rw [div_le_div_iff₀ room pos];linarith only [cheap,bound]

lemma narrowPriceBox {k c C : ℝ} {u : Tilt} (c8 : 8≤c) (cheap : 1024*C≤c) (cp : 0≤C)
    (range : k∈Set.Icc (1/c) (101/(100*c))) (p : u.plus∈Set.Icc (0:ℝ) 1)
    (m : u.minus∈Set.Icc (0:ℝ) 1) :
    adjust u C c k∈Set.Icc (1/c) (101/(100*c)) := by
  have pos : 0<c:=by linarith
  have ku : k≤2/c:=range.2.trans ((div_le_div_iff₀ (by positivity) pos).mpr (by linarith))
  obtain ⟨_,_,fit,_,upd,_⟩:=priceBox c8 (by linarith only [cheap,cp]) cp ⟨range.1,ku⟩ p m
  refine ⟨upd,?_⟩
  have unitpos : 0<u.unit k:=by linarith
  have a : u.mean∈Set.Icc (0:ℝ) 1:=by
    dsimp [Tilt.mean];constructor <;> linarith only [p.1,p.2,m.1,m.2]
  have top : (1+u.mean)^2≤(2:ℝ)^2:=sq_le_sq' (by linarith only [a.1]) (by linarith only [a.2])
  let E:=C*(1+u.mean)^2/u.unit k
  have bound : E≤8*C := by
    apply (div_le_iff₀ unitpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left top cp,mul_le_mul_of_nonneg_right fit cp]
  have room : 0<c-E:=by linarith only [cheap,bound,pos,cp]
  change 1/(c-E)≤101/(100*c)
  rw [div_le_div_iff₀ room (by positivity)]
  linarith only [cheap,bound,cp]

lemma costAtFix {k c C : ℝ} {u : Tilt} (kp : 0<k) (h : k=adjust u C c k) :
    u.cost k C=c := by
  let E:=C*(1+u.mean)^2/u.unit k
  have he : c-E≠0 := by
    intro z
    change k=1/(c-E) at h
    simp only [z,div_zero] at h
    linarith
  have eq : k*(c-E)=1:=(eq_div_iff he).mp h
  have recip : 1/k=c-E := (div_eq_iff kp.ne').mpr (by linarith only [eq, mul_comm k (c-E)])
  dsimp only [Tilt.cost];rw [recip];change c-E+E=c;ring

end
end LongTails.Proofs.SeparableLogisticPairExtension

namespace LongTails.Proofs.SeparableLogisticPairExtension

open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticInstances (radius_of_witness margin_of_barycenter)
open scoped RealInnerProductSpace
noncomputable section

def join {n : ℕ} {X : Type*} (p m : X) (f : Fin n → X) : Fin (n+2) → X :=
  Fin.cons p (Fin.cons m f)

def rows {n : ℕ} (u : Tilt) (k : ℝ) (x : Fin n→Space n) :=
  join (extra n k 1) (extra n k (-1)) (fun i=>lifted u k (x i))

def readVec {n d : ℕ} (x : Fin n→Space d) (z : Fin n→ℝ) (i : Fin n) :=
  ⟪∑j,z j • x j,x i⟫

lemma join_sum {n : ℕ} {X : Type*} [AddCommMonoid X] (p m : X) (f : Fin n→X) :
    ∑i,join p m f i=p+m+∑i,f i := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [join,add_assoc]

lemma read_split {n : ℕ} (u : Tilt) {k : ℝ} (kp : 0≤k) (ku : k<1) (unit : 0≤u.unit k)
    (x : Fin n→Space n) (z : Fin n→ℝ) (p m : ℝ) :
    let S:=∑i,z i
    readVec (rows u k x) (join p m z)=join (plusRead u k S p m) (minusRead u k S p m)
      (fun i=>oldRead u k S p m (readVec x z i)) := by
  intro S
  have pm : u.mean+(1:ℝ)*u.skew=u.plus:=by dsimp [Tilt.mean,Tilt.skew];ring
  have mm : u.mean+(-1:ℝ)*u.skew=u.minus:=by dsimp [Tilt.mean,Tilt.skew];ring
  have ip (e : ℝ) (j : Fin n) : ⟪extra n k e,lifted u k (x j)⟫= -k*(u.mean+e*u.skew) := by
    rw [real_inner_comm,lifted_extra u kp ku]
  funext i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun v=>?_) j) i
  · simp only [readVec,inner_add_left,sum_inner,real_inner_smul_left,rows,join,Fin.cons_zero,
      Fin.sum_univ_succ,Fin.cons_succ,lifted_extra u kp ku,extra_dot n kp ku.le,pm,←Finset.sum_mul]
    dsimp only [plusRead,S];ring
  · simp only [readVec,inner_add_left,sum_inner,real_inner_smul_left,rows,join,Fin.cons_zero,
      Fin.sum_univ_succ,Fin.cons_succ,lifted_extra u kp ku,extra_dot n kp ku.le,mm,←Finset.sum_mul]
    dsimp only [minusRead,S];ring
  · simp only [readVec,inner_add_left,sum_inner,real_inner_smul_left,rows,join,Fin.cons_zero,
      Fin.sum_univ_succ,Fin.cons_succ,ip,pm,mm,lifted_dot u kp ku unit]
    have expand : ∑i,z i*(u.unit k*⟪x i,x v⟫+(1-u.unit k))=
        u.unit k*(∑i,z i*⟪x i,x v⟫)+(∑i,z i)*(1-u.unit k) := by
      rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i _;ring
    rw [expand];dsimp only [oldRead,S];ring

def factors {n : ℕ} (u : Tilt) (k C : ℝ) (f : Fin n→ℝ) :=
  let a:=(1+u.mean)/u.unit k
  let A:=C*a
  let s:=1/k+u.mean*A
  let d:=k*u.skew/(1-k)*A
  join ((s+d)/2) ((s-d)/2) (fun i=>a*f i)

lemma separation {n : ℕ} (u : Tilt) {k C : ℝ} (kp : 0<k) (ku : k≤1/2) (cp : 0≤C)
    (up : 0≤u.plus) (um : 0≤u.minus) (unit : 0<u.unit k) (x : Fin n→Space n) (f : Fin n→ℝ)
    (nn : ∀i,0≤f i) (sm : ∑i,f i=C) (rd : ∀i,readVec x f i=1) :
    let z:=factors u k C f
    (∀i,0≤z i) ∧ (∑i,z i)=u.cost k C ∧ ∀i,readVec (rows u k x) z i=1 := by
  intro z
  let a:=(1+u.mean)/u.unit k
  let A:=C*a
  let s:=1/k+u.mean*A
  let d:=k*u.skew/(1-k)*A
  let p:=(s+d)/2
  let m:=(s-d)/2
  have defn : z=join p m (fun i=>a*f i):=rfl
  have h:=u.dual up um kp ku cp unit
  have eq : C*(1+u.mean)/u.unit k=A:=by dsimp only [A,a];ring
  dsimp only at h
  rw [eq] at h
  have pos : 0≤a := div_nonneg (by dsimp [Tilt.mean];linarith) unit.le
  have sum : (∑i,a*f i)=A:=by rw [←Finset.mul_sum,sm];exact mul_comm ..
  have scaled (i : Fin n) : readVec x (fun j=>a*f j) i=a:=by
    calc
      _ = a*readVec x f i := by
        simp only [readVec,sum_inner,real_inner_smul_left,Finset.mul_sum,mul_assoc]
      _ = a := by rw [rd,mul_one]
  rw [defn]
  refine ⟨fun i=>Fin.cases h.1 (fun j=>Fin.cases h.2.1 (fun t=>mul_nonneg pos (nn t)) j) i,?_,?_⟩
  · rw [join_sum,sum];change p+m+A=u.cost k C
    have paid : A+p+m=u.cost k C:=h.2.2
    linarith only [paid]
  · intro i
    have ku' : k<1:=by linarith
    rw [read_split u kp.le ku' unit.le x]
    simp only [sum,scaled]
    have ok:=witness u (C:=C) kp ku' unit
    exact Fin.cases ok.1 (fun j=>Fin.cases ok.2.1 (fun _=>ok.2.2) j) i

end
end LongTails.Proofs.SeparableLogisticPairExtension

namespace LongTails.Proofs.SeparableLogisticPairExtension

open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticInstances (radius_of_witness margin_of_barycenter)
open scoped RealInnerProductSpace
noncomputable section

lemma norms {n : ℕ} (u : Tilt) {k : ℝ} (kp : 0≤k) (ku : k<1) (unit : 0≤u.unit k)
    (x : Fin n→Space n) (bound : ∀i,‖x i‖≤1) :
    (∀i,‖rows u k x i‖≤1) ∧ ‖rows u k x 0‖=1 := by
  have new (e : ℝ) (h : e*e=1) : ‖extra n k e‖=1 := by
    have eq:=extra_dot n kp ku.le e e
    rw [real_inner_self_eq_norm_sq,h] at eq
    nlinarith only [eq,norm_nonneg (extra n k e),sq_nonneg (‖extra n k e‖-1)]
  have old (i : Fin n) : ‖lifted u k (x i)‖≤1 := by
    have eq:=lifted_dot u kp ku unit (x i) (x i)
    simp only [real_inner_self_eq_norm_sq] at eq
    have xs : ‖x i‖^2≤(1:ℝ)^2:=sq_le_sq' (by linarith only [norm_nonneg (x i)]) (bound i)
    nlinarith only [eq,mul_le_mul_of_nonneg_left xs unit,sq_nonneg (‖lifted u k (x i)‖-1)]
  exact ⟨fun i=>Fin.cases (new 1 (by norm_num)).le (fun j=>Fin.cases (new (-1) (by norm_num)).le old j) i,new 1 (by norm_num)⟩

def index {p : Params} {n : ℕ} (hn : (p.n:ℕ)=n+2) : Fin (n+2) ≃ Fin p.n := finCongr hn.symm

def embed {p : Params} {n : ℕ} (hn : (p.n:ℕ)=n+2) : Space (n+2) →ₗᵢ[ℝ] Point p :=
  SeparableLogisticReplication.embed (p:=⟨⟨n+2,by omega⟩,0,0,0⟩) (index hn).toEmbedding

def data {p : Params} {n : ℕ} (hn : (p.n:ℕ)=n+2) (r : Fin (n+2)→Space (n+2)) : Data p :=
  ⟨fun i=>p.R • embed hn (r ((index hn).symm i)),fun _=>true⟩

lemma signed_data {p : Params} {n : ℕ} (hn : (p.n:ℕ)=n+2) (r : Fin (n+2)→Space (n+2)) (i : Fin p.n) :
    signed (data hn r) i=p.R • embed hn (r ((index hn).symm i)) := rfl

lemma realized {p : Params} {n : ℕ} (hn : (p.n:ℕ)=n+2) (u : Tilt) {k C g : ℝ}
    (kp : 0<k) (ku : k≤1/2) (cp : 0≤C) (up : 0≤u.plus) (um : 0≤u.minus) (unit : 0<u.unit k)
    (x : Fin n→Space n) (f : Fin n→ℝ) (nn : ∀i,0≤f i) (sm : ∑i,f i=C)
    (rd : ∀i,readVec x f i=1) (bound : ∀i,‖x i‖≤1)
    (gp : 0<g) (rp : 0<p.R) (actual : p.R*g=p.γ) (fee : u.cost k C*g^2=1) :
    margin (data hn (rows u k x))=p.γ ∧ radius (data hn (rows u k x))=p.R := by
  let r:=rows u k x
  let q:=factors u k C f
  let z:=∑i,q i • r i
  obtain ⟨non,paid,reads⟩:=separation u kp ku cp up um unit x f nn sm rd
  change ∀i,0≤q i at non
  change ∑i,q i=u.cost k C at paid
  change ∀i,⟪z,r i⟫=1 at reads
  have zs:‖z‖^2=u.cost k C:=by
    rw [←real_inner_self_eq_norm_sq,show ⟪z,z⟫=⟪z,∑i,q i • r i⟫ from rfl,inner_sum]
    simp only [real_inner_smul_right,reads,mul_one];exact paid
  have one:‖g • embed hn z‖=1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos gp,LinearIsometry.norm_map]
    nlinarith only [fee,congrArg (fun t:ℝ=>t*g^2) zs,mul_nonneg gp.le (norm_nonneg z)]
  obtain ⟨fit,eq⟩:=norms u kp.le (ku.trans_lt (by norm_num)) unit.le x bound
  constructor
  · rw [←actual]
    apply margin_of_barycenter _ (g • embed hn z) (index hn) (fun i=>g^2*q i) (mul_nonneg rp.le gp.le) one
    · intro i
      rw [signed_data,real_inner_smul_left,real_inner_smul_right,LinearIsometry.inner_map_map]
      change p.R*g≤g*(p.R*⟪z,r _⟫)
      rw [reads];ring_nf;exact le_rfl
    · intro i;exact mul_nonneg (sq_nonneg g) (non i)
    · rw [←Finset.mul_sum,paid,mul_comm,fee]
    · simp only [signed_data,Equiv.symm_apply_apply,smul_smul]
      have sc (i : Fin (n+2)) : (g^2*q i*p.R) • embed hn (r i)=(p.R*g^2) • embed hn (q i • r i):=by
        rw [map_smul,smul_smul];congr 1;ring
      change ∑i,(g^2*q i*p.R) • embed hn (r i)=(p.R*g*g) • embed hn z
      simp only [sc,←Finset.smul_sum,←map_sum];congr 1;ring
  · apply radius_of_witness _ _ (index hn 0)
    · change p.R≤‖p.R • embed hn (r ((index hn).symm (index hn 0)))‖
      rw [Equiv.symm_apply_apply,norm_smul,LinearIsometry.norm_map,Real.norm_eq_abs,abs_of_pos rp,show ‖r 0‖=1 from eq,mul_one]
    · intro i
      change ‖p.R • embed hn (r _)‖≤p.R
      rw [norm_smul,LinearIsometry.norm_map,Real.norm_eq_abs,abs_of_pos rp]
      exact mul_le_of_le_one_right rp.le (fit _)

end
end LongTails.Proofs.SeparableLogisticPairExtension

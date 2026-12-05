import LongTails.Proofs.SeparableLogisticOneLink.Geometry
import LongTails.Proofs.SeparableLogisticOneLink.Scales
import LongTails.Proofs.SeparableLogisticOneLink.Sweeps
import LongTails.Proofs.SeparableLogisticOneLink.Dates

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkGram (weighted)
open Shooting (Cube ContinuousModel gates)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedStages (Timing)
variable {K P J:ℕ} {τ t:ℝ}
noncomputable section

def slope (N j:ℝ) (x:Cube K P J τ t):=OneLinkScale.slope N j (Shooting.launch x true) (Shooting.launch x false)
def baseFee (δ r N j:ℝ) (x:Cube K P J τ t):=
  weighted (Shooting.projected δ r x) (1+slope N j x) (3-17*slope N j x/8)
def multiplier (δ r N j c:ℝ) (x:Cube K P J τ t):=baseFee δ r N j x/(c-j)
def physical (δ r N j:ℝ) (x:Cube K P J τ t):Model K P J:=
  let v:=slope N j x
  let b:=v/j
  ⟨δ,r,N/2,1/j,b,(-2+17*v/8)/j,b*(Shooting.launch x true-Shooting.launch x false)/N,gates x⟩

lemma slope_cont {N j:ℝ} (hn:100≤N):
    Continuous (slope (K:=K) (P:=P) (J:=J) (τ:=τ) (t:=t) N j):=by
  have co (s:Bool):Continuous (fun x:Cube K P J τ t=>Shooting.launch x s):=
    (continuous_apply _).comp continuous_subtype_val
  unfold slope OneLinkScale.slope
  apply Continuous.div continuous_const
  · exact continuous_const.add (continuous_const.mul ((co true).add (co false)))
  · intro x;linarith only [(Shooting.launch_range x true).1,(Shooting.launch_range x false).1,hn]

lemma mult_cont {δ r N j c:ℝ} (S:Scale δ r (N/2)) (T:Timing δ τ P K) (hn:100≤N):
    Continuous (multiplier (K:=K) (P:=P) (J:=J) (t:=t) δ r N j c (τ:=τ)):=by
  let X:=Cube K P J τ t
  have coord (i:Shooting.Axis K P J):Continuous (fun x:X=>x.val i):=(continuous_apply _).comp continuous_subtype_val
  have cb:Continuous (fun x:X=>(gates x).source.β):=coord _
  have ck:Continuous (fun x:X=>(gates x).source.κ):=coord _
  have fb:Continuous (fun x:X=>(Shooting.projected δ r x).b):=continuous_const.add (continuous_const.mul cb)
  have fk:Continuous (fun x:X=>(Shooting.projected δ r x).k):=continuous_const.add (continuous_const.mul ck)
  have fa:Continuous (fun x:X=>(Shooting.projected δ r x).a):=continuous_const
  have fs:Continuous (fun x:X=>(Shooting.projected δ r x).s):=
    continuous_const.mul (((continuous_const.add fb).add (fk.mul (continuous_const.add fa))).pow 2)
  have nz (x:X):(Shooting.projected δ r x).s≠0:=by
    have q:=(Shooting.gateFit x T.noise.le).core
    have u:=(S.bounds q.1 q.2.1).2.1
    change 46/100≤(Shooting.projected δ r x).s*(N/2) at u
    intro z; rw [z,zero_mul] at u;norm_num at u
  have v:Continuous (fun x:X=>slope N j x):=slope_cont hn
  have s:Continuous (fun x:X=>1+slope N j x):=continuous_const.add v
  have a:Continuous (fun x:X=>1+(Shooting.projected δ r x).a*(1+slope N j x)):=continuous_const.add (fa.mul s)
  have u:Continuous (fun x:X=>3-17*slope N j x/8):=continuous_const.sub ((continuous_const.mul v).div_const _)
  exact (((s.pow 2).add ((a.pow 2).div_const (1-(1-δ)^2))).add ((((u.add (s.mul fb)).add (fk.mul a)).pow 2).div fs nz)).div_const (c-j)

lemma physical_cont {δ r N j:ℝ} (S:Scale δ r (N/2)) (T:Timing δ τ P K) (hn:100≤N) (hj:100≤j):
    ContinuousModel (fun x:Cube K P J τ t=>physical δ r N j x):=by
  let X:=Cube K P J τ t
  have coord (i:Shooting.Axis K P J):Continuous (fun x:X=>x.val i):=(continuous_apply _).comp continuous_subtype_val
  have y (s:Bool):Continuous (fun x:X=>Shooting.launch x s):=coord _
  have v:Continuous (fun x:X=>slope N j x):=slope_cont hn
  have u:Continuous (fun x:X=> -2+17*slope N j x/8):=continuous_const.add ((continuous_const.mul v).div_const _)
  have jp:0<j:=by linarith
  refine ⟨continuous_const,v.div_const _,u.div_const _,(((v.div_const _).mul ((y true).sub (y false))).div_const _),
    fun _=>one_div_pos.mpr jp,fun x=>?_,fun k a=>Shooting.weightContinuous S T k a,
    fun k=>⟨coord _,coord _⟩,fun k s i plus=>coord _⟩
  change 1/j<1;rw [div_lt_iff₀ jp];linarith

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open Shooting (Cube Axis gates launch)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedStages (Timing)
open SeparableLogisticMixedPivots (lower)
open OneLinkVisits (label)
variable {K P J:ℕ} {τ t:ℝ}
noncomputable section
def subentry (f:SeparableLogisticMixedEpoch.Frame) (i l:Fin 5):ℝ:=
  if hi:i.val<3 then if hl:l.val<3 then SeparableLogisticMixedRows.gram f ⟨i.val,hi⟩ ⟨l.val,hl⟩ else 0 else 0
def matrix (δ r N j c:ℝ) (x:Cube K P J τ t) (i l:Fin 5):=
  let w:=physical δ r N j x
  let s:=OneLinkGram.slow (slope N j x) (-2+17*slope N j x/8)
  let a:=OneLinkGram.tilt w.Kx w.h
  multiplier δ r N j c x*subentry (Shooting.projected δ r x) i l+w.Kx*s i*s l+a i*a l/(1-w.Kx)
def amount (w:Model K P J):Mark K P J→ℝ
  | .half=>1/2
  | .sat h=>if h then 1 else 0
  | .gate p=>OneLink.weight w p
def score (δ r j c:ℝ) (N m:ℤ) (burn:ℕ) (x:Cube K P J τ t) (d:ℕ) (i:Fin 5):=
  ∑z∈Finset.range d,∑l:Fin 5,amount (physical δ r N j x) (label N m burn z l)*matrix δ r N j c x l i
def err (δ r j c B:ℝ) (N m:ℤ) (burn:ℕ) (x:Cube K P J τ t) (p:Pivot K P J):=
  let a:=OneLinkVisits.address burn p
  ghost B t (fun z i=>(label (K:=K) (P:=P) (J:=J) N m burn z i).tail)
    (matrix δ r N j c x) (score δ r j c N m burn x) a.1 a.2

lemma matrix_cont {δ r N j c:ℝ} (S:Scale δ r (N/2)) (T:Timing δ τ P K) (hn:100≤N) (hj:100≤j) (i l:Fin 5):
    Continuous (fun x:Cube K P J τ t=>matrix δ r N j c x i l):=by
  let X:=Cube K P J τ t
  have cw:=physical_cont (J:=J) (t:=t) S T hn hj
  have coord (i:Axis K P J):Continuous (fun x:X=>x.val i):=(continuous_apply _).comp continuous_subtype_val
  have v:Continuous (fun x:X=>slope N j x):=slope_cont hn
  have u:Continuous (fun x:X=> -2+17*slope N j x/8):=continuous_const.add ((continuous_const.mul v).div_const _)
  have fa:Continuous (fun x:X=>(Shooting.projected δ r x).a):=continuous_const
  have fb:Continuous (fun x:X=>(Shooting.projected δ r x).b):=continuous_const.add (continuous_const.mul (coord (.inl 0)))
  have fk:Continuous (fun x:X=>(Shooting.projected δ r x).k):=continuous_const.add (continuous_const.mul (coord (.inl 1)))
  have fs:Continuous (fun x:X=>(Shooting.projected δ r x).s):=
    continuous_const.mul (((continuous_const.add fb).add (fk.mul (continuous_const.add fa))).pow 2)
  have fm:Continuous (fun x:X=>(Shooting.projected δ r x).m):=continuous_const.sub (fa.pow 2)
  have fd:Continuous (fun x:X=>(Shooting.projected δ r x).d):=(fa.mul fb).sub (fk.mul fm)
  have fz:Continuous (fun x:X=>(Shooting.projected δ r x).z):=(((fb.pow 2).add ((fk.pow 2).mul fm)).add fs)
  have old:Continuous (fun x:X=>subentry (Shooting.projected δ r x) i l):=by
    fin_cases i <;> fin_cases l <;> first | exact continuous_const | exact fa.neg | exact fb.neg | exact fd | exact fz
  have sl (k:Fin 5):Continuous (fun x:X=>OneLinkGram.slow (slope N j x) (-2+17*slope N j x/8) k):=by
    fin_cases k <;> first | exact v.neg | exact u | exact continuous_const
  have sf (k:Fin 5):Continuous (fun x:X=>OneLinkGram.tilt (physical δ r N j x).Kx (physical δ r N j x).h k):=by
    fin_cases k <;> first | exact continuous_const | exact cw.h | exact continuous_const.sub cw.kx | exact (continuous_const.sub cw.kx).neg
  exact ((((mult_cont S T hn).mul old).add ((cw.kx.mul (sl i)).mul (sl l))).add (((sf i).mul (sf l)).div_const (1-1/j)))

lemma score_cont {δ r j c:ℝ} {N m:ℤ} (S:Scale δ r ((N:ℝ)/2)) (T:Timing δ τ P K) (hn:100≤(N:ℝ)) (hj:100≤j) (burn d:ℕ) (i:Fin 5):
    Continuous (fun x:Cube K P J τ t=>score δ r j c N m burn x d i):=by
  apply continuous_finsetSum;intro z _
  apply continuous_finsetSum;intro l _
  apply Continuous.mul _ (matrix_cont S T hn hj l i)
  have cw:=physical_cont (J:=J) (t:=t) S T hn hj
  cases label (K:=K) (P:=P) (J:=J) N m burn z l with
  | half=>exact continuous_const
  | sat h=>exact continuous_const
  | gate p=>exact OneLink.weight_cont cw p

lemma err_cont {δ r j c B:ℝ} {N m:ℤ} (S:Scale δ r ((N:ℝ)/2)) (T:Timing δ τ P K) (hn:100≤(N:ℝ)) (hj:100≤j) (burn:ℕ) (p:Pivot K P J):
    Continuous (fun x:Cube K P J τ t=>err δ r j c B N m burn x p):=
  ghost_continuous B t _ _ _ (matrix_cont S T hn hj) (score_cont S T hn hj burn) _ _

lemma entry_eq (f:SeparableLogisticMixedEpoch.Frame) (hm:0≤f.m) (hs:0≤f.s) (i l:Fin 5):
    subentry f i l=inner ℝ (OneLinkGram.old f i) (OneLinkGram.old f l):=by
  have norm (k:Fin 3):‖SeparableLogisticMixedRows.row f k‖^2=SeparableLogisticMixedRows.gram f k k:=by
    rw [←real_inner_self_eq_norm_sq,SeparableLogisticMixedRows.row_gram f hm hs]
  fin_cases i <;> fin_cases l <;> simp [OneLinkGram.old,subentry,SeparableLogisticMixedRows.row_gram f hm hs,norm]

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open Shooting (Cube Axis gates)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedStages (Timing)
open SeparableLogisticMixedPivots (lower)
open SeparableLogisticThreeSampleTime (epochs pairs noise)
noncomputable section

def resolution (N j:ℝ):=(10:ℝ)^150*N^2*j
abbrev X (δ N j:ℝ):=Cube (epochs δ) (pairs δ 16384) (sweepLength j) (noise δ 16384) (1/resolution N j)

structure Hardware (δ r N j c:ℝ):Prop where
  core:Scale δ r (N/2)
  time:Timing δ (noise δ 16384) (pairs δ 16384) (epochs δ)
  size:100≤N
  sweep:1000≤j
  fit:j≤N
  raw:(10:ℝ)^100≤N*j
  cap:2*j≤c
  pitch:1000≤c*δ ∧ c*δ≤10^7
  calibrated:δ*(107*N+1)=1

variable {δ r N j c:ℝ}
lemma hardware (D:Hardware δ r N j c) (x:X δ N j):
    let w:=physical δ r N j x
    let V:=slope N j x
    let L:=multiplier δ r N j c x
    let Q:=resolution N j
    let τ:=noise δ 16384
    let m:=lower δ (pairs δ 16384)
    1/(10:ℝ)^9≤L ∧ L≤1/2 ∧ 4≤Q ∧ 64/Q≤w.b^2*m/8192 ∧ 12*V*w.b≤L*τ ∧ 16/Q≤L*τ ∧
    512*(OneLinkScale.factor N j:ℝ)*8*δ≤1 ∧ OneLink.Window w τ (1/Q) :=by
  intro w V L Q τ m
  let S:=D.core
  let T:=D.time
  have jp:0<j:=by linarith only [D.sweep]
  have np:0<N:=by linarith only [D.size]
  have zn:=Shooting.launch_range x true
  have zm:=Shooting.launch_range x false
  have res:=OneLinkScale.resources D.size jp D.fit D.raw zn zm
  have vp:0<V:=res.1
  have vs:V≤1/100:=res.2.1
  have inside:=(Shooting.gateFit x T.noise.le).core

  let e:=OneLinkGram.feeInterval S inside.1 inside.2.1 vp.le vs
  have l:=OneLinkGram.feeScale S.pos jp D.cap D.pitch e.1 e.2
  change 1/(10:ℝ)^9≤L ∧ L≤1/2 at l
  have ht:=OneLinkScale.actualHeat D.size (by linarith only [D.sweep]) D.fit D.raw zn zm S.pos S.tiny D.calibrated l.1
  change 64/Q≤w.b^2*m/8192 ∧ 12*V*w.b≤L*τ ∧ 16/Q≤L*τ ∧ 512*(OneLinkScale.factor N j:ℝ)*8*δ≤1 at ht
  have qp:0<Q:=by dsimp [Q,resolution];positivity
  have Q4:4≤Q:=by
    have h:N^2*j≥1000:=by nlinarith only [mul_le_mul_of_nonneg_left D.raw np.le,D.size]
    dsimp [Q,resolution];linarith only [h]
  have kp:0<w.Kx:=one_div_pos.mpr jp
  have ku:w.Kx≤1/10:=by change 1/j≤1/10;rw [div_le_div_iff₀ jp (by norm_num)];linarith only [D.sweep]
  have bp:0<w.b:=div_pos vp jp
  have k:100*w.b≤w.Kx:=by change 100*(V/j)≤1/j;rw [←mul_div_assoc,div_le_div_iff_of_pos_right jp];linarith only [vs]
  have ub:w.b≤1:=by linarith only [ku,k]
  have hs:|w.h|≤w.b:=by
    have dif:|Shooting.launch x true-Shooting.launch x false|≤1/64:=abs_le.mpr ⟨by linarith only [zn.1,zm.2],by linarith only [zn.2,zm.1]⟩
    change |w.b*_/N|≤w.b
    rw [abs_div,abs_of_pos np,abs_mul,abs_of_pos bp,div_le_iff₀ np]
    exact mul_le_mul_of_nonneg_left (dif.trans (by linarith only [D.size])) bp.le
  have mid:w.g= -2*w.Kx+17*w.b/8:=by change (-2+17*V/8)/j= -2*(1/j)+17*(V/j)/8;ring
  have m0:0<m:=by
    dsimp [m,lower];positivity [S.pos,show 0<1-δ by linarith only [S.tiny]]
  have resid:65536*(1/Q)≤w.b*m:=by
    have b2:=mul_le_of_le_one_right bp.le ub
    have y:=mul_le_mul_of_nonneg_right b2 m0.le
    have h:=ht.1
    rw [show 64/Q=64*(1/Q) by ring] at h
    linarith only [h,show w.b^2*m≤w.b*m by nlinarith only [y],one_div_pos.mpr qp]
  have depth:=lengthWindow D.sweep kp (show 1≤j*w.Kx ∧ j*w.Kx≤101/100 by change 1≤j*(1/j) ∧ j*(1/j)≤101/100;rw [mul_one_div_cancel jp.ne'];norm_num)
  exact ⟨l.1,l.2,Q4,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,⟨⟨S,T,Shooting.gateFit x T.noise.le,kp,ku,bp,k,hs,rfl,(one_div_pos.mpr qp).le,resid,depth.2⟩,mid⟩⟩

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

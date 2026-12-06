import LongTails.Proofs.SeparableLogisticNestedLifts.Funding
import LongTails.Proofs.SeparableLogisticPairExtension.Geometry

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open SeparableLogisticNestedPair
noncomputable section

def carry (D:Schedule):=(D.rate^2)^D.length
def gain (D:Schedule):=D.rate*D.plus+D.minus
def profile (D:Schedule) (h:ℕ):=history (carry D) D.weight h+D.weight h
def width (D:Schedule) (α:ℝ) (h:ℕ):=α*(gain D*profile D h)

structure Variable (D:Schedule) (α:ℝ) (C:ℕ) : Prop where
  qlo : 1/2≤D.rate
  qu : D.rate≤1
  pn : 0≤D.plus
  mn : 0≤D.minus
  balanced : D.minus≤2*D.plus
  tiny : 0≤α ∧ α≤1/65536
  depth : 1/2048≤carry D ∧ carry D≤1/1024
  pos : ∀h<C,0≤D.weight h
  left : ∀h<C,∀j,D.left h j∈Set.Icc 0 (width D α h)
  right : ∀h<C,∀j,D.right h j∈Set.Icc 0 (width D α h)

variable {D:Schedule} {α:ℝ} {C:ℕ}
lemma Variable.qn (A:Variable D α C) : 0≤D.rate:=by linarith only [A.qlo]
lemma Variable.gn (A:Variable D α C) : 0≤gain D:=add_nonneg (mul_nonneg A.qn A.pn) A.mn
lemma Variable.hist (A:Variable D α C) (h:ℕ) (hc:h≤C) : 0≤history (carry D) D.weight h:=by
  induction h with
  | zero=>exact le_rfl
  | succ h ih=>exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (add_nonneg (ih (by omega)) (A.pos h (by omega)))
lemma Variable.pf (A:Variable D α C) (h:ℕ) (hc:h<C) : 0≤profile D h:=add_nonneg (A.hist h hc.le) (A.pos h hc)

lemma Variable.stopRange (A:Variable D α C) (h:ℕ) (hc:h≤C) :
    let X:=gain D*history (carry D) D.weight h
    let P:=carry D*(Y D.rate (D.stop h)-X)
    0≤P ∧ P≤2*α*gain D*history (carry D) (profile D) h := by
  dsimp only
  let ρ:=carry D
  have rp:0≤ρ:=pow_nonneg (sq_nonneg _) _
  induction h with
  | zero=>simp [Schedule.stop,Y,history]
  | succ h ih=>
    have hh:h<C:=by omega
    have W:=mul_nonneg A.tiny.1 (mul_nonneg A.gn (A.pf h hh))
    have r:=range A.qn A.qu W (D.endOfSweep h) (D.left h) (D.right h)
      (fun j=>⟨(A.left h hh j).1,(A.right h hh j).1⟩)
      (fun j=>⟨(A.left h hh j).2,(A.right h hh j).2⟩) D.length
    have split:Y D.rate (D.endOfSweep h)=Y D.rate (D.stop h)+gain D*D.weight h:=by
      dsimp [Y,Schedule.endOfSweep,addBlock,gain];ring
    change ρ*Y D.rate (D.endOfSweep h)≤Y D.rate (D.stop (h+1)) ∧
      Y D.rate (D.stop (h+1))≤ρ*Y D.rate (D.endOfSweep h)+2*width D α h*(1-ρ) at r
    rw [split] at r
    obtain ⟨lo,hi⟩:=ih hh.le
    change 0≤ρ*(Y D.rate (D.stop h)-gain D*history ρ D.weight h) at lo
    change ρ*(Y D.rate (D.stop h)-gain D*history ρ D.weight h)≤2*α*gain D*history ρ (profile D) h at hi
    change 0≤ρ*(Y D.rate (D.stop (h+1))-gain D*(ρ*(history ρ D.weight h+D.weight h))) ∧
      ρ*(Y D.rate (D.stop (h+1))-gain D*(ρ*(history ρ D.weight h+D.weight h)))≤
      2*α*gain D*(ρ*(history ρ (profile D) h+profile D h))
    have rlo:=mul_le_mul_of_nonneg_left r.1 rp
    have rhi:=mul_le_mul_of_nonneg_left r.2 rp
    change _≤ρ*(ρ*(Y D.rate (D.stop h)+gain D*D.weight h)+2*(α*(gain D*profile D h))*(1-ρ)) at rhi
    constructor <;> nlinarith only [rlo,rhi,mul_nonneg rp lo,mul_le_mul_of_nonneg_left hi rp,
      mul_nonneg W (sq_nonneg ρ)]

lemma Variable.start_lower (A:Variable D α C) {h:ℕ} (hc:h<C) (lp:0<D.length) :
    let B:=gain D*profile D h
    B≤Y D.rate (D.endOfSweep h) ∧ B/8≤(D.endOfSweep h).p := by
  intro B
  let ρ:=carry D
  let x:=history ρ D.weight h
  have rp:0<ρ:=lt_of_lt_of_le (by norm_num) A.depth.1
  obtain ⟨l,_⟩:=A.stopRange h hc.le
  have l':gain D*x≤Y D.rate (D.stop h):=by
    have t:=nonneg_of_mul_nonneg_right l rp
    linarith only [t]
  have mg:(D.stop h).m≤(gain D*x)/2:=by
    cases h with
    | zero=>simp [Schedule.stop,x,history]
    | succ h=>
      obtain ⟨j,jlen⟩:=Nat.exists_eq_succ_of_ne_zero lp.ne'
      have y: (D.stop (h+1)).m=D.right h j:=by change (walk _ _ _ _ D.length).m=_;rw [jlen];rfl
      rw [y]
      have w:=(A.right h (by omega) j).2
      have P:=mul_nonneg A.gn (A.pf h (by omega))
      change D.right h j≤α*(gain D*profile D h) at w
      change D.right h j≤gain D*(ρ*profile D h)/2
      have t:2*α≤ρ:=by linarith only [A.tiny.2,A.depth.1]
      nlinarith only [w,mul_le_mul_of_nonneg_right t P]
  have sp:0≤(D.stop h).p:=by
    apply nonneg_of_mul_nonneg_right (a:=D.rate)
    · change gain D*x≤(D.stop h).m+D.rate*(D.stop h).p at l'
      linarith only [l',mg,mul_nonneg A.gn (A.hist h hc.le)]
    · linarith only [A.qlo]
  have q:=mul_le_of_le_one_left sp A.qu
  have part:=mul_le_of_le_one_right A.pn A.qu
  have avg:=mul_le_mul_of_nonneg_right (show gain D≤3*D.plus by dsimp [gain];linarith only [A.balanced,part]) (A.pos h hc)
  have split:Y D.rate (D.endOfSweep h)=Y D.rate (D.stop h)+gain D*D.weight h:=by
    dsimp [Y,Schedule.endOfSweep,addBlock,gain];ring
  change gain D*(x+D.weight h)≤_ ∧ gain D*(x+D.weight h)/8≤(D.stop h).p+D.plus*D.weight h
  rw [split]
  dsimp only [Y] at l'
  dsimp only [Y]
  constructor <;> nlinarith only [l',mg,q,avg,sp,mul_nonneg A.pn (A.pos h hc)]

lemma Variable.receipt (A:Variable D α C) {h j:ℕ} (hc:h<C) (jc:j<D.length) (side:Bool) :
    gain D*profile D h/8192≤D.amount h j side := by
  let B:=gain D*profile D h
  let s:=D.endOfSweep h
  let w:=width D α h
  have Q:0<D.rate:=by linarith only [A.qlo]
  have P:0≤B:=mul_nonneg A.gn (A.pf h hc)
  have small:w≤B/65536:=by
    change α*B≤B/65536
    linarith only [mul_le_mul_of_nonneg_right A.tiny.2 P]
  have W:0≤w:=mul_nonneg A.tiny.1 P
  obtain ⟨y,p⟩:=A.start_lower hc (by omega)
  change B≤Y D.rate s at y
  change B/8≤s.p at p
  have yy:=P.trans y
  have v:=mul_le_mul_of_nonneg_right A.depth.1 yy
  have vv:=mul_le_mul_of_nonneg_left v Q.le
  have vvv:=mul_le_mul_of_nonneg_right A.qlo (show 0≤(1/2048)*Y D.rate s by positivity)
  have ds:=doses (d:=B/8192) Q A.qu W s (D.left h) (D.right h)
    (fun i=>⟨(A.left h hc i).1,(A.right h hc i).1⟩)
    (fun i=>⟨(A.left h hc i).2,(A.right h hc i).2⟩) D.length (by linarith only [p,small,P]) yy
    (by change B/8192+3*w≤D.rate*(carry D*Y D.rate s);linarith only [vv,vvv,y,small,P]) j jc
  cases side
  · exact ds.2
  · exact ds.1

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open SeparableLogisticNestedPair
noncomputable section

lemma Variable.end_upper {D:Schedule} {C:ℕ} {α m W:ℝ} (A:Variable D α C)
    (wp:0≤W) (lo:∀j<C,m≤D.weight j) (hi:∀j<C,D.weight j≤W)
    (d:ℕ) (cut:4*(carry D)^d*W≤m) (size:2*α*((d:ℝ)+1)≤carry D)
    {h:ℕ} (hc:h<C) : Y D.rate (D.endOfSweep h)≤2*(gain D*profile D h) := by
  let ρ:=carry D
  have rp:0<ρ:=lt_of_lt_of_le (by norm_num) A.depth.1
  have ru:ρ≤1/2:=by linarith only [A.depth.2]
  have big (a:ℕ) (ac:a≤C):history ρ D.weight a≤W:=by
    induction a with
    | zero=>exact wp
    | succ a ih=>
      change ρ*(history ρ D.weight a+D.weight a)≤W
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (ih (by omega)) (hi a (by omega))) rp.le,
        mul_le_mul_of_nonneg_right ru wp]
  have mf (a:ℕ) (ac:a<C):m≤profile D a:=by
    change m≤history ρ D.weight a+D.weight a
    linarith only [A.hist a ac.le,lo a ac]
  have mf' (a:ℕ) (ac:a<C):profile D a≤2*W:=by
    change history ρ D.weight a+D.weight a≤2*W
    linarith only [big a ac.le,hi a ac]
  have memory (j:ℕ) (fit:j+1<C):ρ*profile D j≤profile D (j+1):=le_add_of_nonneg_right (A.pos _ fit)
  have M:=local_memory rp.le ru (show 0≤2*W by positivity) (profile D) C d (by linarith only [cut]) mf mf' A.pf memory h hc
  have R:=(A.stopRange h hc.le).2
  have σ:=A.gn
  have e:=mul_le_mul_of_nonneg_left M (show 0≤2*α*gain D by positivity [A.tiny.1])
  have mult:=mul_le_mul_of_nonneg_right size (mul_nonneg σ (A.pf h hc))
  have split:Y D.rate (D.endOfSweep h)=Y D.rate (D.stop h)+gain D*D.weight h:=by
    dsimp [Y,Schedule.endOfSweep,addBlock,gain];ring
  apply le_of_mul_le_mul_left (a:=ρ) _ rp
  rw [split]
  change ρ*(Y D.rate (D.stop h)-gain D*history ρ D.weight h)≤_ at R
  change 2*α*(↑d+1)*(gain D*profile D h)≤ρ*(gain D*profile D h) at mult
  have f:profile D h=history ρ D.weight h+D.weight h:=rfl
  rw [f] at mult e ⊢
  nlinarith only [R,e,mult]

lemma Variable.amount_upper {D:Schedule} {C:ℕ} {α:ℝ} (A:Variable D α C) {h j:ℕ} (hc:h<C) (jc:j<D.length)
    (cap:Y D.rate (D.endOfSweep h)≤2*(gain D*profile D h)) (side:Bool) :
    D.amount h j side≤6*(gain D*profile D h) := by
  let B:=gain D*profile D h
  let w:=width D α h
  let s:=D.endOfSweep h
  let z:=D.stage h j
  have P:0≤B:=mul_nonneg A.gn (A.pf h hc)
  have S:=A.start_lower hc (by omega)
  have Yp:0≤Y D.rate s:=P.trans S.1
  have sp:0≤s.p:=(div_nonneg P (by norm_num)).trans S.2
  have wm:0≤(D.stop h).m:=by
    cases h with
    | zero=>exact le_rfl
    | succ h=>
      obtain ⟨i,eq⟩:=Nat.exists_eq_succ_of_ne_zero (show D.length≠0 by omega)
      change 0≤(walk _ _ _ _ D.length).m
      rw [eq]
      exact (A.right h (by omega) i).1
  have sm:0≤s.m:=add_nonneg wm (mul_nonneg A.mn (A.pos h hc))
  have W:0≤w:=mul_nonneg A.tiny.1 P
  have small:w≤B/65536:=by change α*B≤_;linarith only [mul_le_mul_of_nonneg_right A.tiny.2 P]
  have t:=(range A.qn A.qu W s (D.left h) (D.right h) (fun i=>⟨(A.left h hc i).1,(A.right h hc i).1⟩)
    (fun i=>⟨(A.left h hc i).2,(A.right h hc i).2⟩) j).2
  have powle:=(pow_le_one₀ (sq_nonneg D.rate) (pow_le_one₀ A.qn A.qu (n:=2)) (n:=j))
  have nn:=nonneg A.qn s (D.left h) (D.right h) (fun i=>⟨(A.left h hc i).1,(A.right h hc i).1⟩) j ⟨sp,sm⟩ (fun i ij=>
    (div_nonneg P (by norm_num)).trans (A.receipt hc (ij.trans jc) false))
  change 0≤z.p ∧ 0≤z.m at nn
  change Y D.rate z≤(D.rate^2)^j*Y D.rate s+2*w*(1-(D.rate^2)^j) at t
  change Y D.rate s≤2*B at cap
  have upper:z.m+D.rate*z.p≤3*B:=by
    change Y D.rate z≤3*B
    nlinarith only [t,cap,mul_le_mul_of_nonneg_right powle Yp,small,P,mul_nonneg W (pow_nonneg (sq_nonneg D.rate) j)]
  cases side
  · change z.m+D.rate*(z.p-D.left h j)-D.right h j≤6*B
    nlinarith only [upper,P,mul_nonneg A.qn (A.left h hc j).1,(A.right h hc j).1]
  · change z.p-D.left h j≤6*B
    nlinarith only [upper,nn.2,mul_le_mul_of_nonneg_right A.qlo nn.1,(A.left h hc j).1]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open SeparableLogisticNestedPair
noncomputable section

lemma block_index (s : ℝ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (K C : ℕ)
    (dates : ∀ h < C, ∀ i < K, w (h*K+i) = f h i) (h i : ℕ) (hc : h<C) (ic : i≤K) :
    history s w (h*K+i) = Filter.filter s (f h) (Filter.previous s f K h) i := by
  have block (h : ℕ) (hc : h<C) (j : ℕ) (jc : j≤K) :
      history s w (h*K+j) = Filter.filter s (f h) (history s w (h*K)) j := by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [←Nat.add_assoc,history,Filter.filter,ih (by omega),dates h hc j (by omega)]
  have entry (a : ℕ) (ac : a≤C) : history s w (a*K)=Filter.previous s f K a := by
    induction a with
    | zero=>simp [Filter.previous,history]
    | succ a ih=>rw [Nat.succ_mul,block a (by omega) K le_rfl,ih (by omega),Filter.previous]
  rw [block h hc i ic,entry h hc.le]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open SeparableLogisticNestedPair
noncomputable section

variable {D G:Schedule} {α a:ℝ} {C:ℕ}

lemma Variable.unspent (A:Variable D α C) {h:ℕ} (hc:h<C) {r:ℝ} (rp:0≤r) (ru:r≤D.weight h)
    (lp:0<D.length) (cap:Y D.rate (D.endOfSweep h)≤2*(gain D*profile D h))
    {U:Tilt} (up:0≤U.plus) (um:0≤U.minus) {k:ℝ} (kp:0<k) (ku:k≤1/2) :
    let z:=addBlock (D.stop h) D.plus D.minus r
    |U.correction k z.p z.m|≤U.mean*(4*(gain D*profile D h)) := by
  intro z
  let B:=gain D*profile D h
  have P:0≤B:=mul_nonneg A.gn (A.pf h hc)
  have nn:0≤(D.stop h).p ∧ 0≤(D.stop h).m := by
    cases h with
    | zero=>exact ⟨le_rfl,le_rfl⟩
    | succ h=>
      obtain ⟨j,eq⟩:=Nat.exists_eq_succ_of_ne_zero lp.ne'
      have hj:j<D.length:=by omega
      have hh:h<C:=by omega
      have gain':0≤gain D*profile D h:=mul_nonneg A.gn (A.pf h hh)
      have paid:= (div_nonneg gain' (by norm_num)).trans (A.receipt hh hj false)
      change 0≤second D.rate (D.stage h j) (D.left h j) (D.right h j) at paid
      change 0≤(D.stage h D.length).p ∧ 0≤(D.stage h D.length).m
      rw [eq]
      exact ⟨add_nonneg (A.left h hh j).1 (mul_nonneg A.qn paid),(A.right h hh j).1⟩
  have pn : 0≤z.p:=add_nonneg nn.1 (mul_nonneg A.pn rp)
  have mn : 0≤z.m:=add_nonneg nn.2 (mul_nonneg A.mn rp)
  have eq:Y D.rate z=Y D.rate (D.endOfSweep h)-gain D*(D.weight h-r):=by
    dsimp [z,Schedule.endOfSweep,Y,gain,addBlock];ring
  have less:=mul_nonneg A.gn (sub_nonneg.mpr ru)
  have top:z.m+D.rate*z.p≤2*B:=(show Y D.rate z≤Y D.rate (D.endOfSweep h) by rw [eq];linarith only [less]).trans cap
  obtain ⟨l,u⟩:=U.cold up um kp ku pn mn (show z.p≤4*B by linarith only [top,mn,mul_le_mul_of_nonneg_right A.qlo pn])
    (show z.m≤4*B by linarith only [top,mul_nonneg A.qn pn,P])
  rw [abs_of_nonpos u];linarith only [l]

lemma Variable.nested_width (A:Variable D α C) (B:Variable G a (C*(2*D.length))) (lp:0<D.length) (gp:0<G.length)
    (original:∀h<C,Y D.rate (D.endOfSweep h)≤2*(gain D*profile D h))
    (outer:∀t<C*(2*D.length),Y G.rate (G.endOfSweep t)≤2*(gain G*profile G t))
    (dates:∀h<C,∀i<2*D.length,G.weight (h*(2*D.length)+i)=fineMass D h i)
    {U:Tilt} (up:0≤U.plus) (um:0≤U.minus) {k:ℝ} (kp:0<k) (ku:k≤1/2)
    (finance:80*U.mean*gain G*(1+6*gain D)≤α*gain D)
    {h i:ℕ} (hc:h<C) (ic:i<2*D.length) {r:ℝ} (rp:0≤r) (ru:r≤G.weight (h*(2*D.length)+i)) :
    let z:=addBlock (G.stop (h*(2*D.length)+i)) G.plus G.minus r
    2*|U.correction k z.p z.m|≤width D α h := by
  let K:=2*D.length
  let s:=carry G
  let ρ:=carry D
  have sp:0≤s:=pow_nonneg (sq_nonneg _) _
  have su:s≤1/1024:=B.depth.2
  have rp':0≤ρ:=pow_nonneg (sq_nonneg _) _
  have memory (v:ℕ) (vc:v+1<C):ρ*profile D v≤profile D (v+1):=le_add_of_nonneg_right (A.pos _ vc)
  have weights (v:ℕ) (vc:v<C) (j:ℕ) (jc:j<K): fineMass D v j≤(1+6*gain D)*profile D v:=by
    have top:=A.amount_upper vc (show j/2<D.length by dsimp [K] at jc;omega) (original v vc) (decide (j%2=0))
    have pay:D.weight v≤profile D v:=le_add_of_nonneg_left (A.hist v vc.le)
    dsimp only [fineMass]
    split <;> nlinarith only [top,pay,A.pf v vc]
  have paid:s^K≤ρ/2:=by
    have p:=pow_le_pow_of_le_one sp (by linarith only [su]) (show 2≤K by dsimp [K];omega)
    have p':=pow_le_pow_left₀ sp su 2
    have r':1/2048≤ρ:=A.depth.1
    linarith only [p,p',r']
  have compare:s≤2*ρ:=by linarith only [su,A.depth.1]
  have profileBound:= (Filter.domination sp (by linarith only [su]) compare
    (show 0≤1+6*gain D by linarith only [A.gn]) K paid (profile D) C A.pf memory (fineMass D) weights).2 h hc i ic
  have fit:h*K+i<C*K:=by
    have t:=Nat.mul_le_mul_right K (show h+1≤C by omega)
    rw [Nat.succ_mul] at t
    change i<K at ic
    omega
  have bill:profile G (h*K+i)≤10*(1+6*gain D)*profile D h:=by
    dsimp only [profile]
    rw [block_index s G.weight (fineMass D) K C dates h i hc ic.le,dates h hc i ic]
    exact profileBound
  intro z
  have cost:=B.unspent fit rp ru gp (outer _ fit) up um kp ku
  change |U.correction k z.p z.m|≤U.mean*(4*(gain G*profile G (h*K+i))) at cost
  have un:0≤U.mean:=(abs_nonneg _).trans (U.balance up um)
  change _≤α*(gain D*profile D h)
  nlinarith only [cost,mul_le_mul_of_nonneg_left bill (mul_nonneg un B.gn),
    mul_le_mul_of_nonneg_right finance (A.pf h hc)]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

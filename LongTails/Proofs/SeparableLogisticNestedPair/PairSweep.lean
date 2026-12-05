import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticNestedPair

noncomputable section

structure Scores where
  p:ℝ
  m:ℝ
def Y (q:ℝ) (S:Scores):=S.m+q*S.p
def first (S:Scores) (l:ℝ):=S.p-l
def second (q:ℝ) (S:Scores) (l r:ℝ):=S.m+q*first S l-r
def back (q:ℝ) (S:Scores) (l r:ℝ):Scores:=⟨l+q*second q S l r,r⟩
def shift (a:ℝ) (S:Scores):Scores:=⟨S.p+a,S.m+a⟩
def walk (q:ℝ) (s:Scores) (l r:ℕ→ℝ):ℕ→Scores
  | 0=>s
  | j+1=>back q (walk q s l r j) (l j) (r j)
lemma scalar (q:ℝ) (s:Scores) (l r:ℝ):
    Y q (back q s l r)=q^2*Y q s+(1-q^2)*(q*l+r):=by dsimp [Y,back,second,first];ring
lemma range {q τ:ℝ} (qp:0≤q) (qu:q≤1) (_tn:0≤τ) (s:Scores) (l r:ℕ→ℝ)
    (lo:∀i,0≤l i ∧ 0≤r i) (hi:∀i,l i≤τ ∧ r i≤τ) (j:ℕ):
    (q^2)^j*Y q s≤Y q (walk q s l r j) ∧
    Y q (walk q s l r j)≤(q^2)^j*Y q s+2*τ*(1-(q^2)^j):=by
  have qn:=sq_nonneg q
  have om:0≤1-q^2:=sub_nonneg.mpr (pow_le_one₀ qp qu)
  induction j with
  | zero=>simp [walk]
  | succ j ih=>
    rw [walk,scalar,pow_succ]
    have low:=add_nonneg (mul_nonneg qp (lo j).1) (lo j).2
    have top:q*l j+r j≤2*τ:=by linarith only [mul_le_of_le_one_left (lo j).1 qu,(hi j).1,(hi j).2]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left ih.1 qn,mul_nonneg om low]
    · nlinarith only [mul_le_mul_of_nonneg_left ih.2 qn,mul_le_mul_of_nonneg_left top om]
lemma doses {q τ d:ℝ} (qp:0<q) (qu:q≤1) (tn:0≤τ) (s:Scores) (l r:ℕ→ℝ)
    (lo:∀i,0≤l i ∧ 0≤r i) (hi:∀i,l i≤τ ∧ r i≤τ) (J:ℕ)
    (init:d+τ≤s.p) (positive:0≤Y q s) (slack:q*((q^2)^J*Y q s)≥d+3*τ):
    ∀j<J,d≤first (walk q s l r j) (l j) ∧ d≤second q (walk q s l r j) (l j) (r j):=by
  have v1:=pow_le_one₀ qp.le qu (n:=2)
  have bound j (jj:j≤J):d+3*τ≤q*Y q (walk q s l r j):=by
    have a:=(pow_le_pow_of_le_one (sq_nonneg q) v1 jj)
    have b:=(mul_le_mul_of_nonneg_right a positive).trans (range qp.le qu tn s l r lo hi j).1
    exact slack.trans (mul_le_mul_of_nonneg_left b qp.le)
  intro j jj
  have yy:0≤Y q (walk q s l r j):=(mul_nonneg (pow_nonneg (sq_nonneg q) _) positive).trans (range qp.le qu tn s l r lo hi j).1
  have se:d≤second q (walk q s l r j) (l j) (r j):=by
    dsimp only [second,first]
    have a:=bound j jj.le
    have b:=mul_le_of_le_one_left yy qu
    dsimp only [Y] at b
    have t:=mul_le_of_le_one_left (lo j).1 qu
    dsimp only [Y] at a
    nlinarith only [a,b,t,(hi j).1,(hi j).2,tn]
  refine ⟨?_,se⟩
  cases j with
  | zero=>simp only [walk,first];linarith only [init,(hi 0).1]
  | succ j=>
    have raw:=bound j (by omega)
    have nn:=mul_nonneg (sub_nonneg.mpr v1) (lo j).1
    have t:=mul_le_of_le_one_left (lo j).2 qu
    dsimp only [walk,first,back,second] at ⊢
    dsimp only [Y] at raw
    nlinarith only [raw,nn,t,(hi j).2,(hi (j+1)).1,tn]

def mass (s:Scores):=s.p+s.m
lemma account (q:ℝ) (s:Scores) (l r:ℝ):
    mass (back q s l r)+(1-q)*(first s l+second q s l r)=mass s:=by dsimp [mass,back,first,second];ring
lemma cost (q:ℝ) (s:Scores) (l r:ℕ→ℝ) (J:ℕ):
    mass (walk q s l r J)+(1-q)*(∑j∈Finset.range J,
        (first (walk q s l r j) (l j)+second q (walk q s l r j) (l j) (r j)))=mass s:=by
  induction J with
  | zero=>simp [walk]
  | succ J ih=>rw [Finset.sum_range_succ,walk,mul_add];linarith only [ih,account q (walk q s l r J) (l J) (r J)]
lemma nonneg {q:ℝ} (qn:0≤q) (s:Scores) (l r:ℕ→ℝ) (lo:∀i,0≤l i ∧ 0≤r i)
    (J:ℕ) (sn:0≤s.p ∧ 0≤s.m) (dose:∀j<J,0≤second q (walk q s l r j) (l j) (r j)):
    0≤(walk q s l r J).p ∧ 0≤(walk q s l r J).m:=by
  cases J with
  | zero=>exact sn
  | succ J=>exact ⟨add_nonneg (lo _).1 (mul_nonneg qn (dose J (Nat.lt_succ_self _))),(lo _).2⟩

lemma insertTight {q b t m τ:ℝ} (qlo:1/2≤q) (qu:q≤1) (bp:0<b) (mp:0<m) (mt:m≤t) (tu:t≤1)
    (tn:0≤τ) (heat:65536*τ≤b*m) (s:Scores) (sn:0≤s.p ∧ 0≤s.m) (fit:mass s≤3*b)
    (J:ℕ) (depth:(1:ℝ)/2048≤(q^2)^J ∧ (q^2)^J≤1/1024)
    (l r:ℕ→ℝ) (lo:∀j,0≤l j ∧ 0≤r j) (hi:∀j,l j≤τ ∧ r j≤τ):
    let a:=shift (b*t) s
    let p:=walk q a l r
    (∀j<J,b*m/8192≤first (p j) (l j) ∧ b*m/8192≤second q (p j) (l j) (r j)) ∧
    0≤(p J).p ∧ 0≤(p J).m ∧ mass (p J)≤b/64:=by
  intro a p
  have qp:0<q:=by linarith only [qlo]
  have bt:=mul_pos bp (mp.trans_le mt)
  have bn:=mul_pos bp mp
  have bm:=mul_le_mul_of_nonneg_left mt bp.le
  have cap:=mul_le_of_le_one_right bp.le tu
  have sn':0≤a.p ∧ 0≤a.m:=⟨add_nonneg sn.1 bt.le,add_nonneg sn.2 bt.le⟩
  have yp:b*m≤Y q a:=by
    change b*m≤a.m+q*a.p;have ma:b*m≤a.m:=by dsimp only [a,shift];linarith only [bm,sn.2]
    exact ma.trans (le_add_of_nonneg_right (mul_nonneg qp.le sn'.1))
  have yu:Y q a≤5*b:=by
    have h:=mul_le_of_le_one_left sn'.1 qu
    dsimp only [a,shift,Y,mass] at *;linarith only [h,fit,cap]
  have e0:=mul_le_mul_of_nonneg_right depth.1 (bn.le.trans yp)
  have mul0:=mul_le_mul_of_nonneg_left e0 qp.le
  have hlow:q*((q^2)^J*Y q a)≥b*m/8192+3*τ:=by
    have ht:=mul_le_mul_of_nonneg_right qlo (bn.le.trans yp)
    nlinarith only [ht,mul0,heat,yp,bn.le]
  have init:b*m/8192+τ≤a.p:=by dsimp [a,shift];linarith only [bm,heat,bn.le,sn.1]
  have d:=doses qp qu tn a l r lo hi J init (bn.le.trans yp) hlow
  have nn:=nonneg qp.le a l r lo J sn' (fun j hj=>(div_nonneg bn.le (by norm_num : (0:ℝ)≤8192)).trans (d j hj).2)
  refine ⟨d,nn.1,nn.2,?_⟩
  have yy:=(range qp.le qu tn a l r lo hi J).2
  have small:=mul_le_mul_of_nonneg_right depth.2 (bn.le.trans yp)
  have disc:=mul_nonneg tn (pow_nonneg (sq_nonneg q) J)
  have obs:=mul_le_mul_of_nonneg_right qlo nn.1
  dsimp only [mass,p,Y] at ⊢ yy obs small yu
  nlinarith only [yy,small,yu,heat,bm,cap,disc,obs,nn.2]

end

end LongTails.Proofs.SeparableLogisticNestedPair

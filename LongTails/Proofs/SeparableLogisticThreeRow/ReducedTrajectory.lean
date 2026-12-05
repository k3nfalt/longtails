import LongTails.Proofs.SeparableLogisticThreeRow.BandCount
import LongTails.Proofs.SeparableLogisticCoverage

open scoped RealInnerProductSpace
namespace LogisticThreeRow.Reduction
open LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticTripleScores
open LogisticThreeRow.Geometry (I Orbit)
noncomputable section
variable {E ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
def face (a:I↪ι):Finset ι:=Finset.univ.map a
lemma split (a:I↪ι) {F:Type*} [AddCommMonoid F] (f:ι→F):
    (∑i:I,f (a i))+(∑j∈(face a)ᶜ,f j)=∑j,f j:=by
  rw [←Finset.sum_map];apply Finset.sum_add_sum_compl
def diff (x:ι→E) (B:ℝ) (s j:ℕ) (i:ι):=coeff x B (s+j) i-coeff x B s i
def reduced (x:ι→E) (a:I↪ι) (B:ℝ) (s j:ℕ):=point x B s+∑i:I,diff x B s j (a i) • x (a i)
lemma decomp (x:ι→E) (a:I↪ι) (B:ℝ) (s j:ℕ):
    reduced x a B s j+∑i∈(face a)ᶜ,diff x B s j i • x i=point x B (s+j):=by
  rw [reduced,add_assoc,split a (fun i=>diff x B s j i • x i)];exact point_interval x B s (s+j)
omit [DecidableEq ι] in
lemma dsuc (x:ι→E) (B:ℝ) (s j:ℕ) (i:ι):
    diff x B s (j+1) i=diff x B s j i+weight x B (s+j) i:=by
  unfold diff;rw [←Nat.add_assoc];unfold coeff;rw [Finset.sum_range_succ];ring
omit [DecidableEq ι] in
lemma pn (x:ι→E) (a:I↪ι) (B:ℝ) (s j:ℕ):reduced x a B s (j+1)=reduced x a B s j+∑i:I,weight x B (s+j) (a i) • x (a i):=by
  unfold reduced;simp only [dsuc,add_smul,Finset.sum_add_distrib,add_assoc]
lemma err (x:ι→E) (a:I↪ι) {B θ:ℝ} (s F:ℕ) (tn:0≤θ) (rad:∀i,‖x i‖≤1)
    (idle:∀j<F,∀i∉face a,weight x B (s+j) i≤θ) (j:ℕ) (jf:j≤F):
    ‖point x B (s+j)-reduced x a B s j‖≤(Fintype.card ι:ℝ)*F*θ:=by
  rw [←decomp x a B s j,add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  calc
    _≤∑i∈(face a)ᶜ, (F:ℝ)*θ:=by
      apply Finset.sum_le_sum;intro i hi
      have di:0≤diff x B s j i:=sub_nonneg.mpr (coeff_mono x B i (Nat.le_add_right _ _))
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg di]
      apply (mul_le_of_le_one_right di (rad i)).trans
      have h:=coeff_interval_le x B θ s (s+j) (Nat.le_add_right _ _) i (fun t lo top=>by
        obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le lo;exact idle r (by omega) i (Finset.mem_compl.mp hi))
      rw [Nat.add_sub_cancel_left] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast jf) tn)
    _≤_:=by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc];gcongr;exact Finset.card_le_univ _
variable (x:ι→E) (a:I↪ι) {g:ℝ} (z:Rows (fun i=>x (a i)) g)
def make (hg:0<g) (B δ:ℝ) (s:ℕ):Orbit where
  G i j:=⟪z.e i,z.e j⟫
  sym _ _:=real_inner_comm ..
  diag i:=by rw [real_inner_self_eq_norm_sq,z.unit,one_pow]
  corr i j:=(abs_real_inner_le_norm ..).trans_eq (by rw [z.unit,z.unit,one_mul])
  w:=z.w
  wn:=z.wn
  dual:=z.support
  q j i:=weight x B (s+j) (a i)*z.l i
  qn j i:=mul_nonneg (Real.sigmoid_nonneg _) (hg.le.trans (z.len i).1)
  s j i:=⟪reduced x a B s j,z.e i⟫+δ
  step j i:=by
    rw [pn,inner_add_left,sum_inner];simp only [real_inner_smul_left]
    have h (b:I):⟪x (a b),z.e i⟫=z.l b*⟪z.e b,z.e i⟫:=by
      have eq:x (a b)=z.l b • z.e b:=z.decomp b
      rw [eq,real_inner_smul_left]
    simp only [h,mul_assoc];ring
end
end LogisticThreeRow.Reduction

namespace LogisticThreeRow.Reduction
open LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticTripleScores
open LongTails.Proofs.SeparableLogisticCoverage
open scoped RealInnerProductSpace
open LogisticThreeRow.Geometry (I Orbit)
noncomputable section
variable {E ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable (x:ι→E) (a:I↪ι) {g:ℝ} (z:Rows (fun i=>x (a i)) g) (gp:0<g)
lemma readoff {B θ:ℝ} {s F:ℕ} (θn:0≤θ) (rad:∀i,‖x i‖≤1)
    (idle:∀j<F,∀i∉face a,weight x B (s+j) i≤θ) {j:ℕ} (jf:j≤F) (i:I):
    let δ:=(Fintype.card ι:ℝ)*F*θ
    ⟪point x B (s+j),z.e i⟫≤(make x a z gp B δ s).s j i ∧
    (make x a z gp B δ s).s j i≤⟪point x B (s+j),z.e i⟫+2*δ:=by
  intro δ
  have h:=abs_real_inner_le_norm (point x B (s+j)-reduced x a B s j) (z.e i)
  rw [inner_sub_left,z.unit,mul_one] at h
  have obs:=abs_le.mp (h.trans (err x a s F θn rad idle j jf))
  change _≤⟪reduced x a B s j,z.e i⟫+δ ∧ ⟪reduced x a B s j,z.e i⟫+δ≤_
  dsimp [δ];constructor <;> linarith only [obs.1,obs.2]
include gp
lemma weighted {B θ m:ℝ} (s j:ℕ) (tp:0≤θ) (mt:m≤∑i,weight x B (s+j) i)
    (ghost:(Fintype.card ι:ℝ)*θ≤m/2)
    (cold:∀i∉face a,weight x B (s+j) i≤θ):
    g*m/2≤∑i:I,weight x B (s+j) (a i)*z.l i:=by
  let q:=weight x B (s+j)
  have small: (∑i∈(face a)ᶜ,q i)≤(Fintype.card ι:ℝ)*θ:=by
    apply (Finset.sum_le_sum (s:=(face a)ᶜ) (g:=fun _=>θ) (fun i hi=>cold i (Finset.mem_compl.mp hi))).trans
    simp only [Finset.sum_const,nsmul_eq_mul];apply mul_le_mul_of_nonneg_right _ tp;exact_mod_cast Finset.card_le_univ (face a)ᶜ
  have all:=split a q
  have mass:m/2≤∑i:I,q (a i):=by change m≤∑i,q i at mt;linarith only [all,small,mt,ghost]
  have bound:=mul_le_mul_of_nonneg_right mass gp.le
  rw [Finset.sum_mul] at bound
  calc
    _=(m/2)*g:=by ring
    _≤_:=bound.trans (Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (z.len i).1 (Real.sigmoid_nonneg _))
omit [DecidableEq ι] in
lemma expose {B θ:ℝ} (bp:0<B) (tp:0<θ) (t:ℕ) (i:I)
    (hit:θ≤weight x B t (a i)*z.l i):⟪point x B t,z.e i⟫≤1/(g*(B*θ)):=by
  have hot:=hit.trans (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (z.len i).2)
  have h:=margin_touched x bp tp t (a i) hot
  have eq:x (a i)=z.l i • z.e i:=z.decomp i
  rw [eq,real_inner_smul_right] at h
  by_cases neg:⟪point x B t,z.e i⟫≤0
  · exact neg.trans (by positivity)
  have gn:=mul_le_mul_of_nonneg_right (z.len i).1 (le_of_not_ge neg)
  apply (le_div_iff₀ (mul_pos gp (mul_pos bp tp))).mpr
  nlinarith only [(le_div_iff₀ (mul_pos bp tp)).mp h,mul_le_mul_of_nonneg_right gn (mul_pos bp tp).le]
omit [DecidableEq ι] in
lemma floor (u:E) (un:‖u‖=1) (sep:∀i,g≤⟪u,x i⟫) (e:I≃I) (B δ:ℝ) (s:ℕ):
    1/(1/g^2)≤LogisticThreeRow.Geometry.angle (make x a z gp B δ s) e:=by
  have gm i:g≤⟪u,z.e i⟫:=by
    have h:=sep (a i)
    have eq:x (a i)=z.l i • z.e i:=z.decomp i
    rw [eq,real_inner_smul_right] at h
    have pos:=nonneg_of_mul_nonneg_right (gp.le.trans h) (gp.trans_le (z.len i).1)
    exact h.trans (mul_le_of_le_one_left pos (z.len i).2)
  have ag:=(LongTails.Proofs.SeparableLogisticTriplePair.pair_angle z e u un gp.le gm).1
  rw [one_div_one_div]
  exact (by nlinarith only [sq_nonneg g]:g^2≤2*g^2).trans ag
end
end LogisticThreeRow.Reduction

namespace LogisticThreeRow.Reduction
open LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticTripleScores
open LongTails.Proofs.SeparableLogisticCoverage LogisticThreeRow.Geometry
open scoped RealInnerProductSpace
noncomputable section
variable {E ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
lemma leaf (x:ι→E) (a:I↪ι) (u:E) {B g θ m L U τ:ℝ} {T s k J:ℕ}
    (gp:0<g) (un:‖u‖=1) (sep:∀i,g≤⟪u,x i⟫) (rad:∀i,‖x i‖≤1)
    (bp:0<B) (tp:0<θ) (mp:0<m)
    (te:s+(1+J*(2*k))≤T) (ub:total x B T+2*((Fintype.card ι:ℝ)*T*θ)≤U)
    (feasible:∀j<1+J*(2*k),∀i,0≤⟪point x B (s+j),x i⟫)
    (idle:∀j<1+J*(2*k),∀i∉face a,weight x B (s+j) i≤θ)
    (enough:∀t<T,m≤∑i,weight x B t i)
    (ghost:(Fintype.card ι:ℝ)*θ≤m/2)
    (heat:1/(g*(B*θ))+2*((Fintype.card ι:ℝ)*T*θ)≤τ)
    (reserve:128*(1/g^2)*τ≤g*m/2) (dust:128*θ≤(g*m/2)/(1/g^2)) (gu:g≤1)
    (one:1≤L) (logs:Real.log (1+2*U/(g*m/2))≤L)
    (levels:(1/g^2)*U<2^J*(g*m/2)): (k:ℝ)≤264*(1/g^2)*L:=by
  let N:=1+J*(2*k)
  let δ:=(Fintype.card ι:ℝ)*N*θ
  have δn:0≤δ:=by dsimp [δ];positivity
  have δcap:δ≤(Fintype.card ι:ℝ)*T*θ:=by dsimp only [δ];gcongr;dsimp [N];omega
  have τn:0≤τ:=by
    have e:0≤1/(g*(B*θ)):=by positivity
    have c:0≤(Fintype.card ι:ℝ)*T*θ:=by positivity
    linarith only [heat,e,c]
  have h1:1≤1/g^2:=(one_le_div (sq_pos_of_pos gp)).mpr (pow_le_one₀ gp.le gu)
  obtain ⟨z⟩:=rows (fun i=>x (a i)) u gp (fun i=>rad _) un (fun i=>sep _)
  let A:=make x a z gp B δ s
  have capp:∀t≤N,∀i,A.s t i≤U:=by
    intro t tn i
    have obs:=(readoff x a z gp tp.le rad idle tn i).2
    have sc:=real_inner_le_norm (point x B (s+t)) (z.e i)
    rw [z.unit,mul_one] at sc
    have tau:=norm_point_le x B rad (s+t)
    have cap:=total_mono x B (show s+t≤T by dsimp [N] at tn;omega)
    change A.s t i≤⟪point x B (s+t),z.e i⟫+2*δ at obs
    linarith only [sc,tau,cap,obs,ub,δcap]
  have clean:Clean A N θ (g*m/2) τ (1/g^2) L U:=by
    refine ⟨by positivity,fun e=>floor x a z gp u un sep e B δ s,z.ws,by positivity,tp.le,τn,?_,dust,one,logs,?_,capp,?_,?_,?_,?_⟩
    · have q:=mul_le_mul_of_nonneg_right h1 τn;nlinarith only [q,reserve,τn]
    · have q:=mul_le_mul_of_nonneg_right z.ws τn;change 128*(∑i,z.w i)*τ≤_;nlinarith only [q,reserve]
    · intro t tn i
      have h:=feasible t tn (a i)
      have eq:x (a i)=z.l i • z.e i:=z.decomp i
      rw [eq,real_inner_smul_right] at h
      exact (nonneg_of_mul_nonneg_right h (gp.trans_le (z.len i).1)).trans (readoff x a z gp tp.le rad idle tn.le i).1
    · intro t tn;exact weighted x a z gp s t tp.le (enough _ (by change t<1+J*(2*k) at tn;omega)) ghost (idle _ tn)
    · intro t tn i h
      have y:=(readoff x a z gp tp.le rad idle tn.le i).2
      have obs:=expose x a z gp bp tp (s+t) i h
      change A.s t i≤⟪point x B (s+t),z.e i⟫+2*δ at y
      linarith only [y,obs,heat,δcap]
    · have q: (g*m/2)/(1/g^2)≤g*m/2:=div_le_self (by positivity) h1
      linarith only [dust,q,mul_pos gp mp]
  apply cleanCount A clean
  have unon:0≤U:=by
    have h:0≤total x B T:=Finset.sum_nonneg fun i _=>coeff_nonneg ..
    have d:0≤(Fintype.card ι:ℝ)*T*θ:=by positivity
    linarith only [h,d,ub]
  calc
    V A N≤(∑i,z.w i)*U:=by rw [V,Finset.sum_mul];apply Finset.sum_le_sum;intro i _;exact mul_le_mul_of_nonneg_left (capp _ le_rfl i) (z.wn i)
    _≤_:=(mul_le_mul_of_nonneg_right z.ws unon)
    _< _:=levels
end
end LogisticThreeRow.Reduction

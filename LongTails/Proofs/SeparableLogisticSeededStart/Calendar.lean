import LongTails.Proofs.SeparableLogisticSeededStart.Geometry
import LongTails.Proofs.SeparableLogisticAlternatingStart.Burn

namespace LongTails.Proofs.SeparableLogisticSeededStart
variable {I:Type*}

def emit (j:ℕ) : I ⊕ Option Bool → ℝ
  | .inl _ => 0
  | .inr none => 0
  | .inr (some true) => if j%2=0 then 1 else 0
  | .inr (some false) => if j%2=0 then 0 else 1

noncomputable def score (s m G f t A M:ℝ) (θ:I→ℝ) (j:ℕ) : I ⊕ Option Bool → ℝ
  | .inl i => s/2+(m*(j+1))*(θ i-s/2)/M
  | .inr none => m/2+(m*(j+1))*t-(if j%2=0 then 0 else m*f)
  | .inr (some true) => A+(m*(j+1))*G + (if j%2=0 then -(m*f/2) else m*f/2)
  | .inr (some false) => A+(m*(j+1))*G - (if j%2=0 then -(m*f/2) else m*f/2)

lemma signs {T:ℕ} {σ s m G f t A M:ℝ} (sl:9/10 ≤ s) (sp:256 ≤ σ) (mp:1 ≤ m)
    (eq:M=m*((T:ℝ)+1))(mu:M ≤ m*σ/8)(g0:1/σ ≤ G) (tp:0 ≤ t) (fc:f ≤ 1/3)
    (first:-(1/128) ≤ A)(ax:m/64 ≤ m*f/2)(final:A+M*G=m*f/2+m*G/2)
    (θ:I→ℝ) (zp:∀i,0 ≤ θ i):
    (∀j < T,∀i, emit (I:=I) j i=0 ∧ 1/(8*σ) ≤ score s m G f t A M θ j i ∨
      emit j i=1 ∧ score s m G f t A M θ j i ≤  -(1/(8*σ))) ∧
    (∀i,score s m G f t A M θ T (.inl i)=θ i) ∧
    (∀k,1/(8*σ) ≤ score s m G f t A M θ T (.inr k)) := by
  have hp:0 < σ:=by linarith only [sp]
  have h:0 < m:=by linarith only [mp]
  have TT:0 < M:=by rw [eq];positivity
  have gp:0 ≤ G:=(one_div_nonneg.mpr hp.le).trans g0
  have pr:1/σ ≤ m*G:=by nlinarith only [mul_le_mul_of_nonneg_right mp gp,g0]
  have tiny:1/(8*σ) ≤ 1/128:=(div_le_iff₀ (by positivity)).2 (by linarith only [sp])
  have frac:1/(8*σ) ≤ m*G/2:=by rw [show 1/(8*σ)=(1/σ)/8 by ring];linarith only [pr,one_div_nonneg.mpr hp.le]
  have mf:0 ≤ m*f/2:=by linarith only [ax,mp]
  have seed(j:ℕ):1/(8*σ) ≤ score s m G f t A M θ j (.inr none):=by
    have st:=mul_nonneg (show 0 ≤ m*((j:ℝ)+1) by positivity) tp
    have limit:=mul_le_mul_of_nonneg_left fc h.le
    dsimp only [score];split  <;> linarith only [tiny,st,limit,mp]
  constructor
  · intro j jt i
    let X:=m*((j:ℝ)+1)
    have xp:0 < X:=by dsimp only [X];positivity
    have xx:X+m ≤ M:=by
      rw [eq];dsimp only [X];have j1:(j:ℝ)+1 ≤ T:=by exact_mod_cast jt
      nlinarith only [mul_le_mul_of_nonneg_left j1 h.le]
    have hot:A+X*G-m*f/2 ≤  -(1/(8*σ)):=by
      nlinarith only [final,mul_le_mul_of_nonneg_right xx gp,frac]
    have cold:1/(8*σ) ≤ A+X*G+m*f/2:=by
      nlinarith only [tiny,first,ax,mp,mul_nonneg xp.le gp]
    cases i with
    | inl i =>
      refine Or.inl ⟨rfl,?_⟩
      change 1/(8*σ)  ≤  s/2+X*(θ i-s/2)/M
      have inv:1/(8*σ)*M ≤ m/64:=by
        rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
        nlinarith only [mu]
      apply (le_of_sub_nonneg ?_)
      apply (mul_nonneg_iff_of_pos_right TT).mp
      have dec: (s/2+X*(θ i-s/2)/M-1/(8*σ))*M=
        s/2*(M-X)+X*θ i-1/(8*σ)*M:=by field_simp;ring
      rw [dec]
      have mm : s/2*m ≤ s/2*(M-X):=mul_le_mul_of_nonneg_left (by linarith only [xx]) (by linarith only [sl])
      nlinarith only [inv,mm,mul_nonneg xp.le (zp i),mul_le_mul_of_nonneg_right sl h.le,mp]
    | inr k =>
      cases k with
      | none=>exact Or.inl ⟨rfl,seed j⟩
      | some b=>
        cases b  <;> by_cases v:j%2=0  <;> simp [emit,score,v,X] at cold hot ⊢  <;> linarith only [cold,hot]
  constructor
  · intro i;dsimp only [score];rw [←eq];field_simp;ring
  · intro k
    cases k with
    | none => exact seed T
    | some b =>
      cases b  <;> dsimp only [score]  <;> rw [←eq,final]  <;> split  <;> linarith only [frac,mf]

end LongTails.Proofs.SeparableLogisticSeededStart

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticSeededStart
variable {I L E : Type*} [Fintype I] [Fintype L] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma delta (j:ℕ) : ((j+1)%2=0) ↔ ¬j%2=0 := by omega

lemma burn (tag:L→I ⊕ Option Bool) (x:I ⊕ Option Bool→E) (θ:I→ℝ) (T:ℕ)
    {B σ s m G f t A M:ℝ} (Bp:0 ≤ B) (sl:9/10 ≤ s) (sp:256 ≤ σ) (mp:1 ≤ m)
    (eq:M=m*((T:ℝ)+1))(mu:M ≤ m*σ/8)(g0:1/σ ≤ G)(tp:0 ≤ t)(fc:f ≤ 1/3)
    (first:-(1/128) ≤ A)(ax:m/64 ≤ m*f/2)(final:A+M*G=m*f/2+m*G/2)(zp:∀i,0 ≤ θ i)
    (sz:∀i,‖x i‖ ≤ 1)
    (cnt:∀φ:I ⊕ Option Bool→ℝ, (∑j,φ (tag j))= (∑i,φ (.inl i))+
      m*(φ (.inr none)+φ (.inr (some true))+φ (.inr (some false))))
    (init:∀i, ⟪point (x ∘ tag) B 1,x i⟫=score s m G f t A M θ 0 i)
    (hy:∀i b,⟪x (.inr (some b)),x (.inl i)⟫=(θ i-s/2)/M)
    (hyz:∀b d:Bool,⟪x (.inr (some b)),x (.inr (some d))⟫=if b=d then G+f else G-f)
    (hz:∀b:Bool,⟪x (.inr (some b)),x (.inr none)⟫=if b then t-f else t+f)
    (temp:(T:ℝ)*Fintype.card L*Real.exp (-(B*(1/(16*σ)))) ≤ 1/(16*σ)):
    ∀j ≤ T,∀i,|⟪point (x ∘ tag) B (j+1),x (tag i)⟫-score s m G f t A M θ j (tag i)|
      ≤ (j:ℝ)*Fintype.card L*Real.exp (-(B*(1/(16*σ)))) := by
  have unit (i j:L):|⟪x (tag i),x (tag j)⟫| ≤ 1 := by
    apply (abs_real_inner_le_norm ..).trans
    simpa using mul_le_mul (sz _) (sz _) (norm_nonneg _) zero_le_one
  have sign:=signs sl sp mp eq mu g0 tp fc first ax final θ zp
  have ident:2*(1/(16*σ))=1/(8*σ):=by ring
  apply LongTails.Proofs.SeparableLogisticAlternatingStart.Simulator.simulated (G:=fun i j=>⟪x (tag i),x (tag j)⟫)
    (emit:=fun j i=>emit j (tag i)) unit Bp (fun i=>init (tag i)) _ _ _ temp
  · simpa only [ident] using (fun j jt i=>sign.1 j jt (tag i))
  · intro j jt i
    rw [cnt (fun k=>emit j k*⟪x k,x (tag i)⟫)]
    cases h:tag i with
    | inl i=>
      dsimp only [score,emit];simp only [zero_mul,Finset.sum_const_zero,zero_add,hy,Nat.cast_succ]
      by_cases q:j%2=0 <;> simp only [q,ite_true,ite_false,one_mul,zero_mul] <;> ring
    | inr k=>
      cases k with
      | none=>
        dsimp only [score,emit];simp only [zero_mul,Finset.sum_const_zero,zero_add,hz,Nat.cast_succ,Bool.false_eq_true,ite_false,ite_true,delta]
        by_cases q:j%2=0 <;> simp [q] <;> ring
      | some d=>
        cases d <;> dsimp only [score,emit] <;> simp only [zero_mul,Finset.sum_const_zero,zero_add,hyz,Nat.cast_succ,delta] <;>
          by_cases q:j%2=0 <;> simp [q] <;> ring
  · intro j _ i;rw [point,inner_add_left,sum_inner];simp only [real_inner_smul_left,Function.comp_apply]

end LongTails.Proofs.SeparableLogisticSeededStart

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticHelper
namespace LongTails.Proofs.SeparableLogisticSeededStart

variable {I E L:Type*} [Fintype I] [DecidableEq I] [Fintype L] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def rows {x:I→E} {θ:I→ℝ} {c σ s m M:ℝ} (D:Kit x θ c σ s m M) : I ⊕ Option Bool → E
  | .inl i => x i
  | .inr none => D.seed
  | .inr (some b) => D.y b

omit [DecidableEq I] in
lemma firstReadOfGram {x:I→E} {θ:I→ℝ} {c σ s m M B:ℝ} (D:Kit x θ c σ s m M)
    (sumGram:∀i,∑j,⟪x j,x i⟫=s)
    (tag:L→I ⊕ Option Bool)
    (cnt:∀φ:I ⊕ Option Bool→ℝ, (∑j,φ (tag j))= (∑i,φ (.inl i))+
      m*(φ (.inr none)+φ (.inr (some true))+φ (.inr (some false)))) (i):
    ⟪point (rows D ∘ tag) B 1,rows D i⟫=score s m D.G D.f D.t D.A M θ 0 i := by
  have left(b i):⟪x i,D.y b⟫=(θ i-s/2)/M:=(real_inner_comm (D.y b) (x i)).trans (D.cross i b)
  have clean(i):⟪x i,D.seed⟫=0:=(real_inner_comm D.seed (x i)).trans (D.clean i)
  have seed(b):⟪D.seed,D.y b⟫=if b then D.t-D.f else D.t+D.f:=(real_inner_comm (D.y b) D.seed).trans (D.seedCross b)
  simp only [point,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add,sum_inner,real_inner_smul_left,Function.comp_apply]
  rw [←Finset.mul_sum,cnt (fun j=>⟪rows D j,rows D i⟫)]
  cases i with
  | inl i => simp only [rows,sumGram,D.clean,D.cross,score];push_cast;ring
  | inr k =>
    cases k with
    | none => simp [rows,clean,D.seedCross,D.unit,score];ring
    | some b => cases b <;> simp only [rows,left,seed,D.twins,score,D.init] <;> norm_num <;> ring

lemma firstRead {x:I→E} {θ:I→ℝ} {c σ s m M a B:ℝ} (D:Kit x θ c σ s m M)
    (ss:s=1-((Fintype.card I:ℝ)-1)*a)(gram:∀i j,⟪x i,x j⟫=column a i j)
    (tag:L→I ⊕ Option Bool)
    (cnt:∀φ:I ⊕ Option Bool→ℝ, (∑j,φ (tag j))= (∑i,φ (.inl i))+
      m*(φ (.inr none)+φ (.inr (some true))+φ (.inr (some false)))) (i):
    ⟪point (rows D ∘ tag) B 1,rows D i⟫=score s m D.G D.f D.t D.A M θ 0 i := by
  have sumGram (i): ∑j,⟪x j,x i⟫=s:=by
    have id:=gram_sum a (fun _:I=>(1:ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at id
    simp_rw [gram];rw [id,ss];ring
  exact firstReadOfGram D sumGram tag cnt i

lemma labelMap {r m n:ℕ} (full:n=r+3*m) :
    Nonempty ((Fin r ⊕ (Fin m × Option Bool)) ≃ Fin n) :=
  ⟨Fintype.equivOfCardEq (by simp;omega)⟩

def tagOf {r m n:ℕ} (v:(Fin r ⊕ (Fin m × Option Bool)) ≃ Fin n) : Fin n → Fin r ⊕ Option Bool :=
  Sum.map id Prod.snd ∘ v.symm

lemma sumTag {r m n:ℕ} (v:(Fin r ⊕ (Fin m × Option Bool)) ≃ Fin n)
    {A:Type*} [AddCommMonoid A] (φ:Fin r ⊕ Option Bool→A):
    (∑j,φ (tagOf v j))=(∑i,φ (.inl i))+(∑j:Fin m × Option Bool, φ (.inr j.2)):=by
  rw [←v.sum_comp (fun j=>φ (tagOf v j))]
  simp [tagOf,Fintype.sum_sum_type]

lemma counted {r m n:ℕ} (v:(Fin r ⊕ (Fin m × Option Bool)) ≃ Fin n) (φ:Fin r ⊕ Option Bool→ℝ):
    (∑j,φ (tagOf v j))=(∑i,φ (.inl i))+(m:ℝ)*(φ (.inr none)+φ (.inr (some true))+φ (.inr (some false))):=by
  rw [sumTag,Fintype.sum_prod_type];simp [Fintype.sum_option,add_assoc];ring

lemma covers {r m n:ℕ} (h : 0 < m) (v:(Fin r ⊕ (Fin m × Option Bool)) ≃ Fin n): Function.Surjective (tagOf v):=by
  intro j;cases j with
  | inl i => exact ⟨v (.inl i),by simp [tagOf]⟩
  | inr k => exact ⟨v (.inr (⟨0,h⟩,k)),by simp [tagOf]⟩

end LongTails.Proofs.SeparableLogisticSeededStart

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticFiring
namespace LongTails.Proofs.SeparableLogisticSeededStart
variable {I E L:Type*} [Fintype I] [DecidableEq I] [Fintype L] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq I] in
lemma burnEndOfGram {x:I→E} {θ:I→ℝ} {c σ s m M B d:ℝ} (K:Kit x θ c σ s m M)
    (T:ℕ) (tag:L→I ⊕ Option Bool) (onto:Function.Surjective tag)
    (bp:0 ≤ B)(mp:1 ≤ m)(sl:9/10 ≤ s)(sp:256 ≤ σ)
    (eq:M=m*((T:ℝ)+1))(mu:M ≤ m*σ/8)(col:∀i,∑j,⟪x j,x i⟫=s)(sz:∀i,‖rows K i‖ ≤ 1)(zn:∀i,0 ≤ θ i)
    (cnt:∀φ:I ⊕ Option Bool→ℝ, (∑j,φ (tag j))= (∑i,φ (.inl i))+
      m*(φ (.inr none)+φ (.inr (some true))+φ (.inr (some false))))
    (dust:(T:ℝ)*Fintype.card L*Real.exp (-(B*(1/(16*σ)))) ≤ d)(db:d ≤ 1/(16*σ)):
    let P:=point (rows K ∘ tag) B
    (∀i,|⟪P (T+1),x i⟫-θ i| ≤ d) ∧
      (∀k,4*(1/(64*σ)) ≤ ⟪P (T+1),rows K (.inr k)⟫) ∧
      (∀t<T+1,∃i,1/2 ≤ Real.sigmoid (-(B*⟪P t,rows K (tag i)⟫))) := by
  intro P
  have hh:=burn tag (rows K) θ T bp sl sp mp eq mu K.Gmin K.ta K.fc K.first K.gain K.exit zn sz cnt
    (firstReadOfGram K col tag cnt) K.cross K.twins K.seedCross (dust.trans db)
  let S:=score s m K.G K.f K.t K.A M θ
  have err (j:ℕ)(jt:j ≤ T)(i:I ⊕ Option Bool) : |⟪P (j+1),rows K i⟫-S j i| ≤ d := by
    obtain ⟨v,hv⟩:=onto i
    have z:=hh j jt v;rw [hv] at z
    exact z.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast jt : (j:ℝ) ≤ T) (Nat.cast_nonneg _)) (Real.exp_pos _).le).trans dust)
  obtain ⟨gates,ends,aux⟩:=signs sl sp mp eq mu K.Gmin K.ta K.fc K.first K.gain K.exit θ zn
  have sp':0 < σ:=by linarith only [sp]
  have scale:1/(8*σ)=2*(1/(16*σ)):=by ring
  have tau:4*(1/(64*σ))=1/(16*σ):=by ring
  constructor
  · intro i;have h:=err T le_rfl (.inl i);dsimp only [S,rows] at h; rwa [ends i] at h
  constructor
  · intro k;have h:=(abs_le.mp (err T le_rfl (.inr k))).1
    have z:=aux k;change _ ≤ S T (.inr k) at z;rw [scale] at z;rw [tau];linarith only [z,h,db]
  · intro j jt;cases j with
    | zero =>
      obtain ⟨v,_⟩:=onto (.inr none)
      exact ⟨v,by simp [P,point]⟩
    | succ j =>
      let b:=decide (j%2=0)
      have on:emit (I:=I) j (.inr (some b))=1:=by by_cases e:j%2=0 <;> simp [b,e,emit]
      have neg:S j (.inr (some b)) ≤ -(1/(8*σ)):=by
        obtain h|h:=gates j (by omega) (.inr (some b))
        · linarith only [h.1,on]
        · exact h.2
      obtain ⟨i,hi⟩:=onto (.inr (some b))
      refine ⟨i,?_⟩
      rw [hi,one_div,←Real.sigmoid_zero]
      apply Real.sigmoid_monotone
      have e:=(abs_le.mp (err j (by omega) (.inr (some b)))).2
      rw [scale] at neg
      apply neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp ?_)
      linarith only [db,e,neg,show 0 ≤ 1/(16*σ) by positivity]

lemma burnEnd {x:I→E} {θ:I→ℝ} {c σ s m M a B d:ℝ} (K:Kit x θ c σ s m M)
    (T:ℕ) (tag:L→I ⊕ Option Bool) (onto:Function.Surjective tag)
    (bp:0 ≤ B)(mp:1 ≤ m)(sl:9/10 ≤ s)(sp:256 ≤ σ)
    (eq:M=m*((T:ℝ)+1))(mu:M ≤ m*σ/8)(ss:s=1-((Fintype.card I:ℝ)-1)*a)
    (gram:∀i j,⟪x i,x j⟫=column a i j)(sz:∀i,‖rows K i‖ ≤ 1)(zn:∀i,0 ≤ θ i)
    (cnt:∀φ:I ⊕ Option Bool→ℝ, (∑j,φ (tag j))= (∑i,φ (.inl i))+
      m*(φ (.inr none)+φ (.inr (some true))+φ (.inr (some false))))
    (dust:(T:ℝ)*Fintype.card L*Real.exp (-(B*(1/(16*σ)))) ≤ d)(db:d ≤ 1/(16*σ)):
    let P:=point (rows K ∘ tag) B
    (∀i,|⟪P (T+1),x i⟫-θ i| ≤ d) ∧
      (∀k,4*(1/(64*σ)) ≤ ⟪P (T+1),rows K (.inr k)⟫) ∧
      (∀t<T+1,∃i,1/2 ≤ Real.sigmoid (-(B*⟪P t,rows K (tag i)⟫))) := by
  have sumGram (i): ∑j,⟪x j,x i⟫=s:=by
    have id:=gram_sum a (fun _:I=>(1:ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at id
    simp_rw [gram];rw [id,ss];ring
  exact burnEndOfGram K T tag onto bp mp sl sp eq mu sumGram sz zn cnt dust db

end LongTails.Proofs.SeparableLogisticSeededStart

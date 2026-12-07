import LongTails.Proofs.SeparableLogisticExactCalendar.Controls
open Real LongTails.Proofs.SeparableLogisticObtuse LongTails.Proofs.SeparableLogisticBoxInverse
namespace LongTails.Proofs.SeparableLogisticExactCalendar
variable {I:Type*} [Fintype I] [DecidableEq I]
noncomputable section
def cap (M Z E X:ℝ)(T:ℕ)(act:ℕ→I) : bank I T→ℝ
  | .inl _=>M
  | .inr (_,none)=>X
  | .inr (t,some i)=>if i=act t then Z else E

structure Gates (r:ℕ)(f s A B ζ δ M:ℝ) : Prop where
  hot : 0<B
  angle : 0<ζ
  half : ζ≤1/2
  pivot : 0<δ
  mass : 0≤M
  core : 2*M≤s
  inactive : M≤A
  reserve : M+r*exp (-(B*f*δ/2))+s*exp (-(B*A))≤1/2
  small : exp (-(B*f*δ/2))≤ζ*f*δ/2
  ghosts : r*exp (-(B*A))≤δ/4
  scale : log (2/δ)/B≤ζ*δ/2

lemma gates {G:I→I→ℝ}{f s A B ζ δ M m:ℝ}(net:Network G f s)(C:Gates (Fintype.card I) f s A B ζ δ M)
    (v:I→ℝ)(vn:∀i,0≤v i)(mass:∑i,v i≤M)(T:ℕ)(act:ℕ→I)(pivot:∀t<T,δ≤plan ζ G v act t (act t))
    (mp:0≤m)(g:ℝ)(w:(I→ℝ)→I→ℝ)(wn:∀a,(∀i,0≤a i ∧ a i≤M)→∀i,0≤w a i)
    (x:bank I T→ℝ)(hx:x∈Set.Icc 0 (cap M (ζ*δ/2) (exp (-(B*f*δ/2))) (exp (-(B*A))) T act)):
    update G s m g A B v act w x∈Set.Icc 0 (cap M (ζ*δ/2) (exp (-(B*f*δ/2))) (exp (-(B*A))) T act) ∧
    ∀t:Fin T, δ/2≤dose G s (anchor x) v act (read x) t (act t) ∧ dose G s (anchor x) v act (read x) t (act t)≤1/2:=by
  let E:=exp (-(B*f*δ/2))
  let X:=exp (-(B*A))
  let p:=read x
  let a:=anchor x
  let y:=path G s a v act p
  let q:=dose G s a v act p
  have ab(i):0≤a i ∧ a i≤M:=⟨hx.1 (.inl i),hx.2 (.inl i)⟩
  have valid(i):0≤a i ∧ 2*a i≤s:=⟨(ab i).1,by linarith only [(ab i).2,C.core]⟩
  have banked (t)(ht:t<T)(j:Option I):0≤p t j ∧ p t j≤cap M (ζ*δ/2) E X T act (.inr (⟨t,ht⟩,j)):=by
    dsimp only [p,read];rw [dite_eq_left ht];exact ⟨hx.1 _,hx.2 _⟩
  have heat(t)(ht:t<T):0≤p t (some (act t)) ∧ p t (some (act t))≤ζ*δ/2:=by simpa only [cap,ite_true] using banked t ht (some (act t))
  have ghost(t)(ht:t<T):0≤p t none ∧ p t none≤X:=banked t ht none
  have cold(t)(ht:t<T)(j)(ne:j≠act t):0≤p t (some j) ∧ p t (some j)≤E:=by simpa only [cap,ite_eq_right ne] using banked t ht (some j)
  have α:ζ≤1:=C.half.trans (by norm_num)
  have stable:=amortized C.angle.le α net a v act p T valid vn mass pivot C.pivot C.small heat ghost cold (exp_pos _).le C.ghosts
  have yp(t)(ht:t≤T)(j):0≤y t j:=(planPos α net v vn act t j).trans ((stable t ht).1 j)
  have ym(t)(ht:t≤T)(j):y t j≤M:=by
    obtain ⟨_,paid,pos⟩:=stable t ht
    have acc:0≤∑k∈Finset.range t,∑l,q k l:=Finset.sum_nonneg fun k hk=>Finset.sum_nonneg fun l _=>(pos k (Finset.mem_range.mp hk)).1 l
    have h:=Finset.single_le_sum (s:=Finset.univ) (fun i _=>yp t ht i) (Finset.mem_univ j)
    change (∑j,y t j)+s/2*(∑k∈Finset.range t,∑j,q k j)≤M at paid
    nlinarith only [mul_nonneg net.slack acc,paid,h]
  have cost (t)(ht:t<T): (∀j,0≤q t j) ∧ δ/2≤q t (act t) ∧ q t (act t)≤1/2:=by
    have h:=(stable T le_rfl).2.2 t ht
    exact ⟨h.1,h.2.1,h.2.2.trans C.reserve⟩
  have score(t:Fin T):A≤passive G s m g A v act w x t:=by
    let ax:=axial G s m g A v act x t
    have ax0:A≤ax:=by
      apply le_add_of_nonneg_right
      apply mul_nonneg (sq_nonneg _) (Finset.sum_nonneg _)
      intro k hk;have kt: k<T:=(Finset.mem_Ico.mp hk).2
      exact add_nonneg (Finset.sum_nonneg fun j _=>(cost k kt).1 j) (mul_nonneg mp (ghost k kt).1)
    have w0:=wn a ab
    have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mul_le_mul_of_nonneg_left ((ym (t+1) (by omega) j).trans (C.inactive.trans ax0)) (w0 j))
    rw [←Finset.sum_mul] at sum
    change A≤(1+∑j,w a j)*ax-∑j,w a j*y (t+1) j
    nlinarith only [ax0,sum]
  have bounds (j:bank I T):0≤update G s m g A B v act w x j ∧ update G s m g A B v act w x j≤cap M (ζ*δ/2) E X T act j:=by
    cases j with
    | inl i=>exact ⟨yp T le_rfl i,ym T le_rfl i⟩
    | inr b=>rcases b with ⟨t,_|j⟩
             · refine ⟨sigmoid_nonneg _,(LongTails.Proofs.SeparableLogisticFiring.sigmoid_neg_le_exp _).trans (exp_le_exp.mpr ?_)⟩
               exact neg_le_neg (mul_le_mul_of_nonneg_left (score t) C.hot.le)
             · by_cases eq:j=act t
               · subst j
                 simp only [update,cap,ite_true]
                 let k:=q t (act t)
                 have kp:0<k:=lt_of_lt_of_le (half_pos C.pivot) (cost t t.isLt).2.1
                 have kh:k≤1/2:=(cost t t.isLt).2.2
                 have h0:1≤(1-k)/k:=(one_le_div kp).mpr (by linarith only [kh])
                 have h1:(1-k)/k≤2/δ:=(div_le_div_iff₀ kp C.pivot).mpr (by nlinarith only [(cost t t.isLt).2.1,mul_nonneg kp.le C.pivot.le])
                 change 0≤odds k/B ∧ odds k/B≤_
                 exact ⟨div_nonneg (log_nonneg h0) C.hot.le,(div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans_le h0) h1) C.hot.le).trans C.scale⟩
               · simp only [update,cap,ite_eq_right eq]
                 have lower:= (stable (t+1) (by omega)).1 j
                 change plan ζ G v act t j-plan ζ G v act t (act t)*mild ζ G (act t) j≤y (t+1) j at lower
                 rw [mild,ite_eq_right (Ne.symm eq)] at lower
                 have fee:=net.floor (act t) j eq
                 have pv:=planPos α net v vn act t
                 have pos:=pivot t t.isLt
                 have unit:(1-ζ)*f ≥ f/2:=by nlinarith only [mul_le_mul_of_nonneg_right C.half net.angle]
                 have ch: f*δ/2≤y (t+1) j:=by
                   have raw:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fee (sub_nonneg.mpr α)) (pv (act t))
                   nlinarith only [raw,lower,pv j,mul_le_mul_of_nonneg_left pos (mul_nonneg (sub_nonneg.mpr α) net.angle),mul_le_mul_of_nonneg_right unit C.pivot.le]
                 exact ⟨sigmoid_nonneg _,(LongTails.Proofs.SeparableLogisticFiring.sigmoid_neg_le_exp _).trans (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left ch C.hot.le]:-(B*y (t+1) j)≤ -(B*f*δ/2)))⟩
  exact ⟨⟨fun j=>(bounds j).1,fun j=>(bounds j).2⟩,fun t=>(cost t t.isLt).2⟩
end
end LongTails.Proofs.SeparableLogisticExactCalendar

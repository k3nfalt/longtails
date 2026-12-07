import LongTails.Proofs.SeparableLogisticExactCalendar.Path
import LongTails.Proofs.SeparableLogisticFourPoint.FourBox
open Real LongTails.Proofs.SeparableLogisticBoxInverse
namespace LongTails.Proofs.SeparableLogisticExactCalendar
variable {I:Type*} [Fintype I] [DecidableEq I]
noncomputable section
def bank (I:Type*) (T:ℕ):= I ⊕ (Fin T × Option I)
instance {T:ℕ}:Fintype (bank I T):=inferInstanceAs (Fintype (I ⊕ (Fin T × Option I)))
instance {T:ℕ}:DecidableEq (bank I T):=inferInstanceAs (DecidableEq (I ⊕ (Fin T × Option I)))
def read {T:ℕ}(x:bank I T→ℝ)(t:ℕ)(j:Option I):ℝ:=
  if h:t<T then x (.inr (⟨t,h⟩,j)) else 0
def anchor {T:ℕ}(x:bank I T→ℝ)(j:I):ℝ:=x (.inl j)
omit [Fintype I] [DecidableEq I] in
@[fun_prop] lemma readContinuous {T:ℕ}(t:ℕ)(j:Option I):Continuous (fun x:bank I T→ℝ=>read x t j):=by
  unfold read;split
  · exact continuous_apply _
  · exact continuous_const

lemma amountContinuous {P:Type*}[TopologicalSpace P](G:I→I→ℝ)(s:ℝ)(a v e:P→I→ℝ)(i j:I)(z ξ:P→ℝ)
    (ac:∀k,Continuous (fun x=>a x k))(vc:∀k,Continuous (fun x=>v x k))(ec:∀k,Continuous (fun x=>e x k))(zc:Continuous z)(xc:Continuous ξ):
    Continuous (fun x=>amount G s (a x) (v x) (e x) i (z x) (ξ x) j):=by
  by_cases eq:j=i
  · simp only [amount,ite_eq_left eq];fun_prop
  · simp only [amount,ite_eq_right eq];exact ec j

@[fun_prop] lemma pathContinuous {T:ℕ}(G:I→I→ℝ)(s:ℝ)(v:I→ℝ)(act:ℕ→I)(t:ℕ)(j:I):
    Continuous (fun x:bank I T→ℝ=>path G s (anchor x) v act (read x) t j):=by
  induction t generalizing j with
  | zero => exact continuous_const
  | succ t ih =>
    have q (k):Continuous (fun x:bank I T→ℝ=>amount G s (anchor x) (path G s (anchor x) v act (read x) t) (fun i=>read x t (some i)) (act t) (read x t (some (act t))) (read x t none) k):=
      amountContinuous G s _ _ _ (act t) k _ _ (fun _=>continuous_apply _) ih (fun _=>readContinuous ..) (readContinuous ..) (readContinuous ..)
    dsimp only [path,previous]
    have ac(k:I):Continuous (fun x:bank I T→ℝ=>anchor x k):=continuous_apply _
    fun_prop
@[fun_prop] lemma doseContinuous {T:ℕ}(G:I→I→ℝ)(s:ℝ)(v:I→ℝ)(act:ℕ→I)(t:ℕ)(j:I):
    Continuous (fun x:bank I T→ℝ=>dose G s (anchor x) v act (read x) t j):=
  amountContinuous G s _ _ _ (act t) j _ _ (fun _=>continuous_apply _) (fun _=>pathContinuous ..) (fun _=>readContinuous ..) (readContinuous ..) (readContinuous ..)
def axial {T:ℕ}(G:I→I→ℝ)(s m g A:ℝ)(v:I→ℝ)(act:ℕ→I)(x:bank I T→ℝ)(t:ℕ):ℝ:=
  A+g^2*(∑j∈Finset.Ico (t+1) T,((∑i,dose G s (anchor x) v act (read x) j i)+m*read x j none))
def passive {T:ℕ}(G:I→I→ℝ)(s m g A:ℝ)(v:I→ℝ)(act:ℕ→I)(w:(I→ℝ)→I→ℝ)(x:bank I T→ℝ)(t:ℕ):ℝ:=
  (1+∑i,w (anchor x) i)*axial G s m g A v act x t - ∑i,w (anchor x) i*path G s (anchor x) v act (read x) (t+1) i
lemma passiveContinuous {T:ℕ}(G:I→I→ℝ)(s m g A:ℝ)(v:I→ℝ)(act:ℕ→I)(w:(I→ℝ)→I→ℝ)(cw:Continuous w)(t:ℕ):
    Continuous (fun x:bank I T→ℝ=>passive G s m g A v act w x t):=by
  have ca:Continuous (anchor (I:=I) (T:=T)):=continuous_pi fun i=>continuous_apply _
  have tw (i:I):Continuous (fun x:bank I T→ℝ=>w (anchor x) i):=(continuous_apply i).comp (cw.comp ca)
  have sc (j i):Continuous (fun x:bank I T→ℝ=>path G s (anchor x) v act (read x) j i):=pathContinuous ..
  have dc (j i):Continuous (fun x:bank I T→ℝ=>dose G s (anchor x) v act (read x) j i):=doseContinuous ..
  dsimp only [passive,axial]
  fun_prop (disch:=first | apply tw | apply sc | apply dc | apply readContinuous)

def update {T:ℕ}(G:I→I→ℝ)(s m g A B:ℝ)(v:I→ℝ)(act:ℕ→I)(w:(I→ℝ)→I→ℝ)(x:bank I T→ℝ) : bank I T→ℝ
  | .inl i=>path G s (anchor x) v act (read x) T i
  | .inr (t,none)=>Real.sigmoid (-(B*passive G s m g A v act w x t))
  | .inr (t,some i)=>if i=act t then odds (dose G s (anchor x) v act (read x) t i)/B
    else Real.sigmoid (-(B*path G s (anchor x) v act (read x) (t+1) i))
end
end LongTails.Proofs.SeparableLogisticExactCalendar

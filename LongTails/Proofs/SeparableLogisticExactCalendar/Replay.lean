import LongTails.Proofs.SeparableLogisticExactCalendar.Shooting
open Real
namespace LongTails.Proofs.SeparableLogisticExactCalendar
variable {I:Type*} [Fintype I] [DecidableEq I]
noncomputable section
def axisTail {T:ℕ}(G:I→I→ℝ)(s m g A:ℝ)(v:I→ℝ)(act:ℕ→I)(x:bank I T→ℝ)(t:ℕ):ℝ:=
  A+g^2*(∑j∈Finset.Ico t T,((∑i,dose G s (anchor x) v act (read x) j i)+m*read x j none))
def helperScore (weights core:I→ℝ)(l:ℝ):ℝ:=(1+∑i,weights i)*l-∑i,weights i*core i
lemma replay {G:I→I→ℝ}{s m g A B δ:ℝ}{v:I→ℝ}{T:ℕ}{act:ℕ→I}{w:(I→ℝ)→I→ℝ}
    (x:bank I T→ℝ)(init:path G s (anchor x) v act (read x) T=anchor x)
    (ok:∀t:Fin T,(read x t none=sigmoid (-(B*passive G s m g A v act w x t))) ∧
        (∀i,dose G s (anchor x) v act (read x) t i=sigmoid (-(B*path G s (anchor x) v act (read x) (t+1) i))) ∧
        δ/2≤dose G s (anchor x) v act (read x) t (act t))
    (core:ℕ→I→ℝ)(l:ℕ→ℝ)(first:core 0=anchor x)(at0:l 0=A)
    (step:∀j<T,
       let q:=fun i=>sigmoid (-(B*core j i))
       let ξ:=sigmoid (-(B*helperScore (w (anchor x)) (core j) (l j)))
       (∀i,core (j+1) i=core j i+(∑k,q k*G k i)+(2*anchor x i-s)*ξ) ∧
       l (j+1)=l j+g^2*((∑k,q k)+m*ξ)):
    ∀j<T,∃i,δ/2≤sigmoid (-(B*core j i)):=by
  let y:=path G s (anchor x) v act (read x)
  let q:=dose G s (anchor x) v act (read x)
  let a:=axisTail G s m g A v act x
  have matchAt:∀j≤T,core j=y (T-j) ∧ l j=a (T-j):=by
    intro j
    induction j with
    | zero =>intro _;exact ⟨by simpa [y,init] using first,by simpa [a,axisTail] using at0⟩
    | succ j ih =>
      intro hj
      let t:=T-(j+1)
      have eq:T-j=t+1:=by dsimp only [t];omega
      have tm:t<T:=by dsimp only [t];omega
      obtain ⟨hcore,hl⟩:=ih (by omega)
      rw [eq] at hcore hl
      have cert:=ok ⟨t,tm⟩
      have hq(i):sigmoid (-(B*core j i))=q t i:=by rw [hcore];exact (cert.2.1 i).symm
      have hξ:sigmoid (-(B*helperScore (w (anchor x)) (core j) (l j)))=read x t none:=by rw [hcore,hl];exact cert.1.symm
      obtain ⟨scores,axis⟩:=step j (by omega)
      dsimp only at scores axis
      simp_rw [hq] at scores axis
      rw [hξ] at axis
      have e:a t=a (t+1)+g^2*((∑k,q t k)+m*read x t none):=by
        dsimp only [a,axisTail]
        rw [Finset.sum_eq_sum_Ico_succ_bot tm]
        dsimp only [q];ring
      refine ⟨funext fun i=>?_,by dsimp only [t] at e;linarith only [axis,hl,e]⟩
      have one:=scores i;rw [hξ,hcore] at one
      have balance:y (t+1) i=y t i-(∑k,q t k*G k i)+(s-2*anchor x i)*read x t none:=rfl
      change core (j+1) i=y t i
      linarith only [one,balance]
  intro j hj
  let t:=T-(j+1)
  have eq:T-j=t+1:=by dsimp only [t];omega
  have cert:=ok ⟨t,by dsimp only [t];omega⟩
  refine ⟨act t,?_⟩
  rw [(matchAt j hj.le).1,eq]
  exact cert.2.2.trans (cert.2.1 _).le
end
end LongTails.Proofs.SeparableLogisticExactCalendar

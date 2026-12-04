import LongTails.Proofs.SeparableLogisticPeriodicResponse
import LongTails.Proofs.SeparableLogisticPeriodicWitness

namespace LongTails.Proofs.SeparableLogisticPeriodicReplay

open SeparableLogisticPeriodicSpill SeparableLogisticPeriodicResponse

variable {T:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]

lemma past_sum (f:ℕ→ℝ) (t:Fin T) :
    (∑s:Fin T,if s<t then f s else 0)=∑s∈Finset.range t.val,f s := by
  have hn:(∑s:Fin T,if (s:ℕ)<(t:ℕ) then f s else 0)=
      ∑s∈Finset.range T,if s<t.val then f s else 0 := Fin.sum_univ_eq_sum_range (fun s:ℕ=>if s<t.val then f s else 0) T
  rw [show (∑s:Fin T,if s<t then f s else 0)=(∑s:Fin T,if (s:ℕ)<(t:ℕ) then f s else 0) from rfl,hn]
  rw [← Finset.sum_subset (f:=fun s=>if s<t.val then f s else 0) (Finset.range_mono t.isLt.le)
    (fun j _ hj=>ite_eq_right (fun h=>hj (Finset.mem_range.mpr h)))]
  exact Finset.sum_congr rfl (fun j hj=>ite_eq_left (Finset.mem_range.mp hj))

noncomputable def doses (p:Input (Fin T) ι) (a:Fin T→ℝ) (row:Fin T→ι) (ν:ℝ) (s:ℕ) (j:ι) : ℝ :=
  if hs:s<T then if j=row ⟨s,hs⟩ then a ⟨s,hs⟩ else ν*p (.inr (⟨s,hs⟩,j)) else 0

noncomputable def base (b:ι→ℝ) (a:Fin T→ℝ) (row:Fin T→ι) (G:ι→ι→ℝ) (t:Fin T) (i:ι) : ℝ :=
  b i+∑s:Fin T,if s<t then a s*G (row s) i else 0

lemma replay (p:Input (Fin T) ι) (a:Fin T→ℝ) (row:Fin T→ι) (ν:ℝ) (b:ι→ℝ) (G:ι→ι→ℝ) (t:Fin T) (i:ι) :
    b i+(∑s∈Finset.range t.val,∑j,doses p a row ν s j*G j i)=base b a row G t i+spill p G ν row t i := by
  unfold base spill
  rw [←past_sum (fun s=>∑j,doses p a row ν s j*G j i) t,Finset.mul_sum,add_assoc,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  by_cases st:s<t
  · simp only [st,true_and,ite_true,doses,dite_eq_left s.isLt,Finset.mul_sum]
    have part (j:ι):
        (if j=row s then a s else ν*p (.inr (s,j)))*G j i=
        (if j=row s then a s*G j i else 0)+ν*(if j≠row s then p (.inr (s,j))*G j i else 0) := by
      by_cases h:j=row s <;> simp [h,mul_assoc]
    simp_rw [part]
    rw [Finset.sum_add_distrib,Fintype.sum_ite_eq']
  · simp [st]

lemma run (p:Input (Fin T) ι) (a odds:Fin T→ℝ) (row:Fin T→ι) (ν:ℝ) (b gain:ι→ℝ) (G:ι→ι→ℝ)
    (prescribed:∀t,gain (row t)*Real.sigmoid (-(odds t))=a t)
    (sol:∀t i,gain i*Real.sigmoid (-(base b a row G t i+spill p G ν row t i))=
      if i=row t then gain i*Real.sigmoid (-(odds t)) else ν*p (.inr (t,i))) :
    ∀s<T,∀i,gain i*Real.sigmoid (-(b i+∑r∈Finset.range s,∑j,doses p a row ν r j*G j i))=doses p a row ν s i := by
  intro s hs i
  let t:Fin T:=⟨s,hs⟩
  rw [replay p a row ν b G t i,sol,doses,dite_eq_left hs]
  by_cases hi:i=row t
  · subst i;simpa [t] using prescribed t
  · change (if i=row t then _ else _)=(if i=row t then _ else _)
    rw [ite_eq_right hi,ite_eq_right hi]

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma witness {p:Params} (m:Option ι→ℕ) (mp:∀i,0<m i) (count:∑i,m i=(p.n:ℕ))
    (r:ι) {g h η:ℝ} (gp:0<g) (Rp:0<p.R) (scale:p.R*g=p.γ) (hp:0<h) (stepSize:h=η*p.R^2)
    (a odds:Fin T→ℝ) (row:Fin T→Option ι) (gain:Option ι→ℝ) (gains:∀i,gain i=h*(m i/(p.n:ℝ)))
    (prescribed:∀t,gain (row t)*Real.sigmoid (-(odds t))=a t)
    (big:∀t,p.ε*h<a t) (he:p.ε<Real.log 2)
    (G:Input (Fin T) (Option ι)→Option ι→Option ι→ℝ) (b:Input (Fin T) (Option ι)→Option ι→ℝ)
    (init:∀v,box v → ∀i,(∑j,gain j/2*G v j i)=b v i)
    (ax:∀v,box v → ∀i,G v none i=g^2) (xa:∀v,box v → ∀i,G v i none=g^2)
    (unit:∀v,box v → G v (some r) (some r)=1)
    (ps:∀v,box v → Matrix.PosSemidef (fun i j:ι=>G v (some i) (some j)-g^2))
    {ν K M B σ:ℝ} (vp:0<ν) (sp:0<σ) (su:σ≤1) (kp:0≤K) (bg:∀i,0≤gain i ∧ gain i≤B)
    (gn:∀v,box v → ∀i j,|G v i j|≤1)
    (lip:∀v w,box v → box w → ∀i j,|G v i j-G w i j|≤K*‖v-w‖)
    (sc:∀v w,box v → box w → ∀t i,|base (b v) a row (G v) t i-base (b w) a row (G w) t i|≤K*‖v-w‖)
    (cold:∀v,box v → ∀t i,i≠row t → M+1≤base (b v) a row (G v) t i)
    (hit:∀v,box v → ∀t,base (b v) a row (G v) t (row t)=odds t+σ*v (.inl t))
    (small:ν*(T*(Fintype.card (Option ι)):ℝ)*(1+K)≤σ/4)
    (room:B*Real.exp (-M)*(1+K)≤ν/4) :
    ∃I:Instance p,∀t≤T,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨v,bv,sol⟩:=shoot row gain odds G (fun v=>base (b v) a row (G v)) vp sp su kp bg gn lip sc cold hit small room
  refine SeparableLogisticPeriodicWitness.of_gram m mp count r gp Rp scale hp stepSize (G v) (ax v bv) (xa v bv)
    (fun i=>(le_abs_self _).trans (gn v bv i i)) (unit v bv) (ps v bv) (b v) ?_ (doses v a row ν) T ?_ ?_ he
  · simpa only [←gains] using init v bv
  · simpa only [←gains] using run v a odds row ν (b v) gain (G v) prescribed sol
  · intro t ht
    exact ⟨row ⟨t,ht⟩,by simpa [doses,ht] using big ⟨t,ht⟩⟩

end LongTails.Proofs.SeparableLogisticPeriodicReplay

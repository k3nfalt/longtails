import LongTails.Proofs.SeparableLogisticPeriodicSpill

namespace LongTails.Proofs.SeparableLogisticPeriodicResponse

open SeparableLogisticPeriodicSpill

variable {T:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]

lemma sigmoid_exp (x:ℝ) : Real.sigmoid x≤Real.exp x := by
  rw [Real.sigmoid_def,inv_eq_one_div,div_le_iff₀ (by positivity),mul_add,mul_one,←Real.exp_add]
  simp [le_of_lt (Real.exp_pos x)]

def box (p:Input (Fin T) ι) := ∀ k,|p k|≤1

lemma shoot (row:Fin T→ι) (gain:ι→ℝ) (odds:Fin T→ℝ)
    (G:Input (Fin T) ι→ι→ι→ℝ) (S:Input (Fin T) ι→Fin T→ι→ℝ)
    {ν K M B σ:ℝ} (vp:0<ν) (sp:0<σ) (su:σ≤1) (kp:0≤K) (bg:∀i,0≤gain i ∧ gain i≤B)
    (gn:∀p,box p → ∀i j,|G p i j|≤1)
    (lip:∀p w,box p → box w → ∀i j,|G p i j-G w i j|≤K*‖p-w‖)
    (sc:∀p w,box p → box w → ∀t i,|S p t i-S w t i|≤K*‖p-w‖)
    (cold:∀p,box p → ∀t i,i≠row t → M+1≤S p t i)
    (hit:∀p,box p → ∀t,S p t (row t)=odds t+σ*p (.inl t))
    (small:ν*(T*(Fintype.card ι):ℝ)*(1+K)≤σ/4)
    (room:B*Real.exp (-M)*(1+K)≤ν/4) :
    ∃p:Input (Fin T) ι,box p ∧
      ∀t i,let E:=spill p (G p) ν row t i
           gain i*Real.sigmoid (-(S p t i+E))=
             if i=row t then gain i*Real.sigmoid (-(odds t)) else ν*p (.inr (t,i)) := by
  classical
  let D:=fun p t i=>spill p (G p) ν row t i
  let Y:=fun p t i=>S p t i+D p t i
  let F:=fun p:Input (Fin T) ι=>fun k:Fin T ⊕ Fin T×ι=>match k with
    | .inl t=> -(D p t (row t))/σ
    | .inr (t,i)=>if i=row t then 0 else gain i*Real.sigmoid (-(Y p t i))/ν
  have db (p) (b:box p) t i : |D p t i|≤σ/4 := by
    apply (bound p (G p) ν row t i b (gn p b) vp.le).trans
    nlinarith only [small,mul_nonneg (by positivity : 0≤ν*(T*(Fintype.card ι):ℝ)) kp]
  have dl (p w) (a:box p) (b:box w) t i : |D p t i-D w t i|≤(σ/4)*‖p-w‖ :=
    (diff p w (G p) (G w) ν row t i b (gn p a) vp.le kp (lip p w a b)).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  have yl (p w) (a:box p) (b:box w) t i : |Y p t i-Y w t i|≤(1+K)*‖p-w‖ := by
    dsimp only [Y];rw [show S p t i+D p t i-(S w t i+D w t i)=(S p t i-S w t i)+(D p t i-D w t i) by ring]
    apply (abs_add_le _ _).trans
    nlinarith only [sc p w a b t i,dl p w a b t i,mul_le_mul_of_nonneg_right su (norm_nonneg (p-w)),norm_nonneg (p-w)]
  have low (p) (b:box p) t i (h:i≠row t) : M≤Y p t i := by
    dsimp only [Y];linarith only [cold p b t i h,su,(abs_le.mp (db p b t i)).1]
  have amp (i:ι) : gain i*Real.exp (-M)≤ν/4 := by
    have bb:=(bg i).1.trans (bg i).2
    have hn:0≤B*Real.exp (-M):=by positivity
    nlinarith only [mul_le_mul_of_nonneg_right (bg i).2 (Real.exp_nonneg (-M)),room,mul_nonneg hn kp]
  have scaled (p) (b:box p) t i (h:i≠row t) : |gain i*Real.sigmoid (-(Y p t i))/ν|≤1 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (bg i).1 (Real.sigmoid_nonneg _)) vp.le),div_le_one vp]
    have sg:=(sigmoid_exp _).trans (Real.exp_le_exp.mpr (neg_le_neg (low p b t i h)))
    linarith only [mul_le_mul_of_nonneg_left sg (bg i).1,amp i,vp]
  have interval (p:Input (Fin T) ι) : p∈Set.Icc (fun _=> -1) (fun _=>1) ↔ box p := by
    constructor
    · intro h k;exact abs_le.mpr ⟨h.1 k,h.2 k⟩
    · intro h;exact ⟨fun k=>(abs_le.mp (h k)).1,fun k=>(abs_le.mp (h k)).2⟩
  apply Exists.elim (SeparableLogisticBoxInverse.box_fixed (fun _=> -1) (fun _=>1) (fun _=>by norm_num) F ?_ (by norm_num : (0:ℝ)≤1/2) (by norm_num) ?_)
  · intro p sol
    obtain ⟨bp,eq⟩:=sol
    have b:box p:=(interval p).mp bp
    refine ⟨p,b,fun t i=>?_⟩
    by_cases h:i=row t
    · subst i;dsimp only;rw [ite_eq_left rfl,hit p b]
      have own:=congrFun eq (.inl t)
      change -D p t (row t)/σ=p (.inl t) at own
      rw [div_eq_iff sp.ne'] at own
      change gain _*Real.sigmoid (-(odds t+σ*p (.inl t)+D p t (row t)))=_
      rw [show odds t+σ*p (.inl t)+D p t (row t)=odds t by linarith only [own,mul_comm σ (p (.inl t))]]
    · rw [ite_eq_right h]
      have other:=congrFun eq (.inr (t,i))
      change (if i=row t then 0 else gain i*Real.sigmoid (-(Y p t i))/ν)=_ at other
      rw [ite_eq_right h,div_eq_iff vp.ne'] at other
      change gain i*Real.sigmoid (-(Y p t i))=_
      linarith only [other,mul_comm (p (.inr (t,i))) ν]
  · intro p hp
    have b:box p:=(interval p).mp hp
    apply (interval _).mpr
    rintro (t|⟨t,i⟩)
    · change |-(D p t (row t))/σ|≤1
      rw [abs_div,abs_neg,abs_of_pos sp,div_le_one sp];linarith only [db p b t (row t),sp]
    · dsimp only [F];split
      next _=>norm_num
      next h=>exact scaled p b t i h
  · intro p hp w hw k
    have a:box p:=(interval p).mp hp
    have b:box w:=(interval w).mp hw
    rcases k with t|⟨t,i⟩
    · change |-(D p t (row t))/σ- -(D w t (row t))/σ|≤_
      rw [←sub_div,abs_div,abs_of_pos sp,neg_sub_neg,abs_sub_comm,div_le_iff₀ sp]
      nlinarith only [dl p w a b t (row t),mul_nonneg sp.le (norm_nonneg (p-w))]
    · dsimp only [F];split
      next _=>simp
      next h=>
        rw [←sub_div,←mul_sub,abs_div,abs_mul,abs_of_pos vp,abs_of_nonneg (bg i).1]
        have sens:=SeparableLogisticBoxInverse.sigmoid_tail_lip (neg_le_neg (low p a t i h)) (neg_le_neg (low w b t i h))
        rw [neg_sub_neg,abs_sub_comm (Y w t i) (Y p t i)] at sens
        have strong:=mul_le_mul_of_nonneg_left (sens.trans (mul_le_mul_of_nonneg_left (yl p w a b t i) (Real.exp_nonneg _))) (bg i).1
        apply (div_le_iff₀ vp).mpr
        have rate:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bg i).2 (Real.exp_nonneg (-M))) (show 0≤1+K by linarith)
        nlinarith only [strong,mul_le_mul_of_nonneg_right (rate.trans room) (norm_nonneg (p-w)),mul_nonneg vp.le (norm_nonneg (p-w))]

end LongTails.Proofs.SeparableLogisticPeriodicResponse

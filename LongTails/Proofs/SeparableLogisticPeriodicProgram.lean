import LongTails.Proofs.SeparableLogisticPeriodicCalibration
import LongTails.Proofs.SeparableLogisticPeriodicSpill

namespace LongTails.Proofs.SeparableLogisticPeriodicProgram

open SeparableLogisticPeriodicCalibration SeparableLogisticPeriodicSpill

variable {r T:ℕ} {ι κ:Type*} [Fintype ι] [Fintype κ]

noncomputable def matrix (a:Fin r→ℝ) (site:ℕ→ι→Fin T) (p:Input (Fin T) (Row ι κ r))
    (j i:Row ι κ r) : ℝ := cross a (fun u k=>p (.inl (site u k))) j i

noncomputable def shift (a:Fin r→ℝ) (site:ℕ→ι→Fin T) (when_:Fin r⊕κ→Fin T)
    (P:Fin T→Row ι κ r→ℝ) (p:Input (Fin T) (Row ι κ r)) : Row ι κ r→ℝ
  | .inl i=>p (.inl (site 0 i))
  | .inr j=>p (.inl (when_ j))-(∑ k,P (when_ j) k*matrix a site p k (.inr j))

noncomputable def score (a:Fin r→ℝ) (site:ℕ→ι→Fin T) (when_:Fin r⊕κ→Fin T)
    (P:Fin T→Row ι κ r→ℝ) (p:Input (Fin T) (Row ι κ r)) (t:Fin T) (i:Row ι κ r) : ℝ :=
  shift a site when_ P p i+(∑ k,P t k*matrix a site p k i)

lemma hits (a:Fin r→ℝ) (site:ℕ→ι→Fin T) (when_:Fin r⊕κ→Fin T)
    (P:Fin T→Row ι κ r→ℝ) (p:Input (Fin T) (Row ι κ r))
    (row:Fin T→Row ι κ r) (epoch:Fin T→ℕ) (ap:∀j,0<a j) (er:∀t,epoch t≤r)
    (own:∀t i,row t=.inl i → site (epoch t) i=t) (unique:∀t j,row t=.inr j → when_ j=t)
    (past:∀t i,row t=.inl i → ∀j:Fin r,P t (.inr (.inl j))=if (j:ℕ)<epoch t then a j else 0)
    (t:Fin T) : score a site when_ P p t (row t)=p (.inl t) := by
  rcases h:row t with i|j
  · have z:=interpolation a (fun u k=>p (.inl (site u k))) ap (er t) (P t) (past t i h) i
    simpa only [score,shift,matrix,own t i h] using z
  · simp only [score,shift,unique t j h,sub_add_cancel]

omit [Fintype ι] [Fintype κ] in
lemma difference (a:Fin r→ℝ) (site:ℕ→ι→Fin T) (p w:Input (Fin T) (Row ι κ r))
    (j i:Row ι κ r) : matrix a site (p-w) j i=matrix a site p j i-matrix a site w j i := by
  rcases j with j|(j|j) <;> rcases i with i|(i|i) <;> simp [matrix,cross,change] <;> ring

lemma score_sub (a:Fin r→ℝ) (site:ℕ→ι→Fin T) (when_:Fin r⊕κ→Fin T) (P:Fin T→Row ι κ r→ℝ)
    (p w:Input (Fin T) (Row ι κ r)) (t:Fin T) (i:Row ι κ r) :
    score a site when_ P (p-w) t i=score a site when_ P p t i-score a site when_ P w t i := by
  cases i <;> simp only [score,shift,difference,mul_sub,Finset.sum_sub_distrib,Pi.sub_apply] <;> ring

lemma limits (a:Fin r→ℝ) (site:ℕ→ι→Fin T) (when_:Fin r⊕κ→Fin T) (P:Fin T→Row ι κ r→ℝ)
    (p:Input (Fin T) (Row ι κ r)) {A M:ℝ} (ap:0<A) (low:∀j,A≤a j)
    (pn:∀t j,0≤P t j) (mn:0≤M) (mass:∀t,∑j,P t j≤M) :
    (∀j i,|matrix a site p j i|≤2*‖p‖/A) ∧
    (∀i,|shift a site when_ P p i|≤(1+2*M/A)*‖p‖) ∧
    ∀t i,|score a site when_ P p t i|≤(1+4*M/A)*‖p‖ := by
  have dp:0≤2*‖p‖/A:=by positivity
  have bound j i:|matrix a site p j i|≤2*‖p‖/A :=
    size a (fun u k=>p (.inl (site u k))) ap low (norm_nonneg _) (fun u k=>norm_le_pi_norm p (.inl (site u k))) j i
  have spend t i : |∑j,P t j*matrix a site p j i|≤M*(2*‖p‖/A) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(show |P t j*matrix a site p j i|≤P t j*(2*‖p‖/A) by
      rw [abs_mul,abs_of_nonneg (pn t j)];exact mul_le_mul_of_nonneg_left (bound _ _) (pn _ _)))).trans
    rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (mass t) dp
  have off (i:Row ι κ r): |shift a site when_ P p i|≤(1+2*M/A)*‖p‖ := by
    cases i with
    | inl i=>
      apply (norm_le_pi_norm p (.inl (site 0 i))).trans
      calc
        ‖p‖ ≤ ‖p‖+M*(2*‖p‖/A) := le_add_of_nonneg_right (mul_nonneg mn dp)
        _ = _ := by ring
    | inr j=>
      apply (abs_sub _ _).trans
      have base:|p (.inl (when_ j))|≤‖p‖:=norm_le_pi_norm p _
      exact (add_le_add base (spend (when_ j) (.inr j))).trans_eq (by ring)
  refine ⟨bound,off,fun t i=>?_⟩
  apply (abs_add_le _ _).trans
  exact (add_le_add (off i) (spend t i)).trans_eq (by ring)

end LongTails.Proofs.SeparableLogisticPeriodicProgram

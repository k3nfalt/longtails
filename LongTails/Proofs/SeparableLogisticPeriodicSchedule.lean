import LongTails.Proofs.SeparableLogisticPeriodicContinuity
import LongTails.Proofs.SeparableLogisticPeriodicProgram

namespace LongTails.Proofs.SeparableLogisticPeriodicSchedule

open SeparableLogisticPeriodicSpill SeparableLogisticPeriodicProgram SeparableLogisticPeriodicCalibration
open SeparableLogisticPeriodicExtended SeparableLogisticPeriodicReplay

variable {T r:ℕ} {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def past {A:Type*} [DecidableEq A] (a:Fin T→ℝ) (row:Fin T→A) (t:Fin T) (j:A) :=
  ∑s:Fin T,if s<t ∧ row s=j then a s else 0

lemma aggregate {A:Type*} [Fintype A] [DecidableEq A] (a:Fin T→ℝ) (row:Fin T→A) (t:Fin T) (f:A→ℝ) :
    (∑j,past a row t j*f j)=(∑s:Fin T,if s<t then a s*f (row s) else 0) := by
  simp only [past,Finset.sum_mul]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro s _
  by_cases st:s<t <;> simp [st,ite_mul]

structure Schedule (T r:ℕ) (ι κ:Type*) [DecidableEq ι] [DecidableEq κ] where
  a : Fin T→ℝ
  row : Fin T→Row ι κ r
  marker : Fin r→ℝ
  site : ℕ→ι→Fin T
  when_ : Fin r⊕κ→Fin T
  epoch : Fin T→ℕ
  nonneg : ∀s,0≤a s
  big : ∀j,1≤marker j
  epochs : ∀t,epoch t≤r
  fine : ∀t i,row t=.inl i → site (epoch t) i=t
  coarse : ∀t j,row t=.inr j → when_ j=t
  fired : ∀t i,row t=.inl i → ∀j:Fin r,past a row t (.inr (.inl j))=if (j:ℕ)<epoch t then marker j else 0

variable (S:Schedule T r ι κ)

abbrev A (ι κ:Type*) (r:ℕ):=Row ι κ r
abbrev Controller (T r:ℕ) (ι κ:Type*) := Input (Fin T) (Key (A ι κ r))

noncomputable def restrictV (v:Controller T r ι κ) : Input (Fin T) (A ι κ r)
  | .inl t=>v (.inl t)
  | .inr _=>0

omit [DecidableEq ι] [DecidableEq κ] in
lemma restricted (v w:Controller T r ι κ) : ‖restrictV v-restrictV w‖≤‖v-w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro (t|j)
  · exact norm_le_pi_norm (v-w) (.inl t)
  · simp [restrictV]

noncomputable def delta (v:Controller T r ι κ) := matrix S.marker S.site (restrictV v)
noncomputable def offset (v:Controller T r ι κ) := shift S.marker S.site S.when_ (past S.a S.row) (restrictV v)

lemma perturb_score (v:Controller T r ι κ) (t:Fin T) (i:A ι κ r) :
    base (offset S v) S.a S.row (delta S v) t i=
      score S.marker S.site S.when_ (past S.a S.row) (restrictV v) t i := by
  unfold base score;rw [aggregate];rfl

lemma intended (v:Controller T r ι κ) (t:Fin T) :
    base (offset S v) S.a S.row (delta S v) t (S.row t)=v (.inl t) := by
  rw [perturb_score]
  exact hits S.marker S.site S.when_ (past S.a S.row) (restrictV v) S.row S.epoch
    (fun j=>lt_of_lt_of_le (by norm_num) (S.big j)) S.epochs S.fine S.coarse S.fired t

lemma control (v w:Controller T r ι κ) {P:ℝ} (pm:0≤P) (sp:∑s,S.a s≤P) :
    (∀i j,|delta S v i j-delta S w i j|≤2*‖v-w‖) ∧
    (∀i,|offset S v i-offset S w i|≤(1+2*P)*‖v-w‖) ∧
    ∀t i,|base (offset S v) S.a S.row (delta S v) t i-base (offset S w) S.a S.row (delta S w) t i|
      ≤(1+4*P)*‖v-w‖ := by
  have pnon t j:0≤past S.a S.row t j :=Finset.sum_nonneg (fun s _=>by
    split
    next _=>exact S.nonneg s
    next _=>rfl)
  have pmass t:(∑j,past S.a S.row t j)≤P := by
    have eq:=aggregate S.a S.row t (fun _=>(1:ℝ))
    simp only [mul_one] at eq
    rw [eq];exact (Finset.sum_le_sum (s:=Finset.univ) (fun s _=>(show (if s<t then S.a s else 0)≤S.a s by split <;> first | rfl | exact S.nonneg s))).trans sp
  let z:=restrictV v-restrictV w
  have lim:=limits S.marker S.site S.when_ (past S.a S.row) z (A:=1) (by norm_num) S.big pnon pm pmass
  simp only [div_one] at lim
  have nz:‖z‖≤‖v-w‖:=restricted v w
  refine ⟨fun i j=>?_,fun i=>?_,fun t i=>?_⟩
  · rw [delta,delta,←difference];exact (lim.1 i j).trans (by linarith)
  · have id:shift S.marker S.site S.when_ (past S.a S.row) z i=offset S v i-offset S w i := by
      cases i <;> simp only [z,offset,shift,difference,mul_sub,Finset.sum_sub_distrib,Pi.sub_apply]
      ring
    rw [←id];exact (lim.2.1 i).trans (mul_le_mul_of_nonneg_left nz (by positivity))
  · rw [perturb_score,perturb_score,←score_sub];exact (lim.2.2 t i).trans (mul_le_mul_of_nonneg_left nz (by positivity))

end LongTails.Proofs.SeparableLogisticPeriodicSchedule

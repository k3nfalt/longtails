import LongTails.Proofs.SeparableLogisticAlternatingStart.Burn
import LongTails.Proofs.SeparableLogisticAlternatingStart.Data
import LongTails.Proofs.SeparableLogisticAlternatingStart.Tail
import LongTails.Proofs.SeparableLogisticRepeatedHorizon

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticAlternatingStart

set_option maxHeartbeats 1500000 in
lemma stoppedTrace {p:Params} {l r:ℕ} (ll:4≤l) (lr:(r:ℝ)≤4*(l:ℝ)^2)
    (rp:0<p.R) {s a B δ d err:ℝ} (ha:0≤a) (ha':a≤1)
    (ss:s=1-((r:ℝ)-1)*a) (sl:9/10 ≤ s) (su:s≤1) (bp:0≤B)
    {cal:List (Fin r)} {u z:Fin r→ℝ} (tr:trace a B δ err cal u z)
    (zn:∀i,0≤z i) (H:LaunchData p l r s a z)
    (ds : d≤1/(28*(l:ℝ))) (d0:(4*l-1:ℕ)*(p.n:ℝ)*Real.exp (-(B*(1/(28*(l:ℝ)))))≤d)
    (e:ℕ→ℝ) (e0:d≤e 0)
    (es:∀t<cal.length,(14*(l:ℝ))*Real.exp (-(B/8))+(1+(r:ℝ)*B)*e t+err≤e (t+1))
    (room:∀t≤cal.length,(∑i,|u i|)+((cal.length:ℝ)-t)*(2*Real.log (2/δ)/B)+(r:ℝ)*e t≤1/32)
    (tiny:(14*(l:ℝ))*cal.length*Real.exp (-(B/8))≤1/100)
    (acc:(p.n:ℝ)*p.ε<1/2) (tailAcc:∀t<cal.length,(p.n:ℝ)*p.ε<δ/2-B*e t) :
    ∀t≤cal.length, p.ε<loss H.data.val ((stoppedStep H.data.val (B*(p.n:ℝ)/p.R^2))^[t] 0) := by
  classical
  let M:=2*(l:ℝ)*(14*l)-1
  let A:=((∑i,z i)-(r:ℝ)*s/2)/(2*M)
  let P:=point (H.X ∘ H.tag) B
  let k:ℝ:=14*l
  have lpos : (4:ℝ)≤l := by exact_mod_cast ll
  have l0 : 0≤(l:ℝ) := Nat.cast_nonneg _
  have lp : 4*(l:ℝ)≤(l:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right lpos l0]
  have M10 : 10≤M := by dsimp [M];nlinarith only [lpos,lp]
  have Mr : 6*(r:ℝ)≤M := by dsimp [M];nlinarith only [lr,lpos,lp]
  have eta : 1/(28*(l:ℝ))≤1/100 := by apply one_div_le_one_div_of_le (by norm_num);linarith
  have bound (i j) : |⟪H.X i,H.X j⟫|≤1 := (abs_real_inner_le_norm ..).trans (by nlinarith only [mul_le_mul (H.bound i) (H.bound j) (norm_nonneg _) (by norm_num:0≤(1:ℝ))])
  have card : (Fintype.card (Helper l):ℝ)=14*(l:ℝ) := by
    simp [Helper,Nat.cast_sub (by omega: 1≤7*l)]
    ring
  have ss' : s=1-((Fintype.card (Fin r):ℝ)-1)*a := by simpa using ss
  obtain ⟨alo,ahi,fdef⟩:=H.pars
  have init (i): ⟪P 1,H.X i⟫=ideal l s H.h H.f A M z 0 i := by
    simpa [P,A] using half (M:=M) ss' z H.tag H.X H.count H.gram (H.cross true) (H.cross false) (H.gg true) (H.gg false) H.off i
  have run0:=run ll sl (M:=M) rfl alo ahi H.hlo H.hhi fdef bp z zn H.tag H.X
    (fun i j=>bound (H.tag i) (H.tag j)) H.count init (H.cross true) (H.cross false) (H.gg true) (H.gg false) H.off
    (by simpa using d0.trans ds)
  have burn (t) (t0:t≤4*l-1) (i) : |⟪P (t+1),H.X (H.tag i)⟫-ideal l s H.h H.f A M z t (H.tag i)|≤d := by
    apply (run0 t t0 i).trans
    simp only [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast t0) (Nat.cast_nonneg _)) (Real.exp_pos _).le).trans d0
  obtain ⟨start,cold,early⟩:=burnEnd ll sl (M:=M) rfl alo ahi H.hlo H.hhi fdef z H.tag H.onto H.X bp (ds.trans eta) burn
  let y:=fun j:Helper l => H.X (.inr (bit l j))
  let x:=fun i:Fin r => H.X (.inl i)
  let P':=fun t:ℕ => P (4*l+t)
  have cross (j i) : -(1/M)≤⟪y j,x i⟫ := by
    rw [show ⟪y j,x i⟫=(z i-s/2)/M from H.cross _ _ , ←neg_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith [zn i]
  have step (t:ℕ) (_:t<cal.length) :
      P' (t+1)=P' t+(∑i,Real.sigmoid (-(B*⟪P' t,x i⟫)) • x i)+(∑j,Real.sigmoid (-(B*⟪P' t,y j⟫)) • y j) := by
    change P (4*l+t)+(∑i,Real.sigmoid (-(B*⟪P' t,H.X (H.tag i)⟫)) • H.X (H.tag i))=_
    rw [rowsum ll H.tag H.count (fun j=>Real.sigmoid (-(B*⟪P' t,H.X j⟫)) • H.X j)]
    exact (add_assoc ..).symm
  have hit:=tailRun x y (P (4*l)) s M ha ha' ss' sl M10 (by simpa using Mr) H.gram cross
    (fun j i=>bound _ _) (fun j i=>(abs_le.mp (bound (.inr (bit l j)) (.inr (bit l i)))).1) bp tr start
    (fun j=>cold (bit l j)) e e0 (by simpa only [card,Fintype.card_fin] using es)
    (by simpa only [Fintype.card_fin] using room) (by simpa only [card] using tiny) P' (by simp [P']) step
  intro t tm
  have miss (v:ℕ) (vm:v≤t) : p.ε<loss H.data.val ((LongTails.Proofs.SeparableLogisticExecution.step H.data.val (B*(p.n:ℝ)/p.R^2))^[v] 0) := by
    have pos : ∃i,(p.n:ℝ)*p.ε<Real.sigmoid (-(B*⟪P v,H.X (H.tag i)⟫)) := by
      by_cases v0:v<4*l
      · obtain ⟨i,fire⟩:=early v v0
        exact ⟨i,acc.trans_le fire⟩
      · let j:=v-4*l
        have vj : 4*l+j=v := by dsimp [j];omega
        have time : j<cal.length := by dsimp [j];omega
        obtain ⟨i,fi⟩:=hit j time
        obtain ⟨i',eq⟩:=H.onto (.inl i)
        refine ⟨i',?_⟩
        rw [eq,←vj]
        exact (tailAcc j time).trans_le fi
    obtain ⟨i,row⟩:=pos
    have hval:=LongTails.Proofs.SeparableLogisticActiveData.row_loss H.data.val ((B/p.R) • P v) i
    rw [score_scaled H.data.val (H.X ∘ H.tag) rp.ne' H.actual B (P v) i] at hval
    rw [path_scaled H.data.val (H.X ∘ H.tag) rp.ne' H.actual]
    apply lt_of_lt_of_le _ hval
    rw [lt_div_iff₀ (by exact_mod_cast p.n.pos:0<(p.n:ℝ))]
    simpa only [mul_comm,Function.comp_apply] using row
  rw [stopped_of_miss H.data.val _ t (fun j h=>miss j h.le)]
  exact miss t le_rfl

end LongTails.Proofs.SeparableLogisticAlternatingStart

import LongTails.Proofs.SeparableLogisticExtremeMargin.MainRisk

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticStable
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleInstance LongTails.Proofs.SeparableLogisticExtremeMargin.GroupedWeights
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k} {p : Shell (centerSpace F)} {B : BulkFrame (Site k) p}
variable {D : MainData F B} {a : Anchor p} {w : Full p} {n : ℕ}

noncomputable def joined (D : MainData F B) (a : Anchor p) (w : Full p) : ℕ→Coords (centerSpace F)
  | 0 => 0
  | t+1 => if t≤p.win.time then bcoord B a w t else pcoord D w (t-(p.win.time+1))

lemma joined_step (z : Matched D a w) (m : Physical D)
    (hm : D.mean 0=p.win.target) (hc : D.center 0=a.center) (t : ℕ) (ht : t<p.Tm) :
    joined D a w (t+1)=joined D a w t+push B w (prob B w (joined D a w t)) := by
  cases t with
  | zero =>
    simp only [joined,Nat.zero_le,ite_true,prob_zero,zero_add];exact burn_first z
  | succ t =>
    by_cases h : t<p.win.time
    · simp only [joined,ite_eq_left (show t+1≤p.win.time by omega),ite_eq_left (show t≤p.win.time by omega)]
      exact burn_succ z t (by omega)
    · by_cases e : t=p.win.time
      · subst t
        simp only [joined,ite_eq_right (show ¬(p.win.time+1≤p.win.time) by omega),Nat.sub_self,ite_eq_left le_rfl]
        rw [←main_handoff z hm hc];exact burn_succ z _ le_rfl
      · have v : ¬t≤p.win.time := by omega
        simp only [joined,ite_eq_right v,ite_eq_right (show ¬t+1≤p.win.time by omega)]
        rw [show t+1-(p.win.time+1)=t-(p.win.time+1)+1 by omega]
        exact physical_succ z m _ (by omega)

lemma joined_risk (z : Matched D a w) (m : Physical D) (hn : 512≤n) (hk : k+1≤n/256)
    (hf : ∀ i,freq B.f p.win.μ p.win.νG B.mover p.ν i=(count k n i:ℝ)/n)
    {ε : ℝ} (hε : ε<Real.log 2) (hb : ε<Real.sigmoid (-16)/16) (hx : ε<F.b*F.M/(64*p.h))
    (t : ℕ) (ht : t≤p.Tm) : ε<LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleLoss.risk k n (logits B w (joined D a w t)) := by
  cases t with
  | zero =>
    have sm : ∑ i,(count k n i:ℝ)=(n:ℝ) := by exact_mod_cast (statistics k n hk hn).1
    have pos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have E (j : Groups k) : logits B w 0 j=0 := by
      rcases j with ((⟨j,i,b⟩|⟨j,b⟩)|(⟨j,b⟩|⟨⟩)) <;> simp [logits,score]
    simp only [joined,LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleLoss.risk,E,term,neg_zero,Real.exp_zero,←Finset.sum_mul,
      ←Finset.sum_div,sm,div_self pos.ne',one_mul]
    convert hε using 2; norm_num
  | succ t =>
    by_cases h : t≤p.win.time
    · rw [joined,ite_eq_left h];exact hb.trans_le (burn_risk z (by omega) _ h)
    · rw [joined,ite_eq_right h];exact hx.trans_le (main_risk m (by omega) hf _ (by omega))

lemma physical_hard (D : MainData F B) (a : Anchor p) (m : Physical D)
    (hm : D.mean 0=p.win.target) (hc : D.center 0=a.center)
    {par : Params} (hR : 0<par.R) (hγ : par.R*p.g=par.γ) (η : ℝ) (hh : p.h=η*par.R^2)
    (hr : (Real.sqrt (127/128)) * p.g₀=p.g) (hg : p.g₀≤1/64) (hκ : p.κ≤1/4)
    (hρ : B.ρ^2=1-2*(1/128:ℝ)^2)
    (hn : 512≤(par.n:ℕ)) (hk : k+1≤(par.n:ℕ)/256)
    (hf : ∀ i,freq B.f p.win.μ p.win.νG B.mover p.ν i=(count k par.n i:ℝ)/par.n)
    (hε : par.ε<Real.log 2) (hb : par.ε<Real.sigmoid (-16)/16) (hx : par.ε<F.b*F.M/(64*p.h)) :
    ∃ I : Instance par,∀ j≤p.Tm,par.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  obtain ⟨w,z⟩ := D.matching a
  have v : ‖w.gate.2.out‖≤p.κ := by simpa only [Shell.gate,disk,Metric.mem_closedBall,dist_zero_right] using w.gate.2.spec
  have ho := w.gate.2.out.property.2
  rw [real_inner_comm] at ho
  obtain ⟨rn,ra,rm⟩ := row_data D m
  apply realize (axis F) w.gate.2.out.val (xs F p.g₀ B.ρ B.y) (fun i j => w.shape (i,j)) B.f
    p.g p.g₀ (Real.sqrt (127/128)) w.gate.1.out p.h η hR hγ hh p.gp (p.frame.1.trans hg)
    ⟨p.gp.le.trans p.frame.1,hg⟩ w.gate.1.spec (Real.sq_sqrt (by norm_num)) (Real.sqrt_nonneg _) hr (projected F D.normalized).1
    (v.trans hκ) ho (fun i j => w.signals.vcap (i,j)) B.fpos B.fn (fun i => by rw [rn i,hρ]) ra rm
    hn hk p.Tm (fun t => packCoord B (joined D a w t)) (map_zero _)
  · intro s hs
    exact pack_step D w _ hf _ _ (joined_step z m hm hc s hs)
  · intro s hs
    change par.ε < ∑ j,((count k par.n j:ℝ)/par.n)*term ⟪packCoord B (joined D a w s),actual B w j⟫
    simp_rw [pack_read D]
    exact joined_risk z m hn hk hf hε hb hx s hs
end LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates

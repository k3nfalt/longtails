import LongTails.Proofs.SeparableLogisticNestedPair.HiddenChronology
import LongTails.Proofs.SeparableLogisticNestedPair.PivotFeedback

namespace LongTails.Proofs.SeparableLogisticNestedPair.Model
open SeparableLogisticMixedPivots (lower Gate)
open ExpandedClock
noncomputable section
variable {K P J : ℕ} {w : Model K P J} {τ t : ℝ}

lemma temp_le_bias (W : Windows w τ t) (k : Fin K) :
    t ≤ w.b := by
  have u := weightRange W.scale W.time w.gates W.fit.core k .third
  have m := mul_le_of_le_one_right W.bp.le (u.1.trans (u.2.trans (by norm_num)))
  linarith only [W.heat,m,W.bp]

lemma macro_guards (W : Windows w τ t) (k : Fin K) (s : Fin (2*P)) (j : Fin J) (p : Bool) :
    let z := w.macroChart k s j p
    |z.p|≤6*w.b ∧ |z.m|≤6*w.b ∧
      w.q*(w.b*lower w.δ P/8192) ≤ (if p then z.m else z.p) := by
  intro z
  have qp : 1/2≤w.q := by dsimp [q];linarith only [W.ku]
  have qu : w.q≤1 := by dsimp [q];linarith only [W.kp]
  have A := (calendar qp qu W.bp W.positive W.tiny W.heat J W.depth
    (blocksAt w.δ w.r w.a w.gates) (K*(2*P)) (blocks_good W.scale W.time w.gates W.fit W.tiny)
    ⟨0,0⟩ ⟨le_rfl,le_rfl,by dsimp [mass];linarith only [W.bp]⟩).2 (blockNo k s) (block_lt k s) j j.isLt
  dsimp only at A
  rw [at_no] at A
  let a:=w.block k s
  let st:=w.track k s j
  change _≤first st (a.left j) ∧ _ ∧ _≤second w.q st (a.left j) (a.right j) ∧
    second w.q st (a.left j) (a.right j)≤5*w.b ∧
    w.q*(w.b*lower w.δ P/8192)≤st.m+w.q*first st (a.left j) ∧
    w.q*(w.b*lower w.δ P/8192)≤(back w.q st (a.left j) (a.right j)).p at A
  have tb:=temp_le_bias W k
  have lo:=(block_fit W k s).lo j
  have hi:=(block_fit W k s).hi j
  have dp:0≤w.q*(w.b*lower w.δ P/8192):=mul_nonneg (by linarith) (by positivity [W.positive,W.bp])
  have vn:0≤second w.q st (a.left j) (a.right j):=(by positivity [W.positive,W.bp] : 0≤w.b*lower w.δ P/8192).trans A.2.2.1
  have uq:=mul_le_of_le_one_left vn qu
  change 0≤a.left j ∧ 0≤a.right j at lo
  change a.left j≤t ∧ a.right j≤t at hi
  have get:=A.2.2.2.1
  have pm:=A.2.2.2.2
  cases p
  · change |(back w.q st (a.left j) (a.right j)).p|≤_ ∧ |a.right j|≤_ ∧ _
    rw [abs_of_nonneg (dp.trans pm.2),abs_of_nonneg lo.2]
    change a.left j+w.q*second w.q st (a.left j) (a.right j)≤_ ∧ _ ∧ _
    exact ⟨by linarith only [hi.1,tb,uq,get],by linarith only [hi.2,tb,W.bp],pm.2⟩
  · change |a.left j|≤_ ∧ |st.m+w.q*first st (a.left j)|≤_ ∧ _
    rw [abs_of_nonneg lo.1,abs_of_nonneg (dp.trans pm.1)]
    change st.m+w.q*first st (a.left j)-a.right j≤5*w.b at get
    exact ⟨by linarith only [hi.1,tb,W.bp],by linarith only [hi.2,get,tb],pm.1⟩

lemma coreChart_room (W : Windows w τ t) (k : Fin K) (a : Gate P) :
    |(w.coreChart k a).p|≤6*w.b ∧ |(w.coreChart k a).m|≤6*w.b ∧
    (a≠.third → w.b*lower w.δ P-t≤(w.coreChart k a).p ∧
      w.b*lower w.δ P-t≤(w.coreChart k a).m) := by
  have tb:=temp_le_bias W k
  cases a with
  | third =>
    have z:=W.fit.mid k
    exact ⟨by change |(w.gates.mid k).p|≤_;linarith only [z.1,tb,W.bp],
      by change |(w.gates.mid k).m|≤_;linarith only [z.2,tb,W.bp],fun h=>False.elim (h rfl)⟩
  | initial =>
    have z:=W.fit.mid k
    obtain ⟨lp,up⟩:=abs_le.mp z.1
    obtain ⟨lm,um⟩:=abs_le.mp z.2
    have u:=weightRange W.scale W.time w.gates W.fit.core k .initial
    have lowerDose:=mul_le_mul_of_nonneg_left u.1 W.bp.le
    have upperDose:=mul_le_of_le_one_right W.bp.le (u.2.trans (by norm_num))
    change w.b*lower w.δ P≤w.b*w.coreWeight k .initial at lowerDose
    change w.b*w.coreWeight k .initial≤w.b at upperDose
    have nn:=mul_nonneg W.bp.le W.positive.le
    change |(w.gates.mid k).p+_|≤_ ∧ |(w.gates.mid k).m+_|≤_ ∧ _
    simp only [coreChart,shift,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,fun _=>⟨by linarith,by linarith⟩⟩
  | pair i side =>
    let s:=rank i side
    have z:=pair_chart W k s
    have lim:=z.2.2
    change (w.track k s 0).p+(w.track k s 0).m≤5*w.b at lim
    change |(w.track k s 0).p|≤_ ∧ |(w.track k s 0).m|≤_ ∧ _
    rw [abs_of_nonneg z.1,abs_of_nonneg z.2.1]
    have O:=block_fit W k s
    have E:=entryBounds W.bp W.positive W.heat O (chart_at W (blockNo k s) (block_lt k s).le)
    have dd:=mul_le_mul_of_nonneg_left O.tlo W.bp.le
    refine ⟨by linarith only [lim,z.2.1,W.bp],by linarith only [lim,z.1,W.bp],fun _=>?_⟩
    change _≤(entered w.b _ _).p+w.b*(w.block k s).dose ∧ _≤(entered w.b _ _).m+w.b*(w.block k s).dose
    exact ⟨by linarith only [dd,E.1,W.tiny],by linarith only [dd,E.2.1,W.tiny]⟩

lemma hot_room (W : Windows w τ t) (k : Fin K) :
    let z := shift w.b (w.after (k.val*(2*P)))
    |z.p|≤6*w.b ∧ |z.m|≤6*w.b ∧ w.b≤z.p ∧ w.b≤z.m := by
  let x:=w.after (k.val*(2*P))
  have H:=chart_at W _ (Nat.mul_le_mul_right (2*P) k.isLt.le)
  change GoodChart w.b x at H
  have cap:=H.2.2
  change x.p+x.m≤w.b/64 at cap
  change |x.p+w.b|≤_ ∧ |x.m+w.b|≤_ ∧ _ ∧ _
  rw [abs_of_nonneg (add_nonneg H.1 W.bp.le),abs_of_nonneg (add_nonneg H.2.1 W.bp.le)]
  exact ⟨by linarith only [H.2.1,cap,W.bp],by linarith only [H.1,cap,W.bp],
    by change _≤x.p+w.b;linarith only [H.1],by change _≤x.m+w.b;linarith only [H.2.1]⟩

lemma macro_lift (W : Windows w τ t) (k : Fin K) (s : Fin (2*P)) (j : Fin J) (p : Bool)
    (v : ℝ) (bv : w.b=w.Kx*v) :
    let base:=w.track k s 0
    let now:=w.macroChart k s j p;
    -(v*avg base)+w.b*(w.b*lower w.δ P/8192)≤ -(v*avg now) := by
  let a:=w.block k s
  let st:=w.track k s 0
  let d:=w.b*lower w.δ P/8192
  have ok (y:ℕ) (hy:y<J) : let z:=walk w.q st a.left a.right y
      d≤first z (a.left y) ∧ d≤second w.q z (a.left y) (a.right y) := by
    exact ⟨(aux_weight W k s ⟨y,hy⟩ true).1,(aux_weight W k s ⟨y,hy⟩ false).1⟩
  have uv : w.Kx*(-v)+(0:ℝ)≤ -w.b := by rw [bv];ring_nf;exact le_rfl
  have uu : w.Kx*(-v)-(0:ℝ)≤ -w.b := by linarith only [uv]
  have H:=oldGuard W.kp (by linarith only [W.ku]) (show 0≤d from by dsimp [d];positivity [W.positive,W.bp])
    W.bp.le uv uu st a.left a.right J 0 ok j j.isLt
  cases p
  · simpa only [q,st,d,a,track,rewind,walk,macroChart,ite_true,ite_false,Bool.false_eq_true,oldCorrection,zero_div,zero_mul,add_zero,zero_add,neg_mul] using H.2
  · simpa only [q,st,d,a,track,rewind,walk,macroChart,ite_true,ite_false,Bool.false_eq_true,oldCorrection,zero_div,zero_mul,add_zero,zero_add,neg_mul] using H.1

end
end LongTails.Proofs.SeparableLogisticNestedPair.Model

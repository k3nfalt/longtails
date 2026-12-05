import LongTails.Proofs.SeparableLogisticIsotonic.PilotPairedJoin
import LongTails.Proofs.SeparableLogisticIsotonic.PilotProxyBlock

namespace LogisticRenewal.PilotFrontier.Frozen
open MixedPilot Weighted
noncomputable section

lemma clipRoom {z M H X C R : ℝ} (hp : 0<H) (ha : H≤z) (pre : z<M)
    (rise : z≤R*(M-z)) (old : M≤C*H) (lower : -(M-z)/8≤X) :
    let P := max C (2*(R+1))
    let N := M+min 0 X
    1≤P ∧ 0<N ∧ N^2≤P*(H*N) ∧ N^2≤P*(N^2-H*N) := by
  let P := max C (2*(R+1))
  let N := M+min 0 X
  have zp := hp.trans_le ha
  have sp := sub_pos.mpr pre
  have rp : 0<R := pos_of_mul_pos_left (zp.trans_le rise) sp.le
  have lo : -(M-z)/8 ≤ min 0 X := le_min (by linarith only [pre]) lower
  have hi : N≤M := by dsimp only [N];linarith only [min_le_left (0:ℝ) X]
  have nlo : 7*(M-z)/8+z≤N := by dsimp only [N];linarith only [lo]
  have np : 0<N := by linarith only [nlo,pre,zp]
  have r := le_max_right C (2*(R+1))
  have c := le_max_left C (2*(R+1))
  change 1≤P ∧ 0<N ∧ _ ∧ _
  refine ⟨by dsimp only [P];linarith only [r,rp],np,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right (hi.trans (old.trans
      (mul_le_mul_of_nonneg_right c hp.le))) np.le]
  · have hn : M-z ≤ 2*(N-H) := by linarith only [nlo,ha,pre]
    have lm : N ≤ (R+1)*(M-z) := by nlinarith only [hi,rise]
    have room : N ≤ P*(N-H) := by
      dsimp only [P]
      nlinarith only [lm,mul_le_mul_of_nonneg_left hn (by linarith only [rp] : 0≤R+1),
        mul_le_mul_of_nonneg_right r (by linarith only [hn,pre] : 0≤N-H)]
    nlinarith only [mul_le_mul_of_nonneg_right room np.le]

lemma clipPhysical (root : Block) (rest : List Pair) {z X C D R previous : ℝ} {J : ℕ}
    (under : root.tree.height≤z) (pre : z<root.tree.mass)
    (rise : z≤R*(root.tree.mass-z)) (nom : root.tree.mass≤C*root.tree.height)
    (lower : -(root.tree.mass-z)/8≤X)
    (old : funded (actuals rest) (C+D+520))
    (orig : rent (originals rest)+root.rent≤C) (checked : drift rest≤D)
    (past : 0<previous)
    (steps : (root.tree.mass+min 0 X)/(2*max C (2*(R+1)))≤previous*((2:ℝ)^(J+1)-1)) :
    let P := max C (2*(R+1))
    let N := root.tree.mass+min 0 X
    ∃ (new : Pair) (x d : ℝ) (t : ℕ), new.original=root ∧ new.delta=min 0 X ∧
      funded (actuals (new::rest)) (C+D+520) ∧ drift (new::rest)≤D ∧
      0<t ∧ t≤J+1 ∧ 0<x ∧ x≤previous ∧ min previous (N/(2*P))/3≤x ∧
      0<d ∧ d≤1 ∧ new.actual.tree.word=Motif.word (raw x) (fun _=>1) 0 t++[(N-N/(2*P),d)] ∧
      N-N/(2*P)≤4*P*raw x (t-1) ∧ N/2≤N-N/(2*P) := by
  let P := max C (2*(R+1))
  let N := root.tree.mass+min 0 X
  let H := root.tree.height
  obtain ⟨pp,np,rentok,room⟩ := clipRoom root.height_pos under pre rise nom lower
  obtain ⟨B,x,d,t,tpos,tlen,xpos,xup,xlow,dpos,dup,w,step,last,m,e,h,fee⟩ :=
    pricedProxy np (mul_pos root.height_pos np) pp past rentok room steps
  have height : B.tree.height=root.tree.height := by
    rw [h,mul_div_cancel_right₀ _ np.ne']
  let new : Pair := ⟨root,B,height⟩
  have amount : new.delta=min 0 X := by
    change B.tree.mass-root.tree.mass=_
    rw [m];ring
  have val : (N^2)/(H*N)=N/H := by field_simp [np.ne',root.height_pos.ne',H]
  change B.tree.fee≤N^2/(H*N)+520 at fee
  rw [val] at fee
  have fr : N/H=root.rent+min 0 X/H := by rw [root.width];dsimp [N,H];ring
  rw [fr] at fee
  have budget := rollbackPrice root.height_pos checked orig B.tree.fee fee
  have paid : rent (actuals rest)+B.tree.fee≤C+D+520 := by
    have c := budget.2
    unfold drift at c;linarith only [c]
  have clipped : drift (new::rest) ≤ D := by
    change rent (actuals rest)+B.rent-(rent (originals rest)+root.rent) ≤ D
    have driftB : B.rent-root.rent=min 0 X/H := by
      rw [B.width,root.width,height,m];dsimp only [H,N];ring
    have d := budget.1
    unfold drift at d;linarith only [d,driftB]
  exact ⟨new,x,d,t,rfl,amount,⟨old,paid⟩,clipped,tpos,tlen,xpos,xup,xlow,dpos,dup,w,step,last⟩

end
end LogisticRenewal.PilotFrontier.Frozen

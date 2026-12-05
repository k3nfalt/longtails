import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousCap
import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousFilter
import LongTails.Proofs.SeparableLogisticScalarSelection
open scoped Classical
noncomputable section
namespace LogisticRenewal.Simultaneous
open LongTails.Proofs SeparableLogisticScalarChunks SeparableLogisticScalarLottery SeparableLogisticScalarReceipt SeparableLogisticScalarSelection
abbrev Sites (J N:ℕ):=Fin J×Fin (N+1)
abbrev Mask (J N:ℕ):=Sites J N→Fin (4*J+1)
def safe {a:ℕ→ℝ} {J N:ℕ} (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (t:ℕ) (s:Mask J N):Prop:=∀k,s (k,label (Q k) t)≠0
def good {N J:ℕ} (a v:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J) (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val))
    (t:ℕ) (s:Mask J N) (C:ℝ):Prop:=safe Q t s ∧ C≤48*(J:ℝ)*gain 0 (weight a v cap Q t) s
lemma success {N J:ℕ} (jp:0<J) (a:ℕ→ℝ) (cap:∀i<N,1≤a i ∧ a i<(2:ℝ)^J)
    (Q:∀k:Fin J,Partition a N ((2:ℝ)^k.val)) (t:Fin N) (O:Optimizer a t) {C:ℝ} (room:8388608*(J:ℝ)≤C) (hard:¬easy O C):
    cardR (Mask J N)≤2*(∑s:Mask J N,if good a O.v cap Q t s C then (1:ℝ) else 0):=by
  classical
  let guards:=Finset.univ.image (fun k:Fin J=>(k,label (Q k) t))
  have cg:(guards.card:ℝ)≤J:=by exact_mod_cast (Finset.card_image_le.trans (by simp:Finset.univ.card≤J))
  let d:=cardR (Fin (4*J+1))
  have dc:d=4*(J:ℝ)+1:=by simp [d,cardR]
  have j1:1≤(J:ℝ):=by exact_mod_cast jp
  let w:=weight a O.v cap Q t
  have support:=harvestLight a O.v cap t.isLt.le O.low O.mono Q
  have h:=not_or.mp hard
  rw [O.total] at h
  have tot: C≤4*(∑i,w i):=by
    rw [show (∑i,w i)=_ from weight_sum a O.v cap Q t]
    linarith only [support,lt_of_not_ge h.1,lt_of_not_ge h.2,room]
  have pos:0<∑i,w i:=by linarith only [tot,room,j1]
  have gs:4*(guards.card:ℝ)≤d:=by linarith only [cg,dc]
  have budget:16*d*20480≤∑i,w i:=by linarith only [tot,room,dc,j1]
  have win:=retained (0:Fin (4*J+1)) w 20480 (fun i=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    (weight_cap a O.v cap O.low Q t) budget pos guards gs
  apply win.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro s _
  split
  · rename_i hs
    have safe':safe Q t.val s:=fun k=>hs.1 _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    have gp:0≤gain (0:Fin (4*J+1)) w s:=Finset.sum_nonneg (fun i _=>ite_nonneg (Finset.sum_nonneg (fun i _=>sq_nonneg _)) le_rfl)
    have g:C≤48*(J:ℝ)*gain 0 w s:=by
      have bound:(∑i,w i)≤2*d*gain 0 w s:=hs.2
      nlinarith only [tot,bound,mul_le_mul_of_nonneg_right (show 8*d≤48*(J:ℝ) by linarith only [dc,j1]) gp]
    rw [ite_eq_left (show good a O.v cap Q t s C from ⟨safe',g⟩)]
  · exact ite_nonneg zero_le_one le_rfl
end LogisticRenewal.Simultaneous
end

import LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock
import LongTails.Proofs.SeparableLogisticNestedPair.PairHistory
import LongTails.Proofs.SeparableLogisticGuardedPath

namespace LongTails.Proofs.SeparableLogisticNestedPair
open SeparableLogisticMixedPivots (Gate lower)
open SeparableLogisticMixedStages (Timing)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticShiftedOutput (Trace)
open SeparableLogisticNominalScores (amount)
open ExpandedClock (rankFirst rankRow)

noncomputable section

structure Gates (K P J : ℕ) where
  source : Trace K P
  mid : Fin K → Scores
  smallRead : Fin K → Fin (2*P) → Fin J → Bool → ℝ

def gateWeight {K P J : ℕ} (δ r v : ℝ) (g : Gates K P J) (k : Fin K) (a : Gate P) :=
  amount δ r v g.source (.pivot k a)

lemma weightRange {δ r v τ : ℝ} {K P J : ℕ} (S : Scale δ r v) (T : Timing δ τ P K)
    (g : Gates K P J) (box : g.source.inside τ) (k : Fin K) (a : Gate P) :
    lower δ P ≤ gateWeight δ r v g k a ∧ gateWeight δ r v g k a ≤ 5/8 := by
  have Q := (SeparableLogisticShiftedStages.invariants S T box.1 box.2.1 box.2.2.1 g.source.inputs box.2.2.2 k k.isLt.le).2
  exact SeparableLogisticMixedPivots.range T (S.bounds box.1 box.2.1).1 Q (box.2.2.2 k) a

def blockAt {K P J : ℕ} (δ r v : ℝ) (g : Gates K P J) (k : Fin K) (s : Fin (2*P)) : Block :=
  let target (side : Bool) (j : ℕ) := if h : j<J then g.smallRead k s ⟨j,h⟩ side else 0
  ⟨gateWeight δ r v g k (.pair (rankRow s) (rankFirst s)),target true,target false,
   if s.val=0 then some (gateWeight δ r v g k .initial,g.mid k) else none⟩

def blockNo {K P : ℕ} (k : Fin K) (s : Fin (2*P)) : ℕ := k.val*(2*P)+s.val

def blocksAt {K P J : ℕ} (δ r v : ℝ) (g : Gates K P J) (i : ℕ) : Block :=
  if h : i/(2*P)<K ∧ i%(2*P)<2*P then
    blockAt δ r v g ⟨_,h.1⟩ ⟨_,h.2⟩
  else ⟨0,fun _=>0,fun _=>0,none⟩

lemma at_no {K P J : ℕ} (δ r v : ℝ) (g : Gates K P J) (k : Fin K) (s : Fin (2*P)) :
    blocksAt δ r v g (blockNo k s)=blockAt δ r v g k s := by
  have p : 0<2*P := (Nat.zero_le s.val).trans_lt s.isLt
  have div : (blockNo k s)/(2*P)=k.val := by
    rw [blockNo,Nat.add_comm,Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt s.isLt,Nat.zero_add]
  have rem : (blockNo k s)%(2*P)=s.val := by rw [blockNo,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt s.isLt]
  have h : (blockNo k s)/(2*P)<K ∧ (blockNo k s)%(2*P)<2*P := ⟨div ▸ k.isLt,rem ▸ s.isLt⟩
  rw [blocksAt,dite_eq_left h]
  congr 1 <;> apply Fin.ext <;> assumption

def afterBlock {K P J : ℕ} (δ r v q b : ℝ) (g : Gates K P J) (i : ℕ) :=
  history q b J (blocksAt δ r v g) ⟨0,0⟩ i

structure Gates.Fit {K P J : ℕ} (g : Gates K P J) (τ t : ℝ) : Prop where
  core : g.source.inside τ
  mid : ∀ k, |(g.mid k).p|≤t ∧ |(g.mid k).m|≤t
  micro : ∀ k s j side,0≤g.smallRead k s j side ∧ g.smallRead k s j side≤t

lemma blocks_good {δ r v τ t : ℝ} {K P J : ℕ} (S : Scale δ r v) (T : Timing δ τ P K)
    (g : Gates K P J) (fit : g.Fit τ t) (tn : 0≤t) (i : ℕ) (hi : i<K*(2*P)) :
    BlockOK (lower δ P) t (blocksAt δ r v g i) := by
  have pp : 0<2*P := by by_contra! h;rw [show 2*P=0 by omega,Nat.mul_zero] at hi;omega
  have h : i/(2*P)<K ∧ i%(2*P)<2*P := ⟨(Nat.div_lt_iff_lt_mul pp).mpr hi,Nat.mod_lt _ pp⟩
  let k : Fin K := ⟨i/(2*P),h.1⟩
  let s : Fin (2*P) := ⟨i%(2*P),h.2⟩
  rw [blocksAt,dite_eq_left h]
  change BlockOK _ _ (blockAt δ r v g k s)
  have w := weightRange S T g fit.core k (.pair (rankRow s) (rankFirst s))
  refine ⟨w.1,w.2.trans (by norm_num),?_,?_,?_⟩
  · intro j
    dsimp only [blockAt]
    split
    · exact ⟨(fit.micro _ _ _ true).1,(fit.micro _ _ _ false).1⟩
    · exact ⟨le_rfl,le_rfl⟩
  · intro j
    dsimp only [blockAt]
    split
    · exact ⟨(fit.micro _ _ _ true).2,(fit.micro _ _ _ false).2⟩
    · exact ⟨tn,tn⟩
  · intro u z hz
    dsimp only [blockAt] at hz
    split at hz
    · cases hz
      have init := weightRange S T g fit.core k .initial
      exact ⟨init.1,init.2.trans (by norm_num),fit.mid k⟩
    · contradiction

lemma block_chain {K P J : ℕ} (δ r v q b : ℝ) (g : Gates K P J) (k : Fin K) (s : Fin (2*P)) :
    afterBlock δ r v q b g (blockNo k s+1)=
      rewind q b (blockAt δ r v g k s) (afterBlock δ r v q b g (blockNo k s)) J := by
  simp only [afterBlock,history,at_no]

end
end LongTails.Proofs.SeparableLogisticNestedPair

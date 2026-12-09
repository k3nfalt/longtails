import LongTails.Proofs.SeparableLogisticRelay.AdjustableWord
namespace LogisticUniformCollision.Adjustable
open Real Set
def digit (n:ℕ):Fin 11:=⟨n%11,Nat.mod_lt _ (by decide)⟩
noncomputable def tape (f:Frame) (n:ℕ):State:=point f (n/11) (digit n).castSucc
noncomputable def dose (n:ℕ) :Fin 3→ℝ:=let d:ℝ:=side (digit n); ![1-d,d,d]
lemma next (f:Frame) (θ:f.θ=3/4) (n:ℕ):
    tape f (n+1)=(tape f n).add f (dose n 0) (dose n 1) (dose n 2):=by
  change point f ((n+1)/11) (digit (n+1)).castSucc=(point f (n/11) (digit n).castSucc).add f (1-side (digit n)) (side (digit n)) (side (digit n))
  rw [←scheduled f θ]
  by_cases h:n%11=10
  · have s:(digit n).succ=11:=by ext;dsimp [digit];omega
    have z:(digit (n+1)).castSucc=0:=by ext;dsimp [digit];omega
    have q:(n+1)/11=n/11+1:=by omega
    rw [s,z,q,rollover]
  · have s:(digit (n+1)).castSucc=(digit n).succ:=by ext;dsimp [digit];omega
    have q:(n+1)/11=n/11:=by omega
    rw [s,q]
lemma anchor (f:Frame) (J:ℕ):tape f (11*J+6)=location f (total J) (1/8):=by
  change point f ((11*J+6)/11) (digit (11*J+6)).castSucc=_
  have q:(11*J+6)/11=J:=by omega
  have r:(digit (11*J+6)).castSucc=6:=by ext;dsimp [digit];omega
  rw [q,r,final]
lemma guard {f:Frame} {J n:ℕ} (t:n<11*J+6) (θ:f.θ=3/4) (kr:f.k∈Icc (5/4:ℝ) (13/10))
    (dp:0≤f.δ) (du:f.δ≤1/1000) (sp:0≤f.s) (tap:|total J*drift f-f.b/8|≤f.δ):
    let w:=tape f n
    (side (digit n)=0 ∧ w.first≤ -(1/20) ∧ 1/20≤w.second f ∧ 1/20≤w.third f) ∨
      (side (digit n)=1 ∧ 1/20≤w.first ∧ w.second f≤ -(1/20) ∧ w.third f≤ -f.δ):=by
  apply word_bound _ _ θ kr dp du sp tap
  dsimp [digit];omega
end LogisticUniformCollision.Adjustable

import LongTails.Proofs.SeparableLogisticRelay.RelayBranch
namespace LogisticUniformRelay
open Real Set LongTails.Proofs.SeparableLogisticPlanarShooting
lemma general_branch {X Y:ℝ→ℝ} {ok:ℝ→Prop} {a b:ℝ} (f:Continuous X) (g:Continuous Y)
    (s:span (fun x=>(X x+8)/16) ok) (lo:1/8≤a) (hi:b≤7/8) (ab:a<b)
    (edges:(∀ x,ok x→ |X x|≤8 → (Real.sigmoid (X x)=a→Y x≤ -1) ∧ (Real.sigmoid (X x)=b→1≤Y x)) ∨
      (∀ x,ok x→ |X x|≤8 → (Real.sigmoid (X x)=a→1≤Y x) ∧ (Real.sigmoid (X x)=b→Y x≤ -1))):
    span (fun x=>(Y x+1)/2) (fun x=> (ok x ∧ |X x|≤8) ∧ Real.sigmoid (X x)∈Icc a b) :=by
  have sub:=before_gate f s lo hi ab
  have h:0<b-a:=sub_pos.mpr ab
  apply transfer (g:=(fun x=>(Y x+1)/2)) sub ((g.add continuous_const).div_const _)
  · intro x hx ht;refine ⟨hx,?_,?_⟩
    · have p:0*(b-a)≤Real.sigmoid (X x)-a:=(le_div_iff₀ h).mp ht.1;linarith only [p]
    · have p:Real.sigmoid (X x)-a≤1*(b-a):=(div_le_iff₀ h).mp ht.2;linarith only [p]
  · have zero (x:ℝ) (z:(Real.sigmoid (X x)-a)/(b-a)=0): Real.sigmoid (X x)=a:=by have eq:=(div_eq_iff h.ne').mp z;linarith only [eq]
    have one (x:ℝ) (z:(Real.sigmoid (X x)-a)/(b-a)=1):Real.sigmoid (X x)=b:=by have eq:=(div_eq_iff h.ne').mp z;linarith only [eq]
    rcases edges with E|E
    · left;intro x hx;obtain ⟨p,q⟩:=E x hx.1 hx.2;exact ⟨fun z=>by linarith only [p (zero x z)],fun z=>by linarith only [q (one x z)]⟩
    · right;intro x hx;obtain ⟨p,q⟩:=E x hx.1 hx.2;exact ⟨fun z=>by linarith only [p (zero x z)],fun z=>by linarith only [q (one x z)]⟩
end LogisticUniformRelay

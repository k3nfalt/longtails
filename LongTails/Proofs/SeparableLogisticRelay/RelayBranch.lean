import LongTails.Proofs.SeparableLogisticPlanarShooting
import LongTails.Proofs.SeparableLogisticRelay.CollisionDamping
namespace LogisticUniformRelay
open Real Set LongTails.Proofs.SeparableLogisticPlanarShooting
lemma before_gate {X:ℝ→ℝ} {ok:ℝ→Prop} {a b:ℝ} (f:Continuous X) (s:span (fun x=>(X x+8)/16) ok)
    (lo:1/8≤a) (hi:b≤7/8) (ab:a<b):
    span (fun x=>(Real.sigmoid (X x)-a)/(b-a)) (fun x=>ok x ∧ |X x|≤8) :=by
  have g:Continuous (fun x=>(Real.sigmoid (X x)-a)/(b-a)):=((continuous_sigmoid.comp f).sub continuous_const).div_const _
  have h:0<b-a:=sub_pos.mpr ab
  have low:Real.sigmoid (-8)≤1/8:=by
    have div:= (LogisticUniformCollision.Damping.sigmoid_bounds (by norm_num : (-8:ℝ)≤0)).2
    rw [Real.exp_neg,←one_div] at div
    apply div.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) _)
    have u:=Real.add_one_le_exp (8:ℝ);linarith only [u]
  have upper:7/8≤Real.sigmoid 8:=by rw [Real.sigmoid_neg] at low;linarith only [low]
  apply transfer s g
  · intro x hx ht;refine ⟨hx,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [ht.1,ht.2]
  · left;intro x hx;constructor
    · intro z;have zz:X x= -8:=by linarith only [z]
      rw [zz];exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (low.trans lo)) h.le
    · intro z;have zz:X x=8:=by linarith only [z]
      rw [zz,le_div_iff₀ h];linarith only [hi,upper]
lemma branch {X Y:ℝ→ℝ} {ok:ℝ→Prop} {a b:ℝ} (f:Continuous X) (g:Continuous Y)
    (s:span (fun x=>(X x+8)/16) ok) (lo:1/8≤a) (hi:b≤7/8) (ab:a<b)
    (edges:(∀ x,ok x→ |X x|≤8 → (Real.sigmoid (X x)=a→Y x≤ -8) ∧ (Real.sigmoid (X x)=b→8≤Y x)) ∨
      (∀ x,ok x→ |X x|≤8 → (Real.sigmoid (X x)=a→8≤Y x) ∧ (Real.sigmoid (X x)=b→Y x≤ -8))):
    span (fun x=>(Y x+8)/16) (fun x=> (ok x ∧ |X x|≤8) ∧ Real.sigmoid (X x)∈Icc a b) :=by
  have sub:=before_gate f s lo hi ab
  have h:0<b-a:=sub_pos.mpr ab
  apply transfer (g:=(fun x=>(Y x+8)/16)) sub ((g.add continuous_const).div_const _)
  · intro x hx ht;refine ⟨hx,?_,?_⟩
    · have p:0*(b-a)≤Real.sigmoid (X x)-a:=(le_div_iff₀ h).mp ht.1;linarith only [p]
    · have p:Real.sigmoid (X x)-a≤1*(b-a):=(div_le_iff₀ h).mp ht.2;linarith only [p]
  · have zero (x:ℝ) (z:(Real.sigmoid (X x)-a)/(b-a)=0): Real.sigmoid (X x)=a:=by have eq:=(div_eq_iff h.ne').mp z;linarith only [eq]
    have one (x:ℝ) (z:(Real.sigmoid (X x)-a)/(b-a)=1):Real.sigmoid (X x)=b:=by have eq:=(div_eq_iff h.ne').mp z;linarith only [eq]
    rcases edges with E|E
    · left;intro x hx;obtain ⟨p,q⟩:=E x hx.1 hx.2;exact ⟨fun z=>by linarith only [p (zero x z)],fun z=>by linarith only [q (one x z)]⟩
    · right;intro x hx;obtain ⟨p,q⟩:=E x hx.1 hx.2;exact ⟨fun z=>by linarith only [p (zero x z)],fun z=>by linarith only [q (one x z)]⟩
lemma choose_shorter {a b p q r s:ℝ} {P:ℝ→ℝ→Prop} (a1:a≤p) (pb:p≤q) (b1:q≤b)
    (a2:a≤r) (r2:r≤s) (b2:s≤b) (disjoint:q≤r ∨ s≤p) (l:P p q) (m:P r s):
    ∃u v,a≤u ∧ u≤v ∧ v≤b ∧ v-u≤(b-a)/2 ∧ P u v :=by
  by_cases len:q-p≤(b-a)/2
  · exact ⟨p,q,a1,pb,b1,len,l⟩
  · refine ⟨r,s,a2,r2,b2,?_,m⟩
    rcases disjoint with h|h <;> linarith only [h,a1,b1,a2,b2,lt_of_not_ge len]
end LogisticUniformRelay

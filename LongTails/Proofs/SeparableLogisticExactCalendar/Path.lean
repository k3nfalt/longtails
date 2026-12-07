import LongTails.Proofs.SeparableLogisticExactCalendar.Predecessor
import LongTails.Proofs.SeparableLogisticBoxInverse
open Real LongTails.Proofs.SeparableLogisticObtuse LongTails.Proofs.SeparableLogisticBoxInverse
namespace LongTails.Proofs.SeparableLogisticExactCalendar
variable {I:Type*} [Fintype I] [DecidableEq I]
noncomputable section
def path (G:I→I→ℝ)(s:ℝ)(a v:I→ℝ)(act:ℕ→I)(p:ℕ→Option I→ℝ):ℕ→I→ℝ
  | 0=>v
  | t+1=>previous G s a (path G s a v act p t) (fun i=>p t (some i)) (act t) (p t (some (act t))) (p t none)
def dose (G:I→I→ℝ)(s:ℝ)(a v:I→ℝ)(act:ℕ→I)(p:ℕ→Option I→ℝ)(t:ℕ):I→ℝ:=
  amount G s a (path G s a v act p t) (fun i=>p t (some i)) (act t) (p t (some (act t))) (p t none)
def plan (ζ:ℝ)(G:I→I→ℝ)(v:I→ℝ)(act:ℕ→I):ℕ→I→ℝ
  | 0=>v
  | t+1=>next (mild ζ G) (act t) (plan ζ G v act t)

lemma planPos {ζ:ℝ}(lu:ζ≤1){G:I→I→ℝ}{f s:ℝ}(net:Network G f s)(v:I→ℝ)(vn:∀i,0≤v i)(act:ℕ→I):
    ∀t j,0≤plan ζ G v act t j:=by
  intro t
  induction t with
  | zero => exact vn
  | succ t ih =>
    apply drop_nonneg (fun i=>by simp [mild]) _ ih _ (ih _) le_rfl
    intro i j ne;rw [mild,ite_eq_right (Ne.symm ne)]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lu) ((net.floor i j ne).trans (neg_nonpos.mpr net.angle))

lemma amortized {ζ:ℝ}(lp:0≤ζ)(lu:ζ≤1){G:I→I→ℝ}{f s δ M E X:ℝ}(net:Network G f s)
    (a v:I→ℝ)(act:ℕ→I)(p:ℕ→Option I→ℝ)(T:ℕ)
    (valid:∀j,0≤a j ∧ 2*a j≤s)(vn:∀i,0≤v i)(mass:(∑i,v i)≤M)
    (pivot:∀t<T,δ≤plan ζ G v act t (act t))(dp:0<δ)(tiny:E≤ζ*f*δ/2)
    (heat:∀t<T,0≤p t (some (act t)) ∧ p t (some (act t))≤ζ*δ/2)
    (ghost:∀t<T,0≤p t none ∧ p t none≤X)
    (cold:∀t<T,∀j,j≠act t → 0≤p t (some j) ∧ p t (some j)≤E)(en:0≤E)(smallGhost:(Fintype.card I:ℝ)*X≤δ/4):
    ∀t≤T,(∀j,plan ζ G v act t j≤path G s a v act p t j) ∧
      (∑j,path G s a v act p t j)+s/2*(∑k∈Finset.range t,∑j,dose G s a v act p k j)≤M ∧
      (∀k<t,(∀j,0≤dose G s a v act p k j) ∧ δ/2 ≤ dose G s a v act p k (act k) ∧ dose G s a v act p k (act k) ≤ M+Fintype.card I*E+s*X):=by
  intro t
  induction t with
  | zero => intro _;exact ⟨fun _=>le_rfl,by simpa [path] using mass,by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨dom,paid,pos⟩:=ih (by omega)
    have time:t<T:=by omega
    let i:=act t
    let y:=path G s a v act p t
    let V:=plan ζ G v act t
    let e:=fun j=>if j=i then 0 else p t (some j)
    have small(j):0≤e j ∧ e j≤E:=by dsimp only [e];split <;> rename_i h;exact ⟨le_rfl,en⟩;exact cold t time j h
    have same (z ξ)(j):amount G s a y e i z ξ j=amount G s a y (fun k=>p t (some k)) i z ξ j:=by
      by_cases eq:j=i
      · subst j
        simp only [amount,ite_true]
        have Z: (∑k∈Finset.univ.erase i,e k*G k i)=∑k∈Finset.univ.erase i,p t (some k)*G k i:=by
          apply Finset.sum_congr rfl;intro k hk;simp [e,Finset.ne_of_mem_erase hk]
        rw [Z]
      · simp [amount,e,eq]
    let z:=p t (some i)
    let ξ:=p t none
    have qeq:amount G s a y e i z ξ=dose G s a v act p t:=funext (same z ξ)
    have ueq:previous G s a y e i z ξ=path G s a v act p (t+1):=by funext j;dsimp only [path,previous];simp_rw [same];rfl
    have cumul:0≤∑k∈Finset.range t,∑j,dose G s a v act p k j:=Finset.sum_nonneg fun k hk=>Finset.sum_nonneg fun j _=>(pos k (Finset.mem_range.mp hk)).1 j
    have cur:(∑j,y j)≤M:=by change (∑j,y j)+_≤M at paid;nlinarith only [paid,mul_nonneg net.slack cumul]
    obtain ⟨qn,ql,qu,_,under,spent⟩:=controlled lp lu net a y V e i z ξ valid (planPos lu net v vn act t) dom cur
      (pivot t time) dp tiny (heat t time).1 (heat t time).2 (ghost t time).1 small
    rw [qeq] at qn ql qu spent
    rw [ueq] at under spent
    have root:δ/2 ≤ dose G s a v act p t i:=by
      have knee:=pivot t time
      have low:=dom i
      change V i≤y i at low
      change δ≤V i at knee
      linarith only [knee,ql,low]
    have fee:=root.trans (Finset.single_le_sum (s:=Finset.univ) (fun j _=>qn j) (Finset.mem_univ i))
    have lowGhost:Fintype.card I*ξ≤δ/4:=(mul_le_mul_of_nonneg_left (ghost t time).2 (Nat.cast_nonneg _)).trans smallGhost
    refine ⟨under,?_,?_⟩
    · rw [Finset.sum_range_succ]
      have left:=mul_le_mul_of_nonneg_left lowGhost net.slack
      have right:=mul_le_mul_of_nonneg_left fee net.slack
      change _+s*_≤(∑j,y j)+_ at spent
      change (∑j,y j)+_≤M at paid
      nlinarith only [paid,spent,left,right]
    · intro k hk
      obtain eq|lt:=Nat.eq_or_lt_of_le (show k≤t by omega)
      · subst k;exact ⟨qn,root,by dsimp only [ξ] at qu;linarith only [qu,mul_le_mul_of_nonneg_left (ghost t time).2 net.slack]⟩
      · exact pos k lt
end
end LongTails.Proofs.SeparableLogisticExactCalendar

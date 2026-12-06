import LongTails.Proofs.SeparableLogisticTower.Resources
import LongTails.Proofs.SeparableLogisticNestedLifts.Matched
import LongTails.Proofs.SeparableLogisticNestedLifts.Inactive

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open StackClock SeparableLogisticNestedPair
noncomputable section

lemma sharp_charge {u:Tilt} {k P S T:ℝ} (H:Hardware u k T P) (sp:0<S) (st:S≤T):
    0≤1-u.unit k ∧ 1-u.unit k≤4/(P*S^2):=by
  obtain ⟨kp,ku,up,um,mean,_⟩:=H.rates
  have pp:0<P:=by linarith only [H.price]
  have D:=distortion up.le um.le kp.le (by linarith only [ku])
    (mean.trans (one_div_le_one_div_of_le sp st))
  have fee:k≤2/P:=by
    apply (le_div_iff₀ pp).mpr
    have h:=(le_div_iff₀ (by positivity:0<100*P)).mp H.fee.2
    linarith only [h]
  refine ⟨D.1,D.2.trans ?_⟩
  calc
    2*k*(1/S)^2≤2*(2/P)*(1/S)^2:=by nlinarith only [mul_le_mul_of_nonneg_right fee (sq_nonneg (1/S))]
    _=4/(P*S^2):=by ring

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

def countRows (n:ℕ):ℕ→ℕ
| 0=>n
| t+1=>countRows n t+2

def grams {n:ℕ} (G:Fin n→Fin n→ℝ) (u:ℕ→Tilt) (k:ℕ→ℝ) :
    (r:ℕ)→Fin (countRows n r)→Fin (countRows n r)→ℝ
| 0=>G
| r+1=>matrix (u r) (k r) (grams G u k r)

def guard (p S:ℝ):=1/(2*(p*S))

lemma guard_step {p S P T k:ℝ} {u:Tilt} (pp:1≤p) (sp:2≤S) (st:S≤T)
    (sep:32*p≤P) (F:Hardware u k T P):
    guard p S≤1 ∧ guard P T≤guard p S/2 ∧ 4*(1-u.unit k)≤guard p S ∧
    2*k-1≤ -(guard P T) ∧ guard P T≤k*u.plus ∧ guard P T≤k*u.minus:=by
  have hp:0<p:=by linarith only [pp]
  have hs:0<S:=by linarith only [sp]
  have ht:0<T:=hs.trans_le st
  have hP:0<P:=by linarith only [F.price]
  have pS:1≤p*S:=one_le_mul_of_one_le_of_one_le pp (by linarith only [sp])
  have bsmall:guard p S≤1:=by unfold guard;apply (div_le_iff₀ (by positivity)).mpr;linarith only [pS]
  have finance:2*(p*S)≤P*T:=by
    nlinarith only [mul_le_mul (show 2*p≤P by linarith only [sep,hp]) st hs.le hP.le]
  have floor:guard P T≤guard p S/2:=by
    dsimp only [guard];rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [finance]
  have dist:4*(1-u.unit k)≤guard p S:=by
    have d:=(sharp_charge F ht le_rfl).2
    have den:32*(p*S)≤P*T^2:=by
      have sq:T≤T^2:=by nlinarith only [mul_le_mul_of_nonneg_left (show 1≤T by linarith only [st,sp]) ht.le]
      nlinarith only [mul_le_mul sep (st.trans sq) hs.le hP.le]
    have duty:16/(P*T^2)≤guard p S:=by
      dsimp only [guard];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [den]
    linarith only [d,duty,show 16/(P*T^2)=4*(4/(P*T^2)) by ring]
  have kp:=F.rates.1.le
  have lower:guard P T=(1/P)*(1/(2*T)):=by unfold guard;ring
  refine ⟨bsmall,floor,dist,by linarith only [F.rates.2.1,floor,bsmall],?_,?_⟩
  · rw [lower];exact mul_le_mul F.fee.1 F.plus.1 (by positivity) kp
  · rw [lower];exact mul_le_mul F.fee.1 F.minus.1 (by positivity) kp

lemma all_angles {n r:ℕ} (G:Fin n→Fin n→ℝ) (u:ℕ→Tilt) (k P S:ℕ→ℝ)
    (price:∀j≤r,1≤P j) (start:∀j≤r,2≤S j) (rise:∀j<r,S j≤S (j+1))
    (sep:∀j<r,32*P j≤P (j+1)) (H:∀j<r,Hardware (u j) (k j) (S (j+1)) (P (j+1))):
    ∀i:Fin (countRows n r),i.val<2*r→∀a,a≠i→grams G u k r a i≤ -guard (P r) (S r):=by
  induction r with
  | zero=>intro i hi;omega
  | succ r ih=>
    have F:=H r (by omega)
    obtain ⟨bu,floor,cost,within,plus,minus⟩:=guard_step (price r (by omega)) (start r (by omega))
      (rise r (by omega)) (sep r (by omega)) F
    specialize ih (fun j jc=>price j (by omega)) (fun j jc=>start j (by omega))
      (fun j jc=>rise j (by omega)) (fun j jc=>sep j (by omega)) (fun j jc=>H j (by omega))
    intro i hi a ne
    change Fin (countRows n r+2) at i a
    by_cases small:i.val<2
    · exact Nine.new_angle _ within plus minus small ne
    · let j:Fin (countRows n r):=⟨i.val-2,by have:=i.isLt;omega⟩
      have eq:i=j.succ.succ:=by apply Fin.ext;change i.val=i.val-2+1+1;omega
      have old:j.val<2*r:=by change i.val-2<2*r;omega
      rw [eq] at ne ⊢
      exact Nine.lifted_angle _ bu floor (by linarith only [F.rates.2.2.2.2.2.2.2.2.2.1])
        F.rates.2.2.2.2.2.2.2.2.2.2 cost plus minus j (ih j old) a ne

lemma all_geometry {n r:ℕ} (G:Fin n→Fin n→ℝ) (u:ℕ→Tilt) (k P S:ℕ→ℝ)
    (base:Nonempty (Nine.Geometry G (P 0))) (price:∀j<r,0≤P j)
    (H:∀j<r,Hardware (u j) (k j) (S (j+1)) (P (j+1)))
    (fee:∀j<r,(u j).cost (k j) (P j)=P (j+1)):
    Nonempty (Nine.Geometry (grams G u k r) (P r)):=by
  induction r with
  | zero=>exact base
  | succ r ih=>
    obtain ⟨M⟩:=ih (fun j h=>price j (by omega)) (fun j h=>H j (by omega)) (fun j h=>fee j (by omega))
    exact M.lift (H r (by omega)) (price r (by omega)) (fee r (by omega))

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

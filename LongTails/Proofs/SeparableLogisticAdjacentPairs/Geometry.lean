import LongTails.Proofs.SeparableLogisticExactCalendar.Paired
import Mathlib.Logic.Equiv.Fin.Rotate
open LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Proofs.SeparableLogisticPairedClock.Geometry
open LongTails.Proofs.SeparableLogisticExactCalendar
namespace LongTails.Proofs.SeparableLogisticAdjacentPairs
noncomputable section
def swap {m:ℕ}(e:Equiv.Perm (Fin m))(x:Fin m×Bool):Fin m×Bool:=
  if x.2 then (e.symm x.1,false) else (e x.1,true)
lemma swapInv {m:ℕ}(e:Equiv.Perm (Fin m)):Function.Involutive (swap e):=by
  rintro ⟨a,b⟩;cases b <;> simp [swap]
lemma swapAway {m:ℕ}(e:Equiv.Perm (Fin m))(x:Fin m×Bool):swap e x≠x:=by
  obtain ⟨a,b⟩:=x;cases b <;> simp [swap]
def partner {r m:ℕ}(tag:Fin m×Bool ≃ Fin r)(e:Equiv.Perm (Fin m))(i:Fin r):Fin r:=tag (swap e (tag.symm i))
lemma partnerInv {r m:ℕ}(tag:Fin m×Bool ≃ Fin r)(e:Equiv.Perm (Fin m)):Function.Involutive (partner tag e):=by
  intro i;simp [partner,swapInv e _]
lemma partnerAway {r m:ℕ}(tag:Fin m×Bool ≃ Fin r)(e:Equiv.Perm (Fin m))(i:Fin r):partner tag e i≠i:=by
  intro eq;apply swapAway e (tag.symm i)
  simpa only [partner,Equiv.symm_apply_apply] using congrArg tag.symm eq
def base {r m:ℕ}(tag:Fin m×Bool ≃ Fin r)(e:Equiv.Perm (Fin m))(c:ℝ):Fin r→Fin r→ℝ:=
  points (partner tag e) c
lemma systemBase {r m:ℕ}(tag:Fin m×Bool ≃ Fin r)(e:Equiv.Perm (Fin m)){c:ℝ}(rank:2≤(r:ℝ))(space:3*(r:ℝ)-1≤c):
    Network (base tag e c) (1/c) (2*(r:ℝ)/c):=system _ (partnerInv tag e) (partnerAway tag e) rank space
lemma edgeBase {r m:ℕ}(tag:Fin m×Bool ≃ Fin r)(e:Equiv.Perm (Fin m))(c:ℝ)(x:Fin m×Bool):
    base tag e c (tag x) (tag (swap e x))= -(1-(3*(r:ℝ)-2)/c):=by
  simpa only [base,partner,Equiv.symm_apply_apply] using points_mate (partner tag e) (partnerAway tag e) c (tag x)
def mix {I:Type*}(A D H:I→I→ℝ)(w:ℝ)(i j:I):ℝ:=(1-2*w)*A i j+w*D i j+w*H i j
lemma systemMix {I:Type*}[Fintype I]{A D H:I→I→ℝ}{f s w:ℝ}(a:Network A f s)(d:Network D f s)(h:Network H f s)
    (wn:0≤w)(wn':0≤1-2*w):Network (mix A D H w) f s:=by
  refine ⟨fun i j=>by rw [mix,mix,a.symmetric i j,d.symmetric i j,h.symmetric i j],
    fun i=>by simp only [mix,a.unit,d.unit,h.unit];ring,?_,?_,?_,a.slack,a.angle⟩
  · intro i;simp only [mix,Finset.sum_add_distrib,←Finset.mul_sum,a.row,d.row,h.row];ring
  · intro i j ne
    have x:=mul_le_mul_of_nonneg_left (a.floor i j ne) wn'
    have y:=mul_le_mul_of_nonneg_left (d.floor i j ne) wn
    have z:=mul_le_mul_of_nonneg_left (h.floor i j ne) wn
    dsimp only [mix];linarith only [x,y,z]
  · intro i j
    obtain ⟨a1,a2⟩:=abs_le.mp (a.bounded i j)
    obtain ⟨d1,d2⟩:=abs_le.mp (d.bounded i j)
    obtain ⟨h1,h2⟩:=abs_le.mp (h.bounded i j)
    dsimp only [mix];apply abs_le.mpr;constructor
    · linarith only [mul_le_mul_of_nonneg_left a1 wn',mul_le_mul_of_nonneg_left d1 wn,mul_le_mul_of_nonneg_left h1 wn]
    · linarith only [mul_le_mul_of_nonneg_left a2 wn',mul_le_mul_of_nonneg_left d2 wn,mul_le_mul_of_nonneg_left h2 wn]
def gram {r m:ℕ}(tag:Fin m×Bool ≃ Fin r)(c w:ℝ):Matrix (Fin r) (Fin r) ℝ:=
  mix (base tag (.refl _) c) (base tag (finRotate m) c) (base tag (finRotate m).symm c) w
lemma topology {r m:ℕ}(tag:Fin m×Bool ≃ Fin r){c w:ℝ}(rank:2≤(r:ℝ))(space:3*(r:ℝ)-1≤c)(wn:0≤w)(wp:0≤1-2*w):
    let G:=gram tag c w
    let A:=1-(3*(r:ℝ)-2)/c
    Network G (1/c) (2*(r:ℝ)/c) ∧
    (∀a b,G (tag (a,b)) (tag (a,!b))≤ -(1-2*w)*A) ∧
    (∀(a j:Fin m),a.val+1=j.val→∀b,G (tag (a,b)) (tag (j,!b))≤ -w*A):=by
  intro G A
  have N:=fun e=>systemBase tag e rank space
  have cp:0<c:=by linarith only [rank,space]
  have neg (e:Equiv.Perm (Fin m))(a j:Fin m)(b:Bool):base tag e c (tag (a,b)) (tag (j,!b))≤0:=by
    apply ((N e).floor _ _ ?_).trans (neg_nonpos.mpr (by positivity))
    intro eq;have z:=congrArg Prod.snd (tag.injective eq);cases b <;> contradiction
  refine ⟨systemMix (N _) (N _) (N _) wn wp,?_,?_⟩
  · intro a b
    have e0:=edgeBase tag (.refl _) c (a,b)
    have id:swap (.refl _) (a,b)=(a,!b):=by cases b <;> simp [swap]
    rw [id] at e0
    change (1-2*w)*_+w*_+w*_≤_
    rw [e0];dsimp only [A]
    linarith only [mul_nonpos_of_nonneg_of_nonpos wn (neg (finRotate m) a a b),mul_nonpos_of_nonneg_of_nonpos wn (neg (finRotate m).symm a a b)]
  · intro a j aj b
    have rot:finRotate m a=j:=by
      cases m with
      | zero=>exact a.elim0
      | succ h=>
        have ah:a.val<h:=by omega
        exact (finRotate_of_lt ah).trans (Fin.ext aj)
    have e0:=mul_nonpos_of_nonneg_of_nonpos wp (neg (.refl _) a j b)
    change (1-2*w)*_+w*_+w*_≤_
    cases b with
    | false=>
      have h:=edgeBase tag (finRotate m) c (a,false)
      simp only [swap,Bool.false_eq_true,ite_false,rot] at h
      have last:=mul_nonpos_of_nonneg_of_nonpos wn (neg (finRotate m).symm a j false)
      simp only [Bool.not_false] at last e0 ⊢
      rw [h];dsimp only [A];linarith only [e0,last]
    | true=>
      have h:=edgeBase tag (finRotate m).symm c (a,true)
      simp only [swap,ite_true,Equiv.symm_symm,rot] at h
      have middle:=mul_nonpos_of_nonneg_of_nonpos wn (neg (finRotate m) a j true)
      simp only [Bool.not_true] at middle e0 ⊢
      rw [h];dsimp only [A];linarith only [e0,middle]
lemma edges {r m b:ℕ}(tag:Fin m×Bool ≃ Fin r)(rr:2≤r)(bb:64≤b){c:ℝ}(room:(b:ℝ)*r≤c):
    let G:=gram tag c (1/(b:ℝ))
    let q:=1-8/(b:ℝ)
    let f:=1/(4*(b:ℝ))
    Network G (1/c) (2*(r:ℝ)/c) ∧
    (∀a bit,mild (1/c) G (tag (a,bit)) (tag (a,!bit))≤ -q) ∧
    (∀(a j:Fin m),a.val+1=j.val→∀bit,mild (1/c) G (tag (a,bit)) (tag (j,!bit))≤ -f):=by
  intro G q f
  let w:=1/(b:ℝ)
  let η:=1/c
  let a:=1-(3*(r:ℝ)-2)/c
  have r2:2≤(r:ℝ):=by exact_mod_cast rr
  have b64:64≤(b:ℝ):=by exact_mod_cast bb
  have bp:0<(b:ℝ):=by linarith only [b64]
  have bc:(b:ℝ)≤c:=(le_mul_of_one_le_right bp.le (by linarith only [r2])).trans room
  have cp:0<c:=bp.trans_le bc
  have u0:0≤w:=(one_div_pos.mpr bp).le
  have u16:w≤1/16:=one_div_le_one_div_of_le (by norm_num) (by linarith only [b64])
  have et:η≤w:=one_div_le_one_div_of_le bp bc
  have space:3*(r:ℝ)-1≤c:=by nlinarith only [mul_le_mul_of_nonneg_right b64 (Nat.cast_nonneg r (α:=ℝ)),room,r2]
  have rbound:(3*(r:ℝ)-2)/c≤3*w:=by
    dsimp only [w];rw [mul_one_div,div_le_div_iff₀ cp bp]
    nlinarith only [room,bp.le]
  have al:1-3*w≤a:=by dsimp only [a];linarith only [rbound]
  have ac:1/2≤a:=by linarith only [al,u16]
  have an:0≤a:=by linarith only [ac]
  have ef:0≤1-η:=by linarith only [et,u16]
  have en:0≤1-2*w:=by linarith only [u16]
  obtain ⟨net,z,h⟩:=topology tag r2 space u0 en
  have different(a j:Fin m)(bit:Bool):tag (a,bit)≠tag (j,!bit):=by
    intro e;have eq:=congrArg Prod.snd (tag.injective e);cases bit <;> contradiction
  have step:1-6*w≤(1-η)*((1-2*w)*a):=by
    have k:=mul_le_mul_of_nonneg_left al en
    have k':1-5*w≤(1-2*w)*a:=by nlinarith only [k,sq_nonneg w]
    have z:=mul_le_mul (show 1-w≤1-η by linarith only [et]) k' (show 0≤1-5*w by linarith only [u16]) ef
    nlinarith only [z,sq_nonneg w]
  have weak:(1/4:ℝ)≤(1-η)*a:=by
    have k:=mul_le_mul (show (1:ℝ)/2≤1-η by linarith only [et,u16]) ac (by norm_num) ef
    linarith only [k]
  refine ⟨net,?_,?_⟩
  · intro i bit
    unfold mild
    rw [ite_eq_right (different i i bit)]
    have z':=mul_le_mul_of_nonneg_left (z i bit) ef
    change (1-η)*G (tag (i,bit)) (tag (i,!bit))≤(1-η)*(-(1-2*w)*a) at z'
    change (1-η)*G (tag (i,bit)) (tag (i,!bit))≤ -(1-8/(b:ℝ))
    rw [show (8:ℝ)/(b:ℝ)=8*w by dsimp [w];ring];nlinarith only [step,u0,z']
  · intro i j ij bit
    unfold mild
    rw [ite_eq_right (different i j bit)]
    have h':=mul_le_mul_of_nonneg_left (h i j ij bit) ef
    change (1-η)*G (tag (i,bit)) (tag (j,!bit))≤(1-η)*(-w*a) at h'
    have scaled:=mul_le_mul_of_nonneg_left weak u0
    change (1-η)*G (tag (i,bit)) (tag (j,!bit))≤ -f
    rw [show f=w/4 by dsimp [w,f];ring]
    nlinarith only [scaled,h']
end
end LongTails.Proofs.SeparableLogisticAdjacentPairs

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticAlternatingStart

noncomputable def fast (l h a M : ℝ) := (h*M+a-1/4)/(3*l)

lemma size {l k M h a : ℝ} (ll : 4 ≤ l) (kk : k=14*l) (mm : M=2*l*k-1)
    (low : 99/100 ≤ h*k) (high : h*k ≤ 7/5) (al : -(1/8) ≤ a) (au : a ≤ 0) :
    (3/5)*(h*k) ≤ fast l h a M ∧ fast l h a M ≤ (2/3)*(h*k) ∧ h+fast l h a M ≤ 1 := by
  have lp : 0<l := by linarith
  have kp : 0<k := by linarith
  have hp : 0≤h := nonneg_of_mul_nonneg_left (by linarith : 0≤h*k) kp
  have hu : h≤1/40 := by nlinarith [mul_le_mul_of_nonneg_left (show 56≤k by linarith) hp]
  have sp : (3/5)*(h*k) ≤ fast l h a M := by
    rw [fast,le_div_iff₀ (by positivity),mm]
    nlinarith only [mul_le_mul_of_nonneg_right ll (show 0≤h*k by linarith),low,al,hu]
  have su : fast l h a M ≤ (2/3)*(h*k) := by
    rw [fast,div_le_iff₀ (by positivity),mm]
    nlinarith
  exact ⟨sp,su,by linarith⟩

noncomputable def read (a h f M d : ℝ) := a+h*M+f*d

lemma guards {l k M h a f j : ℝ} (ll : 4≤l) (kk : k=14*l) (mm : M=2*l*k-1)
    (low : 99/100 ≤ h*k) (high : h*k ≤ 7/5) (al : -(1/8) ≤ a) (au : a ≤ 0)
    (ff : f=fast l h a M) (j0 : 0≤j) (jq : j≤2*l-1) :
    read a h f (k*(j+1/2)) (-(1+2*j)) ≤ -(1/16) ∧
    1/2 ≤ read a h f (k*(j+1/2)) (1+2*j) ∧
    1/2 ≤ read a h f (k*(j+1)-1) (k/2-2-2*j) ∧
    (j+1≤2*l-1 → read a h f (k*(j+1)-1) (-(k/2-2-2*j)) ≤ -(1/2)) ∧
    read a h f M (-(3*l))=1/4 := by
  obtain ⟨fl,fu,rad⟩ := size ll kk mm low high al au
  rw [← ff] at fl fu rad
  have fp : 0≤f := by linarith
  have kp : 0<k := by linarith
  have hp : 0≤h := nonneg_of_mul_nonneg_left (by linarith : 0≤h*k) kp
  have hu : h≤1/40 := by nlinarith [mul_le_mul_of_nonneg_left (show 56≤k by linarith) hp]
  have terminal : read a h f M (-(3*l))=1/4 := by
    rw [read,ff,fast];field_simp;ring
  refine ⟨?_,?_,?_,?_,terminal⟩
  · dsimp [read]
    nlinarith only [low,au,fl,mul_nonpos_of_nonneg_of_nonpos j0 (show h*k-2*f≤0 by linarith)]
  · dsimp [read]
    nlinarith only [low,al,fl,mul_nonneg j0 (show 0≤h*k+2*f by linarith)]
  · dsimp [read]
    nlinarith only [low,al,hu,mul_nonneg j0 (show 0≤h*k by linarith),
      mul_nonneg fp (show 0≤k/2-2-2*j by linarith)]
  · intro past
    have eq : read a h f M (-(3*l))-read a h f (k*(j+1)-1) (-(k/2-2-2*j))
        = (2*l-1-j)*(h*k+2*f) := by rw [read,read,mm,kk];ring
    have grow := mul_le_mul_of_nonneg_right (show 1≤2*l-1-j by linarith)
      (show 0≤h*k+2*f by linarith)
    linarith

lemma target {l k M t s z : ℝ} (ll : 4 ≤ l) (kk : k=14*l) (mm : M=2*l*k-1)
    (time : 0≤t) (before : t ≤ M-(k/2-1)) (pos : 0≤z) (sl : 9 / 10 ≤ s) :
    1/k ≤ (s/2)*(1-t/M)+(t/M)*z := by
  have kp : 0<k := by linarith
  have mp : 0<M := by nlinarith only [time,before,kk,ll]
  have scale : (k/2-1)*k*9/20 ≥ M := by
    rw [mm,kk]
    nlinarith [mul_le_mul_of_nonneg_right ll (show 0≤l by linarith)]
  have first : k*(M-t) ≥ k*(k/2-1) := mul_le_mul_of_nonneg_left (by linarith) kp.le
  have big := mul_le_mul_of_nonneg_right sl (show 0 ≤ k*(M-t) by
    exact mul_nonneg kp.le (by linarith))
  have diff : 1/k ≤ (s/2)*(1-t/M) := by field_simp; nlinarith only [big,first,scale]
  exact diff.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg time mp.le) pos))

end LongTails.Proofs.SeparableLogisticAlternatingStart

namespace LongTails.Proofs.SeparableLogisticAlternatingStart

lemma price {l k r M n s z a h v : ℝ} (ll : 4 ≤ l) (kk : k=14*l)
    (mm : M=2*l*k-1) (rr : 2≤r) (ru : r≤4*l^2) (nn : n=r+k)
    (ss : s=1-1/(100*r)) (zn : 0≤z) (zu : z≤1/64)
    (aa : a=(z-r*s/2)/(2*M))
    (vn : 0 ≤ v) (vu : v ≤ r/(2*M^2))
    (hu : h=v+(1+(r/2-z/s)/M)^2/(n-r/s)) :
    9/10 ≤ s ∧ 0<n-r/s ∧ 99/100≤h*k ∧ h*k≤7/5 ∧ -(1/8)≤a ∧ a≤0 := by
  have kp : 0<k := by linarith
  have rp : 0<r := by linarith
  have lp : 0<l := by linarith
  have m25 : 25*l^2 ≤ M := by rw [mm,kk]; nlinarith [sq_nonneg (l-1)]
  have Mp : 0<M := by nlinarith [mul_pos lp lp]
  have km : k≤M := by rw [mm,kk]; nlinarith [mul_le_mul_of_nonneg_right ll lp.le]
  have rM : 6*r≤M := by linarith [sq_nonneg l]
  have sl : 99/100 ≤ s := by
    rw [ss]
    have small : 1/(100*r) ≤ 1/100 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have su : s≤1 := by rw [ss]; exact sub_le_self _ (by positivity)
  have sp : 0<s := by linarith
  have budget : r*(1-s)=1/100 := by rw [ss];field_simp;ring
  have extra : r/s-r ≤ 1/50 := by
    rw [sub_le_iff_le_add,div_le_iff₀ sp]
    nlinarith
  have extra0 : 0≤r/s-r := by
    rw [sub_nonneg,le_div_iff₀ sp];nlinarith
  have surplus : (99/100)*k ≤ n-r/s := by linarith
  have fp : 0<n-r/s := by nlinarith
  have top : n-r/s≤k := by linarith
  have small : z/s ≤ r/2 := by
    rw [div_le_iff₀ sp];nlinarith [mul_le_mul_of_nonneg_right rr sp.le]
  have nonz : 0≤z/s := by positivity
  have offset : 0 ≤ (r/2-z/s)/M ∧ (r/2-z/s)/M ≤ 1/12 :=
    ⟨div_nonneg (by linarith) Mp.le,(div_le_iff₀ Mp).mpr (by linarith)⟩
  let b := (1+(r/2-z/s)/M)^2/(n-r/s)
  have eq : b*(n-r/s)=(1+(r/2-z/s)/M)^2 := div_mul_cancel₀ _ fp.ne'
  have blo : 1≤b*k := by
    have bn : 0≤b := by dsimp [b];positivity
    nlinarith only [eq,mul_le_mul_of_nonneg_left top bn,offset.1,sq_nonneg ((r/2-z/s)/M)]
  have bhi : b*k≤6/5 := by
    have bn : 0≤b := by dsimp [b];positivity
    nlinarith only [eq,mul_le_mul_of_nonneg_left surplus bn,
      mul_nonneg (sub_nonneg.mpr offset.2) (show 0≤1/12+(r/2-z/s)/M+2 by linarith [offset.1])]
  have smallv : v*k≤1/10 := by
    have rv : r*k/(2*M^2)≤1/10 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left km rp.le,mul_le_mul_of_nonneg_right rM Mp.le]
    exact (mul_le_mul_of_nonneg_right vu kp.le).trans (by simpa [div_mul_eq_mul_div] using rv)
  have hident : h=v+b := hu
  have afloor : -(1/8)≤a := by
    rw [aa,le_div_iff₀ (by positivity)]
    nlinarith only [rM,zn,rp.le,mul_le_mul_of_nonneg_left su rp.le]
  have atop : a≤0 := by
    rw [aa,div_le_iff₀ (by positivity)]
    nlinarith only [(div_le_iff₀ sp).mp small]
  refine ⟨by linarith,fp,?_,?_,afloor,atop⟩ <;>
    rw [hident,add_mul] <;> linarith [mul_nonneg vn kp.le]

end LongTails.Proofs.SeparableLogisticAlternatingStart

namespace LongTails.Proofs.SeparableLogisticAlternatingStart

noncomputable def dose (l : ℝ) (t : ℕ) :=
    7*l+((t+1)/2:ℕ)*(7*l-1)+(t/2:ℕ)*(7*l+1)

noncomputable def contrast (l : ℝ) (t : ℕ) :=
    -1+((t+1)/2:ℕ)*(7*l-1)-(t/2:ℕ)*(7*l+1)

lemma parity (l : ℝ) (j : ℕ) :
    dose l (2*j)=14*l*((j:ℝ)+1/2) ∧
    contrast l (2*j)= -(1+2*(j:ℝ)) ∧
    dose l (2*j+1)=14*l*((j:ℝ)+1)-1 ∧
    contrast l (2*j+1)=7*l-2-2*(j:ℝ) := by
  have one : (2*j+1)/2=j := by omega
  have two : (2*j+1+1)/2=j+1 := by omega
  simp only [dose,contrast,one,two,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.cast_add,Nat.cast_one]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma advance (l : ℝ) (t : ℕ) :
    dose l (t+1)=dose l t+(if t%2=0 then 7*l-1 else 7*l+1) ∧
    contrast l (t+1)=contrast l t+(if t%2=0 then 7*l-1 else -(7*l+1)) := by
  obtain ⟨j,je|je⟩ : ∃j:ℕ, t=2*j ∨ t=2*j+1 := ⟨t/2,by omega⟩
  · subst t
    obtain ⟨p,q,r,s⟩ := parity l j
    rw [ite_eq_left (by omega),ite_eq_left (by omega),r,p,q,s]
    constructor <;> ring
  · subst t
    obtain ⟨_,_,r,s⟩ := parity l j
    obtain ⟨p,q,_,_⟩ := parity l (j+1)
    rw [ite_eq_right (by omega),ite_eq_right (by omega),show 2*j+1+1=2*(j+1) by omega,p,q,r,s]
    push_cast
    constructor <;> ring

lemma chart (l : ℕ) (ll : 4≤l) (a h f : ℝ)
    (al : -(1/8)≤a) (au : a≤0) (low : 99/100≤h*(14*l)) (high : h*(14*l)≤7/5)
    (ff : f=fast l h a (2*(l:ℝ)*(14*l)-1))
    {s z : ℝ} (sl : 9/10 ≤ s) (zn : 0≤z) :
    let k : ℝ := 14*l
    let M := 2*(l:ℝ)*k-1
    let T:=4*l-1
    (∀t<T, 1/k ≤ s/2*(1-dose l t/M)+dose l t/M*z ∧
      (if t%2=0 then read a h f (dose l t) (contrast l t) ≤ -(1/16) ∧
        1/2 ≤ read a h f (dose l t) (-contrast l t)
      else read a h f (dose l t) (-contrast l t) ≤ -(1/2) ∧
        1/2 ≤ read a h f (dose l t) (contrast l t))) ∧
      dose l T=M ∧ contrast l T=3*(l:ℝ) ∧
      read a h f (dose l T) (-contrast l T)=1/4 ∧
      1/4≤read a h f (dose l T) (contrast l T) := by
  intro k M T
  have lreal : (4:ℝ)≤l := by exact_mod_cast ll
  have Lpos : (0:ℝ)<l := by linarith
  have kpos : 0<k := by dsimp [k];positivity
  let jmax:=2*l-1
  have mx : (jmax:ℝ)=2*(l:ℝ)-1 := by dsimp [jmax];rw [Nat.cast_sub (by omega)];push_cast;ring
  have fin : T=2*jmax+1 := by dsimp [T,jmax];omega
  have f0 : 0≤f := by
    have b := (size lreal (k:=k) (M:=M) rfl rfl low high al au).1
    rw [← ff] at b
    linarith
  constructor
  · intro t time
    obtain ⟨j,je|je⟩ : ∃j:ℕ, t=2*j ∨ t=2*j+1 := ⟨t/2,by omega⟩
    · subst t
      have jm : (j:ℝ)≤2*l-1 := by rw [←mx];exact_mod_cast (show j≤jmax by omega)
      obtain ⟨g1,g2,_,_,_⟩ := guards lreal (k:=k) (M:=M) rfl rfl low high al au ff (Nat.cast_nonneg j) jm
      obtain ⟨p,q,_,_⟩ := parity l j
      rw [ite_eq_left (by omega),p,q,neg_neg]
      refine ⟨target lreal (k:=k) (M:=M) rfl rfl (by positivity) ?_ zn sl,g1,g2⟩
      dsimp [k,M]
      nlinarith only [mul_le_mul_of_nonneg_left jm (by positivity : 0≤14*(l:ℝ))]
    · subst t
      have jm : (j:ℝ)+1≤2*l-1 := by rw [←mx];exact_mod_cast (show j+1≤jmax by omega)
      obtain ⟨_,_,g3,g4,_⟩ := guards lreal (k:=k) (M:=M) rfl rfl low high al au ff (Nat.cast_nonneg j) (by linarith : (j:ℝ)≤2*l-1)
      obtain ⟨_,_,p,q⟩ := parity l j
      rw [ite_eq_right (by omega),p,q]
      have j0 := Nat.cast_nonneg (α:=ℝ) j
      have half : k/2=7*(l:ℝ) := by dsimp [k];ring
      rw [half] at g4 g3
      refine ⟨target lreal (k:=k) (M:=M) rfl rfl ?_ ?_ zn sl,g4 jm,g3⟩
      · nlinarith [mul_nonneg (show 0≤14*(l:ℝ) by positivity) j0]
      · dsimp [k,M]
        nlinarith only [mul_le_mul_of_nonneg_left jm (by positivity : 0≤14*(l:ℝ)),lreal]
  · obtain ⟨_,_,p,q⟩ := parity l jmax
    rw [mx] at p q
    have mass : dose l T=M := by rw [fin,p];dsimp [M,k];ring
    have sign : contrast l T=3*l := by rw [fin,q];ring
    have endR := (guards lreal (k:=k) (M:=M) rfl rfl low high al au ff (by positivity : (0:ℝ)≤0)
      (by linarith : (0:ℝ)≤2*l-1)).2.2.2.2
    rw [mass,sign,endR]
    refine ⟨rfl,rfl,rfl,?_⟩
    dsimp [read] at endR ⊢
    nlinarith only [endR,mul_nonneg f0 Lpos.le]

end LongTails.Proofs.SeparableLogisticAlternatingStart

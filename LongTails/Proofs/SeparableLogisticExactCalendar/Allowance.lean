import LongTails.Proofs.SeparableLogisticExactCalendar.Temperature
import LongTails.Proofs.SeparableLogisticPairedClock.Execution
import LongTails.Proofs.SeparableLogisticPairedClock.StepFloor
open Real LongTails.Proofs.SeparableLogisticObtuse LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticPairedClock.Geometry (geometry)
namespace LongTails.Proofs.SeparableLogisticExactCalendar
variable {I:Type*} [Fintype I] [DecidableEq I]
omit [Fintype I] in
lemma program (G:I→I→ℝ)(ζ δ:ℝ)(key:I)(l:List I)(v:I→ℝ)(pv:pivots (mild ζ G) δ l v):
    ∃act:ℕ→I,∀t<l.length,δ≤plan ζ G v act t (act t):=by
  induction l generalizing v with
  | nil => exact ⟨fun _=>key,by simp⟩
  | cons i l ih =>
    obtain ⟨first,many⟩:=pv
    let w:=next (mild ζ G) i v
    obtain ⟨a,rest⟩:=ih w many
    let act:ℕ→I:=fun | 0=>i | t+1=>a t
    have state(t):plan ζ G v act (t+1)=plan ζ G w a t:=by
      induction t with
      | zero=>rfl
      | succ t ih=>change next _ (a t) (plan ζ G v act (t+1))=_;rw [ih];rfl
    refine ⟨act,?_⟩
    intro t ht
    cases t with
    | zero=>exact first
    | succ t=>rw [state];exact rest t (by simpa using ht)

lemma paid {p:Params}{r N:ℕ}(hn:r+N=(p.n:ℕ))(hr:2≤r)(hN:1≤N)
    {g c δ:ℝ}(hg:0<g)(price:c*g^2=1)(cc:64≤c)(space:3*(r:ℝ)-1≤c)
    (fit:1+(1+2*(r:ℝ)/(N:ℝ))^2≤c)(γ:p.R*g=p.γ)(rp:0<p.R)(ep:0<p.ε)(eu:p.ε<log 2)
    (G:Matrix (Fin r) (Fin r) ℝ)(net:Network G (1/c) (2*(r:ℝ)/c))
    (key:Fin r)(l:List (Fin r))(v:Fin r→ℝ)(vn:∀i,0≤v i)(mass:∑i,v i≤1/(128*c))
    (calendar:pivots (mild (1/c) G) δ l v)(dp:0<δ)(d1:δ≤1)(small:(p.n:ℝ)*p.ε≤1/8192)
    (cap:(l.length:ℝ)≤δ/(32768*((p.n:ℝ)*p.ε)*log (64*(p.n:ℝ)*c^2/δ)))
    (seed:Nonempty (Instance p))(B:ℝ)(bp:0<B):
    ∃D:Instance p,∀j≤l.length,p.ε<loss D.val ((stoppedStep D.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  classical
  let :NeZero r:=⟨by omega⟩
  let x:ℝ:=p.n
  let E:=x*p.ε
  let L:=log (64*x*c^2/δ)
  have n0:0<x:=by dsimp only [x];exact_mod_cast p.n.pos
  have E0:0<E:=mul_pos n0 ep
  have cp:0<c:=by linarith only [cc]
  have r2:(2:ℝ)≤r:=by exact_mod_cast hr
  have rn:(r:ℝ)≤x:=by dsimp only [x];exact_mod_cast (show r≤(p.n:ℕ) by omega)
  have sq:1≤c^2:=one_le_pow₀ (by linarith only [cc])
  have inf:2≤64*x*c^2/δ:=(le_div_iff₀ dp).mpr (by nlinarith only [rn,r2,d1,mul_le_mul_of_nonneg_left sq n0.le])
  have L1:1/2≤L:=by dsimp only [L];linarith only [log_le_log (by norm_num:0<(2:ℝ)) inf,log_two_gt_d9]
  have L0:0<L:=by linarith only [L1]
  have cash: (l.length:ℝ)*(32768*E*L)≤δ:=(le_div_iff₀ (by positivity)).mp cap
  have g2:g^2=1/c:=by rw [eq_div_iff cp.ne'];linarith only [price,mul_comm c (g^2)]
  by_cases z:l.length=0
  · obtain ⟨seed⟩:=seed
    exact ⟨seed,fun j hj=>by have zero:j=0:=by omega
                             rw [zero,Function.iterate_zero_apply,loss_zero];exact eu⟩
  by_cases low:B<4*c*L/δ
  · apply LongTails.Proofs.SeparableLogisticPairedClock.Steps.anyHorizon (k:=(p.n:ℕ)-1) (by omega) (by omega) hg (g2.le.trans (one_div_le_one_div_of_le (by norm_num) cc)) rp γ bp ep eu l.length (by omega)
    rw [g2,show B*(1/c)=B/c by ring]
    change E*(1+B/c*l.length)≤1/4096
    have bh:B/c≤4*L/δ:=(div_le_iff₀ cp).mpr (by
      calc
        B ≤ 4*c*L/δ := low.le
        _ = 4*L/δ*c := by ring)
    have b:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bh (Nat.cast_nonneg (α:=ℝ) l.length)) E0.le
    have cash':(E*(4*L/δ*l.length))*δ≤1/8192*δ:=by field_simp;nlinarith only [cash]
    have lim:= (mul_le_mul_iff_left₀ dp).mp cash'
    change E≤1/8192 at small
    nlinarith only [b,lim,small]
  · have hot:=le_of_not_gt low
    have gate:=tariff r2 rn cc space dp d1 hot
    have gg := geometry r2 (by exact_mod_cast hN:(1:ℝ)≤N) price space fit d1
    let index:(Fin r ⊕ Fin N) ≃ Fin p.n:=Fintype.equivOfCardEq (by simp;omega)
    let emb:Fin r ↪ Fin p.n:=Fin.castLEEmb (by omega)
    let free:Fin p.n:=⟨r,by omega⟩
    have fresh(i:Fin r):emb i≠free:=by intro eq;have f:=congrArg Fin.val eq;exact i.isLt.ne (show i.val=r from f)
    obtain ⟨act,fire⟩:=program G (1/c) δ key l v calendar
    have miss:E<δ/2:=by
      have lp:(1:ℝ)≤l.length:=by exact_mod_cast (show 1≤l.length by omega)
      nlinarith only [cash,mul_le_mul_of_nonneg_right lp (show 0≤32768*E*L by positivity),mul_le_mul_of_nonneg_left L1 E0.le,E0]
    apply physical index ⟨0,by omega⟩ key emb free fresh G net gg.2.1 gg.2.2.1 ?_ hg.le rp γ v vn mass l.length act fire miss eu
    rw [show (p.n:ℝ)*g^2/2=(p.n:ℝ)/(2*c) by rw [g2];ring]
    exact gate
end LongTails.Proofs.SeparableLogisticExactCalendar

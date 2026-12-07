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

lemma temperatureCases {n r T:ℕ}{c δ E B:ℝ}(rn:(r:ℝ)≤n)(r2:2≤(r:ℝ))(tn:0<T)
    (cc:64≤c)(space:3*(r:ℝ)-1≤c)(dp:0<δ)(d1:δ≤1)(ep:0<E)(small:E≤1/8192)
    (cap:(T:ℝ)≤δ/(32768*E*log (64*(n:ℝ)*c^2/δ))):
    E*(1+B/c*T)≤1/4096 ∨ (Gates r (1/c) (2*(r:ℝ)/c) ((n:ℝ)/(2*c)) B (1/c) δ (1/(128*c)) ∧ E<δ/2):=by
  let L:=log (64*(n:ℝ)*c^2/δ)
  have n0:0<(n:ℝ):=by linarith only [r2,rn]
  have cp:0<c:=by linarith only [cc]
  have sq:1≤c^2:=one_le_pow₀ (by linarith only [cc])
  have inf:2≤64*(n:ℝ)*c^2/δ:=(le_div_iff₀ dp).mpr (by nlinarith only [rn,r2,d1,mul_le_mul_of_nonneg_left sq n0.le])
  have L1:1/2≤L:=by dsimp only [L];linarith only [log_le_log (by norm_num:0<(2:ℝ)) inf,log_two_gt_d9]
  have L0:0<L:=by linarith only [L1]
  have cash: (T:ℝ)*(32768*E*L)≤δ:=(le_div_iff₀ (by positivity)).mp cap
  by_cases low:B<4*c*L/δ
  · left
    have bh:B/c≤4*L/δ:=(div_le_iff₀ cp).mpr (by
      calc
        B ≤ 4*c*L/δ := low.le
        _ = 4*L/δ*c := by ring)
    have b:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bh (Nat.cast_nonneg (α:=ℝ) T)) ep.le
    have cash':(E*(4*L/δ*T))*δ≤1/8192*δ:=by field_simp;nlinarith only [cash]
    have lim:= (mul_le_mul_iff_left₀ dp).mp cash'
    nlinarith only [b,lim,small]
  · refine Or.inr ⟨tariff r2 rn cc space dp d1 (le_of_not_gt low),?_⟩
    have lp:(1:ℝ)≤T:=by exact_mod_cast (show 1≤T by omega)
    nlinarith only [cash,mul_le_mul_of_nonneg_right lp (show 0≤32768*E*L by positivity),mul_le_mul_of_nonneg_left L1 ep.le,ep]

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
  have cp:0<c:=by linarith only [cc]
  have r2:(2:ℝ)≤r:=by exact_mod_cast hr
  have rn:(r:ℝ)≤x:=by dsimp only [x];exact_mod_cast (show r≤(p.n:ℕ) by omega)
  have g2:g^2=1/c:=by rw [eq_div_iff cp.ne'];linarith only [price,mul_comm c (g^2)]
  by_cases z:l.length=0
  · obtain ⟨seed⟩:=seed
    exact ⟨seed,fun j hj=>by have zero:j=0:=by omega
                             rw [zero,Function.iterate_zero_apply,loss_zero];exact eu⟩
  rcases temperatureCases (n:=(p.n:ℕ)) rn r2 (by omega : 0<l.length) cc space dp d1
      (mul_pos (by exact_mod_cast p.n.pos) ep) small cap with cost|⟨gate,miss⟩
  · apply LongTails.Proofs.SeparableLogisticPairedClock.Steps.anyHorizon (k:=(p.n:ℕ)-1) (by omega) (by omega) hg (g2.le.trans (one_div_le_one_div_of_le (by norm_num) cc)) rp γ bp ep eu l.length (by omega)
    rw [g2,show B*(1/c)=B/c by ring];exact cost
  · have gg := geometry r2 (by exact_mod_cast hN:(1:ℝ)≤N) price space fit d1
    let index:(Fin r ⊕ Fin N) ≃ Fin p.n:=Fintype.equivOfCardEq (by simp;omega)
    let emb:Fin r ↪ Fin p.n:=Fin.castLEEmb (by omega)
    let free:Fin p.n:=⟨r,by omega⟩
    have fresh(i:Fin r):emb i≠free:=by intro eq;have f:=congrArg Fin.val eq;exact i.isLt.ne (show i.val=r from f)
    obtain ⟨act,fire⟩:=program G (1/c) δ key l v calendar
    apply physical index ⟨0,by omega⟩ key emb free fresh G net gg.2.1 gg.2.2.1 ?_ hg.le rp γ v vn mass l.length act fire miss eu
    rw [show (p.n:ℝ)*g^2/2=(p.n:ℝ)/(2*c) by rw [g2];ring]
    exact gate
end LongTails.Proofs.SeparableLogisticExactCalendar

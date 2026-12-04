import LongTails.Proofs.SeparableLogisticRelay.WideThermalEntrance
import LongTails.Proofs.SeparableLogisticRelay.WideThermalRepeat

namespace LogisticUniformCollision.ShortSeed

open Param Replay Real Set LongTails.Proofs.SeparableLogisticPlanarShooting
open Balanced.Wide

lemma wide_from_zero {B c δ T:ℝ} (M:ℕ) (big:10^80≤B) (dp:0<δ) (cp:1≤c) (tp:0<T)
    (heat:1≤B*δ) (band:1000*(B*δ)≤log T) (size:1000*log B≤T)
    (tu:1600*T≤B) (margin:10^8≤c*δ) (prec:10^7*exp (1800*c*δ)≤log B)
    (temp:2000≤log (B*δ)) (budget:(M:ℝ)≤c/10000):
    let β:=B*δ;let J:=periods B;let f:=frame (V J) c δ B
    ∃x,|x|≤16 ∧ ∀t≤M*duration β δ,∃a,
      1/(1+100*B*exp (β/100+1))≤weights B (f x) (orbit B (f x) Physical.zero t) a:=by
  intro β J f
  have bp:0<B:=by linarith only [big]
  have cpos:0<c:=by linarith only [cp]
  have b50:10^50≤B:=by linarith only [big]
  have sz:exp 100≤log B:=by
    have e:exp 100≤exp (1800*c*δ):=exp_le_exp.mpr (by nlinarith only [margin])
    linarith only [e,prec,exp_pos (1800*c*δ)]
  have logB:1000*β≤log B:=band.trans (log_le_log tp (by linarith only [tu,tp]))
  obtain ⟨S,sp,entered⟩:=entrance big dp cp tp heat band size (by linarith only [tu,tp]) margin prec
  let w:=fun x=>orbit B (f x) Physical.zero S
  let O:=fun x=>|x|≤16 ∧ Prepared B β c T (f x) S
  have F:ContinuousFrame f:=continuous (V J) c δ B
  have CW:ContinuousState w:=iter f F B _ ⟨continuous_const,continuous_const,continuous_const⟩ S
  have du:δ≤1/100:=by
    obtain ⟨a,b,ab,_,each⟩:=entered
    have q:O a:=(each a ⟨le_rfl,ab⟩).1
    have small:=q.2.core.δ.2
    change δ≤1/100000 at small;linarith only [small]
  obtain ⟨x,q,live⟩:=repeat_epochs b50 dp du (rfl : B*δ=β) temp logB sz M f w F CW O entered
    (fun _ q=>q.2.core) (fun _ _=>rfl)
    (fun x q=>⟨q.2.energy.1,by have u:Balanced.U (f x) (w x) B≤T:=q.2.energy.2;linarith only [u,tu]⟩)
    (fun _ q=>q.2.height) (fun x q=>by
      have h:=mul_le_mul budget q.2.axis q.2.core.s.1 (by positivity)
      apply h.trans_eq;field_simp [cpos.ne'];ring)
  refine ⟨x,q.1,?_⟩
  intro t lt
  by_cases old:t<S
  · obtain ⟨a,live⟩:=q.2.live t old
    have one:1≤exp (β/100+1):=one_le_exp_iff.mpr (by change 1≤β at heat;linarith only [heat])
    have e:4*T≤100*B*exp (β/100+1):=by nlinarith only [mul_le_mul_of_nonneg_left one bp.le,tu,tp]
    exact ⟨a,(one_div_le_one_div_of_le (by linarith only [tp]:0<1+4*T) (by linarith only [e])).trans live⟩
  · rw [show t=S+(t-S) by omega,orbit_add]
    have cost:M*duration β δ≤M*(1+duration β δ+rampTime B+4):=Nat.mul_le_mul_left _ (by omega)
    exact live (t-S) (by change t-S<M*(1+duration β δ+rampTime B+4);omega)

end LogisticUniformCollision.ShortSeed

import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxSchedule
import LongTails.Proofs.SeparableLogisticFourPoint.PositiveCycle
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm LongTails.Proofs.SeparableLogisticBlockShooting
noncomputable def endState (B:ℝ) (f:Frame) (w:State) (v:ℕ→ℝ) (n:ℕ):State:=
  let p:=driftPath B f w v n
  evolve true B f (tilt f p) p.h (v n)
noncomputable def targAt (B:ℝ) (f:Frame) (v:ℕ→ℝ) (n r:ℕ):ℝ:=
  LongTails.Proofs.SeparableLogisticBoxInverse.odds (knob (if r=n then true else heatAt r) f.δ (v r))/B
noncomputable def offset (J m:ℕ):=1+(11*J+6)+2+m
noncomputable def travel (j:ℕ):=elapsed (fun r=>timed (heatAt r)) (26*j)+1
lemma replay {B ν M t:ℝ} {f:Frame} {J m j:ℕ} {v:ℕ→ℝ}
    (A:Env B ν f) (tap:t=weights B f (burnEnd f B J) 2)
    (C:Supply B ν M f (seed f B t J m) (26*j))
    (V:∀r≤26*j,v r∈Icc (0:ℝ) 1)
    (matchScore:∀r≤26*j,(driftPath B f (seed f B t J m) v r).second f=targAt B f v (26*j) r)
    (early:∀r<offset J m, ∃i,margin (orbit B f Physical.zero r) f i≤0):
    orbit B f Physical.zero (offset J m+travel j)=endState B f (seed f B t J m) v (26*j) ∧
    ∀r<offset J m+travel j, ∃i,1/2≤weights B f (orbit B f Physical.zero r) i:=by
  let n:=26*j;let z:=seed f B t J m;let p:=driftPath B f z v
  let dur (r:ℕ):=timed (heatAt r)
  have zero:orbit B f Physical.zero (offset J m)=z:=by
    change orbit B f Physical.zero ((1+(11*J+6)+2)+m)=_
    rw [orbit_add,orbit_add,orbit_add]
    change orbit B f (realStep B f (realStep B f (orbit B f (realStep B f Physical.zero) (11*J+6)))) m=_
    rw [Physical.first];change orbit B f (realStep B f (realStep B f (burnEnd f B J))) m=_
    dsimp only [z,seed];rw [tap,actual_tap]
  have rc (r:ℕ) (hr:r≤n):
      entry B f (tilt f (p r)) (p r).h (knob (if r=n then true else heatAt r) f.δ (v r))=p r:=by
    change clampSecond f _ _ (targAt B f v n r)=_
    rw [←matchScore r hr];apply recover
  have tube (r:ℕ) (hr:r≤n) :=
    limits A C (run A C (fun q l=>V q l.le) r hr) hr
  let good (u:State):=∃i,1/2≤weights B f u i
  have part (r:ℕ) (hr:r<n):
      (realStep B f)^[dur r] (p r)=p (r+1) ∧ ∀s<dur r,good ((realStep B f)^[s] (p r)):=by
    have e:=rc r hr.le;rw [ite_eq_right hr.ne] at e
    obtain ⟨u,h⟩:=tube r hr.le
    have act:=(cycle A (heatAt r) (V r hr.le) u h).active
    refine ⟨?_,?_⟩
    · change orbit B f (p r) (dur r)=evolve _ B f _ _ _
      dsimp only [evolve];rw [e]
    · intro s sl;specialize act s sl;rw [e] at act;exact act
  obtain ⟨junction,safe⟩:=chain (realStep B f) p good dur n part
  have fit:=rc n le_rfl;rw [ite_eq_left rfl] at fit
  obtain ⟨u,h⟩:=tube n le_rfl
  have last:=(cycle A true (V n le_rfl) u h).active 0 (show 0<timed true by decide)
  rw [fit] at last
  have bridge:orbit B f Physical.zero (offset J m+elapsed dur n)=p n:=by
    rw [orbit_add,zero];exact junction
  refine ⟨?_,?_⟩
  · rw [show offset J m+travel j=(offset J m+elapsed dur n)+1 by dsimp only [travel,n,dur];omega,orbit_add,bridge]
    change orbit B f (p n) 1=orbit B f _ (timed true);rw [fit];rfl
  · intro r hr
    by_cases old:r<offset J m
    · obtain ⟨i,h⟩:=early r old;refine ⟨i,?_⟩
      have id:weights B f (orbit B f Physical.zero r) i=sigmoid (-(B*margin (orbit B f Physical.zero r) f i)):=by fin_cases i <;> rfl
      rw [id]
      have hs:=Real.sigmoid_monotone (show 0≤ -(B*margin (orbit B f Physical.zero r) f i) by nlinarith only [mul_nonpos_of_nonneg_of_nonpos A.positive.le h])
      simpa only [Real.sigmoid_zero,one_div] using hs
    · let q:=r-offset J m
      have eq:r=offset J m+q:=by dsimp only [q];omega
      rw [eq,orbit_add,zero];change good ((realStep B f)^[q] (p 0))
      by_cases small:q<elapsed dur n
      · exact safe q small
      · have same:q=elapsed dur n:=by change r<offset J m+(elapsed dur n+1) at hr;omega
        rw [same,junction];exact last
end LogisticUniformCollision.HighBox

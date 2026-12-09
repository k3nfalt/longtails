import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxPorts
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm LongTails.Proofs.SeparableLogisticBlockShooting LongTails.Proofs.SeparableLogisticBoxInverse
lemma exact_warm {B c ν d₀:ℝ} {I:Type*} {J m j:ℕ} (ι:Ports j→I) (C:Schedule B c ν J m j d₀)
    (Z X:Box I→ℝ) (x:Box I) (all:∀e,aux ι B c d₀ J m Z X e x=0):
    let f:=bodyAt ι c d₀ J x;let w:=handoff ι B c d₀ J m x;let duration:=offset J m+travel j
    orbit B f Physical.zero duration=w ∧ tilt f w=Z x ∧ w.first=X x ∧
    ∀r<duration, ∃i,1/2≤weights B f (orbit B f Physical.zero r) i:=by
  intro f w duration;let n:=26*j;let v r:=dial ι r x;let t:=tapAt ι c d₀ J x
  let p r:=framePath ι B c d₀ J m r x;let z:=warm ι B c d₀ J m x
  let y r:=aim ι B c d₀ J r x
  have facts:=prepared ι C x;have e:Env B ν f:=facts.env
  have a:odds t/B=(burnEnd f B J).third f:=sub_eq_zero.mp (all (.inl 0))
  have b:tilt f w=Z x:=sub_eq_zero.mp (all (.inl 1))
  have h:y 0=z.second f:=sub_eq_zero.mp (all (.inl 2))
  let vEnd:Fin (n+1):=⟨n,by omega⟩
  have vEq:vEnd.val=n:=rfl
  have terminal:w.first=X x:=by
    have q:=all (.inr vEnd)
    simp only [aux,show vEnd.val=26*j from vEq,ite_true] at q;exact sub_eq_zero.mp q
  have matching (r:ℕ) (hr:r≤n):(p r).second f=y r:=by
    cases r with
    | zero=>exact h.symm
    | succ r=>
      let u:Fin (n+1):=⟨r,by omega⟩
      have ne:u.val≠26*j:=by change r≠n;omega
      have q:=all (.inr u);simp only [aux,ite_eq_right ne] at q
      exact (sub_eq_zero.mp q).symm
  have t0:t∈Ioo (0:ℝ) 1:=((inputs ι C).2.2 x).1
  have eq:t=weights B f (burnEnd f B J) 2:=by
    change t=sigmoid (-(B*(burnEnd f B J).third f));rw [←a];exact (inverse e.positive t0).symm
  have rr:=replay (v:=v) e eq facts.source (fun r _=>dial_mem ι r x) matching (facts.history eq)
  exact ⟨rr.1,b,terminal,rr.2⟩
lemma height_out {B c ν d₀:ℝ} {I:Type*} {J m j:ℕ} (ι:Ports j→I) (C:Schedule B c ν J m j d₀)
    (x:Box I):let f:=bodyAt ι c d₀ J x;let w:=handoff ι B c d₀ J m x
    w.h∈Icc (100*f.δ) (13/100):=by
  intro f w;let z:=warm ι B c d₀ J m x
  have facts:=prepared ι C x;have e:Env B ν f:=facts.env
  obtain ⟨_,_,_,l,u⟩:=terminal j e facts.source (fun r _=>dial_mem ι r x)
  change 25*(j:ℝ)/2*f.s≤w.h-z.h at l
  change w.h-z.h≤3*(((26*j:ℕ):ℝ)+1)*f.s at u
  have sl:1/c≤f.s:=(Adjustable.body e.band e.delta.1 (by linarith only [e.delta.2]) facts.room).2.1
  have low:1000*d₀≤(j:ℝ)*(1/c):=by simpa only [mul_one_div] using C.above
  have ang:f.δ∈Icc (99*d₀/100) (101*d₀/100):=facts.angle
  have zh:0≤z.h:=facts.source.h0;have cap:z.h+3*((26*j:ℕ):ℝ)*f.s≤1/8:=facts.reserve
  constructor
  · nlinarith only [l,low,mul_le_mul_of_nonneg_left sl (Nat.cast_nonneg j (α:=ℝ)),zh,ang.2,C.positive]
  · nlinarith only [u,cap,e.leak.2,e.delta.2]
end LogisticUniformCollision.HighBox

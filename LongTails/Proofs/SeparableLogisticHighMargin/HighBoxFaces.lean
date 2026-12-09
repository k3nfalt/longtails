import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxPorts
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm Adjustable LongTails.Proofs.SeparableLogisticBlockShooting LongTails.Proofs.SeparableLogisticBoxInverse
variable {I:Type*} {j:ℕ}
lemma faces_aux {B c ν d₀:ℝ} {J m:ℕ} (ι:Ports j→I) (C:Schedule B c ν J m j d₀)
    {Z X:Box I→ℝ} (zc:Continuous Z) (xc:Continuous X)
    (zw:∀x,Z x∈Icc ((bodyAt ι c d₀ J x).δ/50) (3*(bodyAt ι c d₀ J x).δ/25))
    (xw:∀x,|X x|≤(bodyAt ι c d₀ J x).δ/100):
    ∀e,faces (ι e) (aux ι B c d₀ J m Z X e):=by
  let f:=bodyAt ι c d₀ J;let t:=tapAt ι c d₀ J;let w:=handoff ι B c d₀ J m
  let z:=warm ι B c d₀ J m;let p:=framePath ι B c d₀ J m;let y:=aim ι B c d₀ J
  obtain ⟨F,T,τ⟩:=inputs ι C;obtain ⟨P,W,Y⟩:=transit ι C
  have A (x:Box I):Env B ν (f x):=(prepared ι C x).env
  have ter x:=terminal j (A x) (prepared ι C x).source (fun r _=>dial_mem ι r x)
  have sc:Flow z:=cont_seed F T J m
  intro e;cases e with
  | inl i=>
    fin_cases i
    · change faces _ (fun x=>odds (t x)/B-(burnEnd (f x) B J).third (f x))
      refine ⟨(odds_cont B T (fun x=>(τ x).1)).sub (third_cont F (history_shape J F)),?_,?_⟩
      · intro x edge;have q:=(prepared ι C x).first.1 edge;change (burnEnd (f x) B J).third (f x)≤ -((f x).δ/10) at q
        nlinarith only [q,(abs_le.mp (τ x).2).1,(A x).delta.1]
      · intro x edge;have q:=(prepared ι C x).first.2 edge;change (f x).δ/10≤(burnEnd (f x) B J).third (f x) at q
        nlinarith only [q,(abs_le.mp (τ x).2).2,(A x).delta.1]
    · change faces _ (fun x=>tilt (f x) (w x)-Z x)
      refine ⟨(tilt_cont F W).sub zc,?_,?_⟩
      · intro x edge;apply sub_nonneg.mpr
        exact (final_degree j (A x) (prepared ι C x).source (fun r _=>dial_mem ι r x) (by linarith only [C.M]) C.length (pick_mem ι (.inl 1) x) rfl (zw x)).1 edge
      · intro x edge;apply sub_nonpos.mpr
        exact (final_degree j (A x) (prepared ι C x).source (fun r _=>dial_mem ι r x) (by linarith only [C.M]) C.length (pick_mem ι (.inl 1) x) rfl (zw x)).2 edge
    · change faces _ (fun x=>y 0 x-(z x).second (f x))
      refine ⟨(Y 0).1.sub (second_cont F sc),?_,?_⟩
      · intro x edge;have q:=(prepared ι C x).initial.1 edge
        change (z x).second (f x)≤ -((f x).δ/10) at q;have rd:|y 0 x|≤(f x).δ/1000:=(Y 0).2 x
        linarith only [q,(abs_le.mp rd).1,(A x).delta.1]
      · intro x edge;have q:=(prepared ι C x).initial.2 edge
        change (f x).δ/10≤(z x).second (f x) at q;have rd:|y 0 x|≤(f x).δ/1000:=(Y 0).2 x
        linarith only [q,(abs_le.mp rd).2,(A x).delta.1]
  | inr i=>
    change faces _ (fun x=>if i.val=26*j then (w x).first-X x else y (i+1:ℕ) x-(p (i+1:ℕ) x).second (f x))
    by_cases last:i.val=26*j
    · simp only [ite_eq_left last]
      refine ⟨(first_cont W).sub xc,?_,?_⟩
      · intro x edge;have v:dial ι (26*j) x=0:=by rw [←last,dial_at];exact edge
        have q:(f x).δ/10≤(w x).first:=(ter x).2.1 v
        have rd:|X x|≤(f x).δ/100:=xw x
        linarith only [q,(abs_le.mp rd).2,(A x).delta.1]
      · intro x edge;have v:dial ι (26*j) x=1:=by rw [←last,dial_at];exact edge
        have q:(w x).first≤ -((f x).δ/10):=(ter x).2.2.1 v
        have rd:|X x|≤(f x).δ/100:=xw x
        linarith only [q,(abs_le.mp rd).1,(A x).delta.1]
    · simp only [ite_eq_right last]
      have less:i.val<26*j:=by have :=i.isLt;omega
      have report (x:Box I):Report (heatAt i) B ν (f x) (tilt (f x) (p i x)) (p i x).h (dial ι i x):=by
        have sup:Supply B ν (total J) (f x) (z x) (26*j):=(prepared ι C x).source
        have ⟨u,h⟩:=limits (A x) sup (run (A x) sup (fun r _=>dial_mem ι r x) i less.le) less.le
        exact cycle (A x) _ (dial_mem ι i x) u h
      refine ⟨(Y _).1.sub (second_cont F (P _)),?_,?_⟩
      · intro x edge;have v:dial ι i x=0:=by rw [dial_at];exact edge
        have q:(p (i+1:ℕ) x).second (f x)≤ -((f x).δ/10):=(report x).left v
        have rd:|y (i+1:ℕ) x|≤(f x).δ/1000:=(Y _).2 x
        linarith only [q,(abs_le.mp rd).1,(A x).delta.1]
      · intro x edge;have v:dial ι i x=1:=by rw [dial_at];exact edge
        have q:(f x).δ/10≤(p (i+1:ℕ) x).second (f x):=(report x).right v
        have rd:|y (i+1:ℕ) x|≤(f x).δ/1000:=(Y _).2 x
        linarith only [q,(abs_le.mp rd).2,(A x).delta.1]
end LogisticUniformCollision.HighBox

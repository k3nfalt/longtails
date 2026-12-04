import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxFamily
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxReplay
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm LongTails.Proofs.SeparableLogisticBlockShooting LongTails.Proofs.SeparableLogisticBoxInverse
abbrev Ports (j:ℕ):=Fin 3 ⊕ Fin (26*j+1)
variable {I:Type*} {j:ℕ}
def pick (ι:Ports j→I) (i:Ports j) (x:Box I):ℝ:=x.val (ι i)
lemma pick_cont (ι:Ports j→I) (i:Ports j):Continuous (pick ι i):=(continuous_apply _).comp continuous_subtype_val
lemma pick_mem (ι:Ports j→I) (i:Ports j) (x:Box I):pick ι i x∈Icc (0:ℝ) 1:=⟨x.2.1 _,x.2.2 _⟩
def dial (ι:Ports j→I) (r:ℕ):Box I→ℝ:=if h:r<26*j+1 then pick ι (.inr ⟨r,h⟩) else fun _=>0
lemma dial_at (ι:Ports j→I) (r:Fin (26*j+1)) (x:Box I):dial ι r x=pick ι (.inr r) x:=by simp [dial,r.isLt]
lemma dial_cont (ι:Ports j→I) (r:ℕ):Continuous (dial ι r):=by unfold dial;split <;> first | exact pick_cont _ _ | exact continuous_const
lemma dial_mem (ι:Ports j→I) (r:ℕ) (x:Box I):dial ι r x∈Icc (0:ℝ) 1:=by unfold dial;split <;> first | exact pick_mem _ _ _ | exact ⟨le_rfl,zero_le_one⟩
noncomputable def bodyAt (ι:Ports j→I) (c d₀:ℝ) (J:ℕ) (x:Box I):=sensor c d₀ J j (pick ι (.inl 0) x) (pick ι (.inl 1) x)
noncomputable def tapAt (ι:Ports j→I) (c d₀:ℝ) (J:ℕ) (x:Box I):=preTap (bodyAt ι c d₀ J x) (pick ι (.inl 2) x)
noncomputable def warm (ι:Ports j→I) (B c d₀:ℝ) (J m:ℕ) (x:Box I):=seed (bodyAt ι c d₀ J x) B (tapAt ι c d₀ J x) J m
noncomputable def framePath (ι:Ports j→I) (B c d₀:ℝ) (J m:ℕ) (r:ℕ) (x:Box I):=
  driftPath B (bodyAt ι c d₀ J x) (warm ι B c d₀ J m x) (fun i=>dial ι i x) r
noncomputable def handoff (ι:Ports j→I) (B c d₀:ℝ) (J m:ℕ) (x:Box I):=
  endState B (bodyAt ι c d₀ J x) (warm ι B c d₀ J m x) (fun i=>dial ι i x) (26*j)
noncomputable def aim (ι:Ports j→I) (B c d₀:ℝ) (J r:ℕ) (x:Box I):=
  targAt B (bodyAt ι c d₀ J x) (fun i=>dial ι i x) (26*j) r
noncomputable def aux (ι:Ports j→I) (B c d₀:ℝ) (J m:ℕ) (Z X:Box I→ℝ) (p:Ports j) (x:Box I):ℝ:=
  let f:=bodyAt ι c d₀ J x;let w:=handoff ι B c d₀ J m x
  match p with
  | .inl a=>if a=0 then odds (tapAt ι c d₀ J x)/B-(burnEnd f B J).third f
            else if a=1 then tilt f w-Z x else aim ι B c d₀ J 0 x-(warm ι B c d₀ J m x).second f
  | .inr i=>if i.val=26*j then w.first-X x
            else aim ι B c d₀ J (i+1:ℕ) x-(framePath ι B c d₀ J m (i+1:ℕ) x).second f
lemma prepared {B c ν d₀:ℝ} {J m:ℕ} (ι:Ports j→I) (C:Schedule B c ν J m j d₀) (x:Box I):
    Trial B c ν d₀ (pick ι (.inl 0) x) (pick ι (.inl 1) x) (pick ι (.inl 2) x) J m j:=
  trial C (pick_mem ..) (pick_mem ..) (pick_mem ..)
lemma inputs {B c ν d₀:ℝ} {J m:ℕ} (ι:Ports j→I) (C:Schedule B c ν J m j d₀):
    Shape (bodyAt ι c d₀ J) ∧ Continuous (tapAt ι c d₀ J) ∧
    (∀x,tapAt ι c d₀ J x∈Ioo (0:ℝ) 1 ∧ |odds (tapAt ι c d₀ J x)/B|≤(bodyAt ι c d₀ J x).δ/1000):=by
  have F:Shape (bodyAt ι c d₀ J):=sensor_cont C (pick_cont ..) (pick_cont ..) (fun _=>⟨pick_mem ..,pick_mem ..⟩)
  refine ⟨F,?_,?_⟩
  · have d:=F.d;have t:=pick_cont ι (.inl 2);unfold tapAt preTap;fun_prop
  · intro x;let f:=bodyAt ι c d₀ J x;let t:=tapAt ι c d₀ J x;have A:Env B ν f:=(prepared ι C x).env
    have θ:=pick_mem ι (.inl 2) x
    have band:t∈Icc (1/8:ℝ) (1/4):=by
      change 1/8≤1/6+f.δ*(1+pick ι (.inl 2) x/2) ∧ 1/6+f.δ*(1+pick ι (.inl 2) x/2)≤1/4
      constructor <;> nlinarith only [A.delta.1,A.delta.2,mul_le_mul_of_nonneg_left θ.1 A.delta.1.le,mul_le_mul_of_nonneg_left θ.2 A.delta.1.le]
    refine ⟨⟨by linarith only [band.1],by linarith only [band.2]⟩,?_⟩
    apply odds_width A.positive (by linarith only [A.delta.1]) (show t∈Icc (1/8:ℝ) (1-1/8) from ⟨band.1,by linarith only [band.2]⟩)
    exact A.ghost.trans_lt (by linarith only [A.small,A.delta.2])
lemma transit {B c ν d₀:ℝ} {J m:ℕ} (ι:Ports j→I) (C:Schedule B c ν J m j d₀):
    (∀r,Flow (framePath ι B c d₀ J m r)) ∧ Flow (handoff ι B c d₀ J m) ∧
    ∀r,Continuous (aim ι B c d₀ J r) ∧ ∀x,|aim ι B c d₀ J r x|≤(bodyAt ι c d₀ J x).δ/1000:=by
  let f:=bodyAt ι c d₀ J
  obtain ⟨F,T,_⟩:=inputs ι C
  have A (x:Box I):Env B ν (f x):=(prepared ι C x).env
  have P:Flow (warm ι B c d₀ J m):=cont_seed F T J m
  have walk r:Flow (framePath ι B c d₀ J m r):=path_cont F P A (dial_cont _) (dial_mem _) r
  refine ⟨walk,warm_evolve true F A (tilt_cont F (walk _)) (walk _).h (dial_cont _ _) (dial_mem _ _),?_⟩
  intro r;let b:=if r=26*j then true else heatAt r
  let q (x:Box I):=knob b (f x).δ (dial ι r x)
  have sel x:=bounds (A x) b (dial_mem ι r x)
  refine ⟨odds_cont B (q:=q) ?_ (fun x=>(sel x).1),fun x=>(sel x).2.1⟩
  have d:Continuous (fun x=>(f x).δ):=F.d;have v:=dial_cont ι r
  dsimp only [q,knob];cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
end LogisticUniformCollision.HighBox

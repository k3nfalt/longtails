import LongTails.Proofs.SeparableLogisticIsotonic.PoolBudget
import LongTails.Proofs.SeparableLogisticIsotonic.RampGrain

namespace LogisticRenewal.PilotFrontier
open LogisticRenewal.Weighted
noncomputable section

structure Block where
  tree:Recipe
  valid:tree.Valid
  mass_pos:0<tree.mass
  energy_pos:0<tree.energy
  attained:tree.height=tree.energy/tree.mass
  one:1≤tree.fee

def Block.rent (B:Block):=B.tree.mass^2/B.tree.energy
lemma Block.height_pos (B:Block):0<B.tree.height:=B.attained ▸ div_pos B.energy_pos B.mass_pos
lemma Block.width (B:Block):B.rent=B.tree.mass/B.tree.height:=by
  unfold Block.rent;rw [B.attained];field_simp [B.mass_pos.ne',B.energy_pos.ne']

def glue (A B:Block) (ordered:A.tree.height≤B.tree.height):Block where
  tree:=.join A.tree B.tree
  valid:=⟨A.valid,B.valid,A.mass_pos,A.energy_pos,A.attained⟩
  mass_pos:=add_pos A.mass_pos B.mass_pos
  energy_pos:=add_pos A.energy_pos B.energy_pos
  attained:=by
    dsimp only [Recipe.height,Recipe.energy,Recipe.mass]
    rw [show B.tree.height*B.tree.mass=B.tree.energy by rw [B.attained,div_mul_cancel₀ _ B.mass_pos.ne']]
    apply max_eq_right
    rw [le_div_iff₀ (add_pos A.mass_pos B.mass_pos),mul_add,
      show A.tree.height*A.tree.mass=A.tree.energy by rw [A.attained,div_mul_cancel₀ _ A.mass_pos.ne']]
    linarith only [mul_le_mul_of_nonneg_right ordered B.mass_pos.le,
      show B.tree.height*B.tree.mass=B.tree.energy by rw [B.attained,div_mul_cancel₀ _ B.mass_pos.ne']]
  one:=A.one.trans (le_max_left ..)

def rent:List Block→ℝ
  | []=>0
  | A::L=>rent L+A.rent

def word:List Block→List (ℝ×ℝ)
  | []=>[]
  | A::L=>word L++A.tree.word

def funded:List Block→ℝ→Prop
  | [],_=>True
  | A::L,U=>funded L U ∧ rent L+A.tree.fee≤U

def ordered:List Block→Prop
  | []=>True
  | A::L=>ordered L ∧ ∀B∈L,A.tree.height≤B.tree.height

def space:List Block→ℝ→ℝ→Prop
  | [],_,_=>True
  | A::L,q,U=>space L (A.tree.mass+q) U ∧ rent L+(A.tree.mass+q)/A.tree.height≤U

lemma glue_funded (A B:Block) (h:A.tree.height≤B.tree.height) {x U:ℝ}
    (old:x+A.tree.fee≤U) (fresh:x+A.rent+B.tree.fee≤U)
    (extra:x+(A.tree.mass+B.tree.mass)/A.tree.height≤U):
    x+(glue A B h).tree.fee≤U:=by
  change x+max A.tree.fee (A.rent+max 1 (max B.tree.fee (B.tree.mass/A.tree.height)))≤U
  rw [add_max,max_le_iff,←add_assoc,add_max,max_le_iff,add_max,max_le_iff]
  refine ⟨old,by linarith only [fresh,B.one],fresh,?_⟩
  rw [A.width]
  rw [add_div] at extra
  linarith only [extra]

end
end LogisticRenewal.PilotFrontier

namespace LogisticRenewal.PilotFrontier
open Motif Weighted
noncomputable section

structure Segment (p e : ℕ → ℝ) (s k : ℕ) (A : Block) : Prop where
  length_pos : 0 < k
  mass : A.tree.mass = roll p s k
  energy : A.tree.energy = roll e s k
  above : ∀ j ≤ k, roll e s j ≤ A.tree.height * roll p s j

lemma roll_mono (p : ℕ → ℝ) (pp : ∀ i, 0 ≤ p i) (s : ℕ) {i j : ℕ} (h : i ≤ j) :
    roll p s i ≤ roll p s j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [roll_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => pp _)

lemma Segment.join {p e : ℕ → ℝ} (pp : ∀ i, 0 ≤ p i) {s k l : ℕ} {A B : Block}
    (first : Segment p e s k A) (second : Segment p e (s+k) l B)
    (h : A.tree.height ≤ B.tree.height) : Segment p e s (k+l) (glue A B h) := by
  let G := glue A B h
  have gm : G.tree.mass = A.tree.mass + B.tree.mass := rfl
  have ge : G.tree.energy = A.tree.energy + B.tree.energy := rfl
  have eqn (X : Block) : X.tree.height * X.tree.mass = X.tree.energy := by
    rw [X.attained, div_mul_cancel₀ _ X.mass_pos.ne']
  have balance := eqn G
  rw [gm, ge, mul_add] at balance
  have lo : A.tree.height ≤ G.tree.height := le_max_left ..
  have hi : G.tree.height ≤ B.tree.height := by
    rw [G.attained, div_le_iff₀ G.mass_pos, gm, ge, mul_add, ← eqn B, ← eqn A]
    exact add_le_add (mul_le_mul_of_nonneg_right h A.mass_pos.le) le_rfl
  refine ⟨Nat.add_pos_left first.length_pos _, gm.trans (by rw [roll_add, first.mass, second.mass]),
    ge.trans (by rw [roll_add, first.energy, second.energy]), ?_⟩
  intro j jk
  by_cases small : j ≤ k
  · exact (first.above j small).trans (mul_le_mul_of_nonneg_right lo
      (Finset.sum_nonneg fun _ _ => pp _))
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ j)
    have il : i ≤ l := by omega
    rw [roll_add, roll_add, ←first.mass, ←first.energy, mul_add]
    have tail := second.above i il
    have mass := roll_mono p pp (s+k) il
    rw [←second.mass] at mass
    nlinarith only [tail, balance, eqn B, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr mass)]

inductive Span (p e : ℕ → ℝ) (s : ℕ) : List Block → ℕ → Prop
  | empty : Span p e s [] 0
  | add {L : List Block} {m k : ℕ} {A : Block} :
      Span p e s L m → Segment p e (s+m) k A → Span p e s (A::L) (m+k)

lemma insertSpan {p e : ℕ → ℝ} (pp : ∀ i, 0 ≤ p i) {s m : ℕ} {L : List Block}
    (span : Span p e s L m) {k : ℕ} (B : Block) (segment : Segment p e (s+m) k B)
    {U : ℝ} (o : ordered L) (f : funded L U)
    (ready : space L B.tree.mass U) (capital : rent L + B.tree.fee ≤ U) :
    ∃ R, ordered R ∧ funded R U ∧ word R = word L ++ B.tree.word ∧ Span p e s R (m+k) := by
  induction span generalizing B k with
  | empty => exact ⟨[B], ⟨trivial, by simp⟩, ⟨trivial,capital⟩, rfl, .add .empty segment⟩
  | @add L m i A before sa ih =>
    by_cases h : A.tree.height ≤ B.tree.height
    · have sb : Segment p e (s+m+i) k B := by simpa only [Nat.add_assoc] using segment
      have merged := sa.join pp sb h
      have cost := glue_funded A B h f.2 capital ready.2
      obtain ⟨R, ho, hf, hw, hs⟩ := ih (glue A B h) merged o.1 f.1 ready.1 cost
      refine ⟨R, ho, hf, ?_, by simpa only [Nat.add_assoc] using hs⟩
      rw [hw]
      exact (List.append_assoc ..).symm
    · refine ⟨B::A::L, ⟨o, ?_⟩, ⟨f, capital⟩, rfl, .add (.add before sa) segment⟩
      intro X hx
      rcases List.mem_cons.mp hx with rfl | tail
      · exact le_of_not_ge h
      · exact (le_of_not_ge h).trans (o.2 X tail)

end
end LogisticRenewal.PilotFrontier

namespace LogisticRenewal.PilotFrontier
open Motif Weighted
noncomputable section

def Ceiling (p e : ℕ → ℝ) (s n : ℕ) (H : ℝ) :=
  ∀ j ≤ n, roll e s j ≤ H * roll p s j

lemma Ceiling.weaken {p e : ℕ → ℝ} (pp : ∀ i, 0 ≤ p i) {s n : ℕ} {H K : ℝ}
    (bound : Ceiling p e s n H) (h : H ≤ K) : Ceiling p e s n K :=
  fun j hj => (bound j hj).trans (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => pp _))

lemma Ceiling.append {p e : ℕ → ℝ} {s k l : ℕ} {H : ℝ} (a : Ceiling p e s k H)
    (b : Ceiling p e (s+k) l H) : Ceiling p e s (k+l) H := by
  intro j hj
  by_cases h : j ≤ k
  · exact a j h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ j)
  rw [roll_add, roll_add, mul_add]
  exact add_le_add (a k le_rfl) (b i (by omega))

lemma Span.strip {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i)
    {s m t : ℕ} {L : List Block} (span : Span p e s L m) (o : ordered L)
    (below : ∀ B ∈ L, Ceiling p e (s+m) t B.tree.height) {C : ℝ}
    (cert : tests p e s (m+t+1) C) :
    tests p e (s+m) (t+1) (C-rent L) ∧ 0 ≤ C-rent L := by
  induction span generalizing t with
  | empty =>
    have z := cert 0 (by omega) (fun _ => 1) (by simp) monotone_const
    simpa [rent] using And.intro cert (show 0 ≤ C by simpa using z)
  | @add L m k A before seg ih =>
    have joined : Ceiling p e (s+m) (k+t) A.tree.height :=
      Ceiling.append seg.above (by simpa only [Nat.add_assoc] using below A (by simp))
    have old (B : Block) (hB : B ∈ L) := joined.weaken (fun i => (pp i).le) (o.2 B hB)
    obtain ⟨remaining, _⟩ := ih o.1 old (by simpa only [Nat.add_assoc] using cert)
    have price := strict_split p e pp ep (s+m) k t seg.length_pos _ remaining
      (by simpa only [Ceiling, height, ←seg.energy, ←seg.mass, ←A.attained, Nat.add_assoc] using below A (by simp))
    simpa only [rent, Block.rent, seg.energy, seg.mass, Nat.add_assoc, sub_add_eq_sub_sub] using price

lemma Span.room {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i)
    (e4 : ∀ i, (p i)^2 ≤ 4*e i) {s m t : ℕ} {L : List Block}
    (span : Span p e s L m) (o : ordered L)
    (below : ∀ B ∈ L, Ceiling p e (s+m) t B.tree.height) {C D r : ℝ}
    (cert : tests p e s (m+t+1) C) (rp : 1 ≤ r) (big : 128*r^2 ≤ D)
    (step : ∀ j > s, j = s+m+t → p j ≤ r*p (j-1)) :
    space L (roll p (s+m) t + p (s+m+t)) (C+D) := by
  induction span generalizing t with
  | empty => trivial
  | @add L m k A before seg ih =>
    have joined : Ceiling p e (s+m) (k+t) A.tree.height :=
      Ceiling.append seg.above (by simpa only [Nat.add_assoc] using below A (by simp))
    have old (B : Block) (hB : B ∈ L) := joined.weaken (fun i => (pp i).le) (o.2 B hB)
    have cert' : tests p e s (m+(k+t)+1) C := by simpa only [Nat.add_assoc] using cert
    have grow : ∀ j > s, j = s+m+(k+t) → p j ≤ r*p (j-1) := by
      simpa only [Nat.add_assoc] using step
    have left := ih o.1 old cert' grow
    obtain ⟨remaining, cn⟩ := before.strip pp ep o.1 old cert'
    have kp := seg.length_pos
    have last := RampGrain.preceding p e pp ep e4 (s:=s+m) (N:=k+t) (by omega)
      cn rp big A.height_pos remaining joined (by
        have h := grow (s+m+(k+t)) (by omega) rfl
        rwa [show s+m+(k+t)-1=s+m+(k+t-1) by omega] at h)
    have mass : roll p (s+m) (k+t) = A.tree.mass + roll p (s+(m+k)) t := by
      rw [roll_add, ←seg.mass, Nat.add_assoc]
    have ix : s+m+(k+t) = s+(m+k)+t := by omega
    rw [mass,ix] at left last
    refine ⟨by simpa only [add_assoc] using left, ?_⟩
    have bound := (div_le_iff₀ A.height_pos).mpr last
    rw [add_assoc] at bound
    linarith only [bound]

end
end LogisticRenewal.PilotFrontier

namespace LogisticRenewal.PilotFrontier
open Motif Weighted
noncomputable section

lemma emptyCeiling (p e : ℕ → ℝ) (s : ℕ) (H : ℝ) : Ceiling p e s 0 H := by
  intro j hj
  simp [Nat.eq_zero_of_le_zero hj, roll]

lemma advance {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i)
    (e4 : ∀ i, (p i)^2 ≤ 4*e i) {s m : ℕ} {L : List Block}
    (span : Span p e s L m) (o : ordered L) {C D r : ℝ} (f : funded L (C+D))
    (cert : tests p e s (m+1) C) (rp : 1 ≤ r) (big : 128*r^2 ≤ D)
    (jump : 0 < m → p (s+m) ≤ r*p (s+m-1)) (B : Block)
    (seg : Segment p e (s+m) 1 B) (fee : B.tree.fee ≤ D) :
    ∃ R, ordered R ∧ funded R (C+D) ∧ word R = word L ++ B.tree.word ∧ Span p e s R (m+1) := by
  have below (A : Block) (_ : A ∈ L) := emptyCeiling p e (s+m) A.tree.height
  have ready := span.room pp ep e4 o below (by simpa using cert) rp big (by
    intro j hj eq
    simp only [Nat.add_zero] at eq
    subst j
    exact jump (by omega))
  have cm : B.tree.mass = p (s+m) := by simpa [roll] using seg.mass
  have bounds := span.strip pp ep o below (by simpa using cert)
  exact insertSpan (fun i => (pp i).le) span B seg o f
    (by simpa [roll,cm] using ready) (by linarith only [bounds.2,fee])

lemma height_mass (B : Block) : B.tree.height * B.tree.mass = B.tree.energy := by
  rw [B.attained, div_mul_cancel₀ _ B.mass_pos.ne']

lemma Span.floor {p e : ℕ → ℝ} {s m : ℕ} {L : List Block} (span : Span p e s L m)
    {H : ℝ} (lower : ∀ A ∈ L, H ≤ A.tree.height) :
    H * roll p s m ≤ roll e s m := by
  induction span with
  | empty => simp [roll]
  | @add L m k A before seg ih =>
    rw [roll_add,roll_add,mul_add,←seg.mass,←seg.energy,←height_mass A]
    exact add_le_add (ih fun B h => lower B (List.mem_cons_of_mem _ h))
      (mul_le_mul_of_nonneg_right (lower A (by simp)) A.mass_pos.le)

lemma Span.flat {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i) {s m : ℕ} {L : List Block}
    (span : Span p e s L m) (o : ordered L) {H : ℝ}
    (line : Ceiling p e s m H) (exactHeight : H * roll p s m = roll e s m) :
    ∀ A ∈ L, A.tree.height = H := by
  induction span with
  | empty => simp
  | @add L m k A before seg ih =>
    have base := before.floor (H:=A.tree.height) (fun B h => o.2 B h)
    have ceil := line m (by omega)
    rw [roll_add,roll_add,mul_add,←seg.mass,←seg.energy,←height_mass A] at exactHeight
    have ah : A.tree.height = H := by
      apply le_antisymm
      · by_contra! flip
        have mass0 : 0 ≤ roll p s m := Finset.sum_nonneg fun _ _ => (pp _).le
        linarith only [base, exactHeight, mul_le_mul_of_nonneg_right flip.le mass0,
          mul_lt_mul_of_pos_right flip A.mass_pos]
      · by_contra! flip
        linarith only [ceil, exactHeight, mul_lt_mul_of_pos_right flip A.mass_pos]
    rw [ah] at exactHeight
    intro X hX
    rcases List.mem_cons.mp hX with rfl | h
    · exact ah
    · exact ih o.1 (fun i hi => line i (by omega)) (by linarith only [exactHeight]) X h

lemma fuse {p e : ℕ → ℝ} (pp : ∀ i, 0 ≤ p i) {s m : ℕ} {L : List Block}
    (span : Span p e s L m) {k : ℕ} (B : Block) (seg : Segment p e (s+m) k B)
    (same : ∀ A ∈ L, A.tree.height = B.tree.height) {U : ℝ} (f : funded L U)
    (cost : rent L + B.tree.fee ≤ U) (reserve : rent L + B.rent ≤ U) :
    ∃ G : Block, G.tree.word = word L ++ B.tree.word ∧ G.tree.fee ≤ U ∧
      Segment p e s (m+k) G := by
  induction span generalizing B k with
  | empty =>
    exact ⟨B, rfl, by simpa only [rent, zero_add] using cost, by simpa using seg⟩
  | @add L m i A before sa ih =>
    have eq := same A (by simp)
    let G := glue A B eq.le
    have gm : G.tree.mass = A.tree.mass + B.tree.mass := rfl
    have ge : G.tree.energy = A.tree.energy + B.tree.energy := rfl
    have gh : G.tree.height = B.tree.height := by
      rw [G.attained,div_eq_iff G.mass_pos.ne',gm,ge,mul_add,←eq, height_mass A,eq,height_mass B]
    have gr : G.rent = A.rent + B.rent := by
      rw [G.width,A.width,B.width,gm,gh,eq,add_div]
    have spaceA : rent L+(A.tree.mass+B.tree.mass)/A.tree.height ≤ U := by
      change rent L + A.rent + B.rent ≤ U at reserve
      rw [A.width,B.width,←eq] at reserve
      simpa only [add_div,add_assoc] using reserve
    have fundedG := glue_funded A B eq.le f.2 cost spaceA
    obtain ⟨R,hw,hf,hs⟩ := ih G
      (sa.join pp (by simpa only [Nat.add_assoc] using seg) eq.le)
      (fun X h => (same X (List.mem_cons_of_mem _ h)).trans gh.symm) f.1 fundedG
      (by rw [gr,←add_assoc]; exact reserve)
    exact ⟨R, hw.trans (List.append_assoc ..).symm, hf, by simpa only [Nat.add_assoc] using hs⟩

lemma sealBlock {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i)
    {s m : ℕ} {L : List Block} (span : Span p e s L m) (more : 0 < m)
    (o : ordered L) {C U H : ℝ} (cert : tests p e s (m+1) C) (cu : C ≤ U)
    (f : funded L U) (line : Ceiling p e s m H) (eq : H * roll p s m = roll e s m) :
    ∃ B : Block, B.tree.word = word L ∧ B.tree.fee ≤ U ∧ Segment p e s m B := by
  have allEq := span.flat pp o line eq
  have reserve := (span.strip pp ep o (fun A _ => emptyCeiling p e (s+m) A.tree.height)
    (by simpa using cert)).2
  cases span with
  | empty => omega
  | @add L m k B before seg =>
    exact fuse (fun i => (pp i).le) before B seg
      (fun X h => (allEq X (List.mem_cons_of_mem _ h)).trans (allEq B (by simp)).symm)
      f.1 f.2 (by change 0 ≤ C - (rent L + B.rent) at reserve; linarith only [cu,reserve])

end
end LogisticRenewal.PilotFrontier

namespace LogisticRenewal.PilotFrontier
open Motif Weighted
noncomputable section

lemma pooledRent (A B : Block) (h : A.tree.height ≤ B.tree.height) :
    (glue A B h).rent ≤ A.rent + B.rent := by
  change (A.tree.mass+B.tree.mass)^2/(A.tree.energy+B.tree.energy) ≤
    A.tree.mass^2/A.tree.energy + B.tree.mass^2/B.tree.energy
  rw [div_add_div _ _ A.energy_pos.ne' B.energy_pos.ne', div_le_div_iff₀ (add_pos A.energy_pos B.energy_pos) (mul_pos A.energy_pos B.energy_pos)]
  nlinarith only [sq_nonneg (A.tree.mass*B.tree.energy-B.tree.mass*A.tree.energy)]

def firstMerged (A : Block) (R T : List Block) : Prop :=
  (∃ M, T=[M] ∧ A.tree.height ≤ M.tree.height) ∨ (∃ X ∈ R, ∃ K, T=X::K)

lemma Span.singleMass {p e : ℕ → ℝ} {s m : ℕ} {B : Block}
    (span : Span p e s [B] m) : B.tree.mass = roll p s m := by
  cases span with
  | add before seg =>
    cases before
    simpa using seg.mass

lemma prepend {p e : ℕ → ℝ} (pp : ∀ i, 0 ≤ p i) {s k m : ℕ} (A : Block)
    (sa : Segment p e s k A) {R : List Block} (right : Span p e (s+k) R m)
    (o : ordered R) {U : ℝ} (fa : A.tree.fee ≤ U) (f : funded R (U-A.rent))
    (room : roll p s (k+m) ≤ U*A.tree.height) :
    ∃ T, ordered T ∧ funded T U ∧ word T = A.tree.word ++ word R ∧
      Span p e s T (k+m) ∧ rent T ≤ A.rent+rent R ∧ firstMerged A R T := by
  induction right with
  | empty =>
    refine ⟨[A], ⟨trivial, by simp⟩, ⟨trivial, by simpa [rent] using fa⟩,
      by simp [word], ?_, by simp [rent], Or.inl ⟨A,rfl,le_rfl⟩⟩
    simpa using (Span.add (s:=s) (m:=0) .empty (by simpa using sa) : Span p e s [A] (0+k))
  | @add R m l B before sb ih =>
    obtain ⟨T,ot,ft,wt,st,rentT,shape⟩ := ih o.1 f.1
      ((roll_mono p pp s (by omega : k+m ≤ k+(m+l))).trans room)
    have sb' : Segment p e (s+(k+m)) l B := by simpa only [Nat.add_assoc] using sb
    have cap : rent T+B.tree.fee ≤ U := by linarith only [rentT,f.2]
    have append (smaller : ∀ X ∈ T, B.tree.height ≤ X.tree.height) :
        ∃ T', ordered T' ∧ funded T' U ∧ word T' = A.tree.word ++ word (B::R) ∧
          Span p e s T' (k+(m+l)) ∧ rent T' ≤ A.rent+rent (B::R) ∧ firstMerged A (B::R) T' := by
      refine ⟨B::T, ⟨ot,smaller⟩, ⟨ft,cap⟩, by simp [word,wt,List.append_assoc],
        by simpa only [Nat.add_assoc] using Span.add st sb', ?_, Or.inr ⟨B,by simp,T,rfl⟩⟩
      change rent T+B.rent ≤ A.rent+(rent R+B.rent)
      linarith only [rentT]
    rcases shape with ⟨M,rfl,hi⟩ | ⟨X,hX,K,rfl⟩
    · by_cases h : M.tree.height ≤ B.tree.height
      · let G := glue M B h
        have total : M.tree.mass+B.tree.mass = roll p s (k+(m+l)) := by
          rw [st.singleMass,sb'.mass,←roll_add,Nat.add_assoc]
        have enough : 0+(M.tree.mass+B.tree.mass)/M.tree.height ≤ U := by
          rw [zero_add,div_le_iff₀ M.height_pos,total]
          exact room.trans (mul_le_mul_of_nonneg_left hi ((zero_le_one.trans A.one).trans fa))
        have cg := glue_funded M B h ft.2 cap enough
        have ms : Segment p e s (k+m) M := by
          generalize index : k+m = t at st ⊢
          cases st with
          | add head seg => cases head; simpa using seg
        have gs := ms.join pp sb' h
        have newRent := pooledRent M B h
        refine ⟨[G], ⟨trivial,by simp⟩, ⟨trivial,cg⟩, ?_, ?_, ?_,
          Or.inl ⟨G,rfl,hi.trans (le_max_left ..)⟩⟩
        · change []++(M.tree.word++B.tree.word) = A.tree.word ++ (word R++B.tree.word)
          have wm : M.tree.word = A.tree.word ++ word R := by simpa [word] using wt
          simp [wm,List.append_assoc]
        · have base : Span p e s [G] (0+(k+m+l)) := Span.add .empty (by simpa using gs)
          simpa only [Nat.zero_add,Nat.add_assoc] using base
        · simp only [rent,zero_add] at rentT ⊢
          dsimp only [G]
          linarith only [newRent,rentT]
      · exact append (by intro X hx; simp only [List.mem_singleton] at hx; subst X; exact le_of_not_ge h)
    · apply append
      intro Z hz
      have bx := o.2 X hX
      rcases List.mem_cons.mp hz with rfl | tail
      · exact bx
      · exact bx.trans (ot.2 Z tail)

end
end LogisticRenewal.PilotFrontier

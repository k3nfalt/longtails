import LongTails.Proofs.SeparableLogisticIsotonic.FundedInterval
import LongTails.Proofs.SeparableLogisticIsotonic.PrefixRestoration

namespace LogisticRenewal.PilotFrontier.Frozen
open Motif Weighted
noncomputable section

def pushAux : List Block → Block → List Block × Block
  | [],B => ([],B)
  | A::L,B => if h : A.tree.height < B.tree.height then pushAux L (glue A B h.le) else (A::L,B)

def index (L : List Block) (B : Block) := (pushAux L B).2::(pushAux L B).1

lemma glueRange (A B : Block) (h : A.tree.height ≤ B.tree.height) :
    A.tree.height ≤ (glue A B h).tree.height ∧ (glue A B h).tree.height ≤ B.tree.height := by
  refine ⟨le_max_left ..,?_⟩
  rw [(glue A B h).attained,div_le_iff₀ (glue A B h).mass_pos]
  change A.tree.energy+B.tree.energy ≤ B.tree.height*(A.tree.mass+B.tree.mass)
  have id (X : Block) : X.tree.height*X.tree.mass=X.tree.energy := by
    rw [X.attained,div_mul_cancel₀ _ X.mass_pos.ne']
  nlinarith only [id A,id B,mul_le_mul_of_nonneg_right h A.mass_pos.le]

lemma pushStructure (L : List Block) (B : Block) (order : ordered L) :
    ordered (index L B) ∧ (pushAux L B).2.tree.height ≤ B.tree.height ∧
    ∃ gone, L=gone++(pushAux L B).1 ∧
      (∀ A ∈ gone, A.tree.height ≤ (pushAux L B).2.tree.height) ∧
      (pushAux L B).2.tree.mass = B.tree.mass + (gone.map (fun X=>X.tree.mass)).sum ∧
      (pushAux L B).2.tree.energy = B.tree.energy + (gone.map (fun X=>X.tree.energy)).sum := by
  induction L generalizing B with
  | nil => exact ⟨⟨trivial,by simp [pushAux]⟩,le_rfl,[],rfl,by simp,by simp [pushAux],by simp [pushAux]⟩
  | cons A L ih =>
    by_cases h : A.tree.height < B.tree.height
    · let G := glue A B h.le
      obtain ⟨o,b,gone,eq,above,M,E⟩ := ih G order.1
      have rs : pushAux (A::L) B=pushAux L G := by simp [pushAux,h,G]
      change ordered ((pushAux (A::L) B).2::(pushAux (A::L) B).1) ∧ _
      rw [rs]
      have stays : A.tree.height ≤ (pushAux L G).2.tree.height := by
        by_cases nil : gone=[]
        · rw [nil] at M E
          simp only [List.map_nil,List.sum_nil,add_zero] at M E
          rw [(pushAux L G).2.attained,M,E,←G.attained]
          exact (glueRange A B _).1
        · obtain ⟨X,hX⟩ := List.exists_mem_of_ne_nil gone nil
          exact (order.2 X (eq ▸ List.mem_append_left _ hX)).trans (above X hX)
      refine ⟨o,b.trans (glueRange A B _).2,A::gone,congrArg (List.cons A) eq,?_,?_,?_⟩
      · intro X hX;rcases List.mem_cons.mp hX with rfl|other;exact stays;exact above X other
      · simp only [List.map_cons,List.sum_cons];rw [M]
        change (A.tree.mass+B.tree.mass)+_=B.tree.mass+(A.tree.mass+_);ac_rfl
      · simp only [List.map_cons,List.sum_cons];rw [E]
        change (A.tree.energy+B.tree.energy)+_=B.tree.energy+(A.tree.energy+_);ac_rfl
    · have rs : pushAux (A::L) B=(A::L,B) := by simp [pushAux,h]
      have o : ordered (B::A::L) := by
        refine ⟨order,?_⟩;intro X hx
        rcases List.mem_cons.mp hx with rfl|far
        · exact le_of_not_gt h
        · exact (le_of_not_gt h).trans (order.2 X far)
      refine ⟨by simpa [index,rs] using o,by simp [rs],[],by simp [rs],by simp,by simp [rs],by simp [rs]⟩

lemma pushSpan {p e : ℕ → ℝ} (pp : ∀ i, 0 ≤ p i) {s k : ℕ} {L : List Block}
    (old : Span p e s L k) {n : ℕ} (B : Block) (next : Segment p e (s+k) n B) :
    Span p e s (index L B) (k+n) := by
  induction old generalizing n B with
  | empty => simpa [index,pushAux] using (Span.add (Span.empty (s:=s)) next)
  | @add L m k A before seg ih =>
    by_cases h : A.tree.height < B.tree.height
    · have more := seg.join pp (by simpa [Nat.add_assoc] using next) h.le
      simpa [index,pushAux,h,Nat.add_assoc] using ih (glue A B h.le) more
    · simpa [index,pushAux,h] using (Span.add (.add before seg) next)


end
end LogisticRenewal.PilotFrontier.Frozen

namespace LogisticRenewal.PilotFrontier.Frozen
open Motif Weighted
noncomputable section

lemma exterior (L ext : List Block) (B : Block)
    (guard : ∀ A ∈ ext, (pushAux L B).2.tree.height ≤ A.tree.height) :
    pushAux (L++ext) B = ((pushAux L B).1++ext,(pushAux L B).2) := by
  induction L generalizing B with
  | nil =>
    cases ext with
    | nil => rfl
    | cons A ext =>
      have no : ¬ A.tree.height < B.tree.height := not_lt.mpr (guard A (List.mem_cons_self ..))
      simp [pushAux,no]
  | cons A L ih =>
    by_cases rise : A.tree.height < B.tree.height
    · simpa only [List.cons_append,pushAux,dite_eq_left rise] using
        ih (glue A B rise.le) (by simpa only [pushAux,dite_eq_left rise] using guard)
    · simp only [List.cons_append,pushAux,dite_eq_right rise]

def unitBlock (x : ℝ) (xp : 0 < x) := lastBlock x 1 xp zero_lt_one le_rfl

lemma unitHeight {x : ℝ} (xp : 0 < x) : (unitBlock x xp).tree.height=x := by
  rw [(unitBlock x xp).attained]
  simp [unitBlock,lastBlock,Recipe.energy,Recipe.mass,pow_two,xp.ne']

lemma unitSegment (a : ℕ → ℝ) (pos : ∀i,0<a i) (s : ℕ) :
    Segment a (fun i=>a i^2) s 1 (unitBlock (a s) (pos s)) := by
  refine ⟨by decide,by simp [roll,unitBlock,lastBlock,Recipe.mass],
    by simp [roll,unitBlock,lastBlock,Recipe.energy],?_⟩
  intro j hj
  interval_cases j <;> simp [roll,unitHeight,pow_two]

def stream (a : ℕ → ℝ) (pos : ∀i,0<a i) (s : ℕ) (ext : List Block) : ℕ → List Block
  | 0 => ext
  | n+1 => index (stream a pos s ext n) (unitBlock (a (s+n)) (pos _))

lemma streamSpan (a : ℕ → ℝ) (pos : ∀i,0<a i) (s n : ℕ) :
    Span a (fun i=>a i^2) s (stream a pos s [] n) n ∧ ordered (stream a pos s [] n) := by
  induction n with
  | zero => exact ⟨.empty,trivial⟩
  | succ n ih =>
    exact ⟨pushSpan (fun i=>(pos i).le) ih.1 _ (unitSegment a pos _),
      (pushStructure _ _ ih.2).1⟩

lemma streamRent (a : ℕ → ℝ) (pos : ∀i,0<a i) {s n : ℕ} {C : ℝ}
    (cert : tests a (fun i=>a i^2) s (n+1) C) :
    rent (stream a pos s [] n) ≤ C := by
  obtain ⟨labels,ordering⟩ := streamSpan a pos s n
  obtain ⟨_,room⟩ := labels.strip pos (fun i=>sq_pos_of_pos (pos i)) ordering (t:=0)
    (fun B _=>by
      intro i hi
      obtain rfl : i=0 := Nat.eq_zero_of_le_zero hi
      simp [roll]) (by simpa using cert)
  linarith only [room]

lemma streamExterior (a : ℕ → ℝ) (pos : ∀i,0<a i) (s : ℕ) (ext : List Block)
    {H : ℝ} (floor : ∀ B ∈ ext, H ≤ B.tree.height) (n : ℕ)
    (caps : Ceiling a (fun i=>a i^2) s n H) :
    stream a pos s ext n=stream a pos s [] n++ext := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := ih (fun i hi => caps i (by omega))
    let B := unitBlock (a (s+n)) (pos _)
    let L := stream a pos s [] n
    obtain ⟨S,O⟩ := streamSpan a pos s (n+1)
    have peak := S.upper pos O caps (pushAux L B).2 (List.mem_cons_self ..)
    change index (stream a pos s ext n) B = index L B ++ ext
    rw [old]
    have separated := exterior L ext B (fun X hX=>peak.trans (floor X hX))
    change (pushAux (L++ext) B).2::(pushAux (L++ext) B).1 = _
    rw [separated];rfl

end
end LogisticRenewal.PilotFrontier.Frozen

namespace LogisticRenewal.PilotFrontier.Frozen
open Motif Weighted
noncomputable section

lemma streamAppend (a : ℕ → ℝ) (pos : ∀i,0<a i) (s k n : ℕ) (L : List Block) :
    stream a pos s L (k+n)=stream a pos (s+k) (stream a pos s L k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change index (stream a pos s L (k+n)) (unitBlock (a (s+(k+n))) _) =
      index (stream a pos (s+k) (stream a pos s L k) n) (unitBlock (a (s+k+n)) _)
    simp only [ih,Nat.add_assoc]

lemma rentAppend (L E : List Block) : rent (L++E)=rent E+rent L := by
  induction L with
  | nil => simp [rent]
  | cons B L ih => simp only [List.cons_append,rent,ih];ring

lemma flatRent {p e : ℕ → ℝ} {s n : ℕ} {L : List Block} (trace : Span p e s L n)
    {H : ℝ} (eqn : ∀ B ∈ L, B.tree.height=H) :
    rent L = roll p s n/H := by
  induction trace with
  | empty => simp [roll,rent]
  | @add L m k A prev seg ih =>
    rw [rent,ih (fun B h=>eqn B (List.mem_cons_of_mem _ h)),roll_add,add_div,A.width,seg.mass,
      eqn A (List.mem_cons_self ..)]

def stateHeight (a : ℕ → ℝ) (pos : ∀i,0<a i) (j : ℕ) : ℝ :=
  (pushAux (stream a pos 0 [] j) (unitBlock (a j) (pos j))).2.tree.height

lemma stateBounds (a : ℕ → ℝ) (pos : ∀i,0<a i) (j : ℕ) :
    0 < stateHeight a pos j ∧ stateHeight a pos j ≤ a j :=
  ⟨Block.height_pos _,(pushStructure _ _ (streamSpan a pos 0 j).2).2.1.trans (unitHeight (pos j)).le⟩

structure Scope (a : ℕ → ℝ) (pos : ∀i,0<a i) (s n : ℕ) (q C : ℝ) : Prop where
  booked : rent (stream a pos 0 [] s)=C-q
  guards : ∀ B ∈ stream a pos 0 [] s, ∀ j<n,
    roll (fun i=>a i^2) s j ≤ B.tree.height*roll a s j

lemma wholeScope (a : ℕ → ℝ) (pos : ∀i,0<a i) (n : ℕ) (C : ℝ) :
    Scope a pos 0 n C C := ⟨by simp [stream,rent],by simp [stream]⟩

lemma Scope.shorten {a : ℕ → ℝ} {pos : ∀i,0<a i} {s n j : ℕ} {q C : ℝ}
    (source : Scope a pos s n q C) (short : j ≤ n) : Scope a pos s j q C :=
  ⟨source.booked,fun B h k le=>source.guards B h k (le.trans_le short)⟩

lemma Scope.prefix {a : ℕ → ℝ} {pos : ∀i,0<a i} {s n j : ℕ} {q C : ℝ}
    (source : Scope a pos s n q C) (short : j < n) :
    stream a pos 0 [] (s+j)=stream a pos s [] j++stream a pos 0 [] s := by
  rw [streamAppend,Nat.zero_add]
  by_cases zero : j=0
  · subst j;rfl
  obtain ⟨k,kp,kj,hp,holds,_⟩ := first_pool a (fun i=>a i^2) pos (fun i=>sq_pos_of_pos (pos i)) s
    (Nat.pos_of_ne_zero zero)
  apply streamExterior _ _ _ _ (H:=height a (fun i=>a i^2) s k) _ j holds
  intro B hb
  rw [height,div_le_iff₀ (roll_pos a pos s kp)]
  exact source.guards B hb k (kj.trans_lt short)

lemma Scope.right {a : ℕ → ℝ} {pos : ∀i,0<a i} {s k l : ℕ} {q C : ℝ}
    (source : Scope a pos s (k+l) q C) (kp : 0 < k) (lp : 0 < l)
    (line : Ceiling a (fun i=>a i^2) s k (height a (fun i=>a i^2) s k))
    (tail : ∀ j<l, roll (fun i=>a i^2) (s+k) j ≤ height a (fun i=>a i^2) s k*roll a (s+k) j) :
    Scope a pos (s+k) l (q-(roll a s k)^2/roll (fun i=>a i^2) s k) C := by
  let h := height a (fun i=>a i^2) s k
  have sp := roll_pos a pos s kp
  have ep := roll_pos (fun i=>a i^2) (fun i=>sq_pos_of_pos (pos i)) s kp
  have hp : 0 < h := div_pos ep sp
  obtain ⟨history,order⟩ := streamSpan a pos s k
  have paid : h*roll a s k=roll (fun i=>a i^2) s k := div_mul_cancel₀ _ sp.ne'
  have same := history.flat pos order line paid
  have cost := flatRent history same
  have sum := source.prefix (by omega : k<k+l)
  change stream a pos 0 [] (s+k)=_ at sum
  constructor
  · rw [sum,rentAppend,source.booked,cost]
    dsimp [h,height];field_simp;ring
  · intro B hb j jl
    rw [sum] at hb
    rcases List.mem_append.mp hb with inner|outer
    · rw [same B inner];exact tail j jl
    · have cmp : h ≤ B.tree.height := (div_le_iff₀ sp).mpr (source.guards B outer k (by omega))
      exact (tail j jl).trans (mul_le_mul_of_nonneg_right cmp
        (Finset.sum_nonneg (fun i _=>(pos _).le)))

end
end LogisticRenewal.PilotFrontier.Frozen

namespace LogisticRenewal.PilotFrontier.Frozen
open Motif Weighted
noncomputable section

lemma joinExterior (L ext : List Block) (B : Block) (absorbs : (pushAux L B).1=[]) :
    pushAux (L++ext) B=pushAux ext (pushAux L B).2 := by
  induction L generalizing B with
  | nil => rfl
  | cons A L ih =>
    by_cases h : A.tree.height < B.tree.height
    · simpa only [List.cons_append,pushAux,dite_eq_left h] using
        ih (glue A B h.le) (by simpa only [pushAux,dite_eq_left h] using absorbs)
    · simp only [pushAux,dite_eq_right h] at absorbs;simp at absorbs

lemma totalsBelow (L : List Block) {H : ℝ} (floor : ∀ A∈L, A.tree.height≤H) :
    blockEnergy L ≤ H*blockMass L := by
  induction L with
  | nil => simp [blockEnergy,blockMass]
  | cons A L ih =>
    have a := (div_le_iff₀ A.mass_pos).mp (A.attained ▸ floor A (List.mem_cons_self ..))
    have tail := ih (fun B h=>floor B (List.mem_cons_of_mem _ h))
    simp only [blockEnergy,blockMass,List.map_cons,List.sum_cons,mul_add] at *
    exact add_le_add a tail

lemma sealsLocal (a : ℕ → ℝ) (pos : ∀i,0<a i) (s m : ℕ) {H : ℝ}
    (ceiling : Ceiling a (fun i=>a i^2) s m H)
    (jump : H*roll a s (m+1) < roll (fun i=>a i^2) s (m+1)) :
    let z := pushAux (stream a pos s [] m) (unitBlock (a (s+m)) (pos _))
    z.1=[] ∧ z.2.tree.mass=roll a s (m+1) ∧ z.2.tree.energy=roll (fun i=>a i^2) s (m+1) := by
  intro z
  let L := stream a pos s [] m
  let B := unitBlock (a (s+m)) (pos _)
  obtain ⟨old,ord⟩ := streamSpan a pos s m
  obtain ⟨span,order⟩ := streamSpan a pos s (m+1)
  have orig := old.upper pos ord ceiling
  obtain ⟨_,_,gone,cut,_,_,_⟩ := pushStructure L B ord
  have totals := span.totals
  change blockMass (z.2::z.1)=_ ∧ blockEnergy (z.2::z.1)=_ at totals
  have clear : z.1=[] := by
    by_contra ne
    obtain ⟨A,hA⟩ := List.exists_mem_of_ne_nil z.1 ne
    have oldH (X : Block) (hx : X∈z.1) : X.tree.height≤H :=
      orig X (show X ∈ L by rw [cut];exact List.mem_append_right gone hx)
    have all (X : Block) (hx : X∈z.2::z.1) : X.tree.height≤H := by
      rcases List.mem_cons.mp hx with rfl|o
      · exact (order.2 A hA).trans (oldH A hA)
      · exact oldH X o
    have bad := totalsBelow _ all
    rw [totals.1,totals.2] at bad
    exact jump.not_ge bad
  rw [clear] at totals
  exact ⟨clear,by simpa [blockMass] using totals.1,by simpa [blockEnergy] using totals.2⟩

lemma hardLift {S E a q D H : ℝ} (sp : 0 < S) (ap : 0 < a) (hp : 0 < H)
    (budget : S^2 ≤ (q-D)*E) (en : 0 ≤ E) (pressure : q*H ≤ S+2*a)
    (ahead : D*H ≤ 2*a) (large : 16 ≤ D) :
    H*(S+a) < E+a^2 := by
  have high : 8*H ≤ a := by
    nlinarith only [ahead,mul_le_mul_of_nonneg_right large hp.le]
  by_cases tight : H*S≤E
  · nlinarith only [tight,mul_le_mul_of_nonneg_right high ap.le,mul_pos hp ap]
  have total : H*S^2 ≤ (S+2*a)*E := by
    nlinarith only [mul_le_mul_of_nonneg_left budget hp.le,
      mul_le_mul_of_nonneg_right pressure en,mul_nonneg
        (mul_nonneg (by linarith only [large] : 0≤D) hp.le) en]
  have deficit : H*S-E ≤ 2*a*H := by
    apply le_of_mul_le_mul_right (a:=S) _ sp
    nlinarith only [total,mul_le_mul_of_nonneg_left (le_of_not_ge tight) ap.le]
  nlinarith only [deficit,mul_le_mul_of_nonneg_right high ap.le,mul_pos hp ap]

end
end LogisticRenewal.PilotFrontier.Frozen

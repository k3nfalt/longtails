import LongTails.Proofs.SeparableLogisticIsotonic.TerminalReconstruction
import LongTails.Proofs.SeparableLogisticIsotonic.PilotSignedCutoff

namespace LogisticRenewal.MixedPilot
noncomputable section
open PilotFrontier

def rentCap (S E R : ℝ) : Prop := ∀ t : ℝ, 2*t*S-t^2*E ≤ R

lemma emptyRent : rentCap 0 0 0 := fun _ => by ring_nf;exact le_rfl

lemma moreRent {S E R : ℝ} (B : Block) (bank : rentCap S E R) :
    rentCap (S+B.tree.mass) (E+B.tree.energy) (R+B.rent) := by
  intro t
  have paid : 2*t*B.tree.mass-t^2*B.tree.energy ≤ B.rent := by
    rw [Block.rent,le_div_iff₀ B.energy_pos]
    nlinarith only [sq_nonneg (B.tree.mass-t*B.tree.energy)]
  linarith only [bank t,paid]

lemma angleAfterRamp {S E R b V y h : ℝ} (sn : 0 ≤ S) (en : 0 ≤ E)
    (bp : 0 < b) (hp : 0 < h) (step : y ≤ 2*b) (work : b^2 ≤ 3*V)
    (bank : rentCap S E R) (ceiling : E+V ≤ h*(S+b)) :
    (S+b+y)/h ≤ R+12 := by
  have vp : 0 < V := by nlinarith only [work,sq_pos_of_pos bp]
  have ep := add_pos_of_nonneg_of_pos en vp
  let t := (S+2*b)/(E+V)
  have eq : t*(E+V) = S+2*b := div_mul_cancel₀ _ ep.ne'
  have pilot : 4*t*b-t^2*V ≤ 12 := by
    nlinarith only [sq_nonneg (t*b-6),mul_le_mul_of_nonneg_left work (sq_nonneg t)]
  have total : (S+2*b)^2 ≤ (R+12)*(E+V) := by
    have both : 2*t*(S+2*b)-t^2*(E+V) ≤ R+12 := by
      linarith only [bank t,pilot]
    have multiplied := mul_le_mul_of_nonneg_right both ep.le
    nlinarith only [multiplied,congrArg (fun z:ℝ => z^2) eq,
      congrArg (fun z:ℝ => z*(S+2*b)) eq]
  have approved := bank 0
  have price : 0 ≤ R+12 := by linarith
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_right (a:=S+b) _ (add_pos_of_nonneg_of_pos sn bp)
  nlinarith only [total,mul_le_mul_of_nonneg_left ceiling price,
    mul_le_mul_of_nonneg_right step (add_pos_of_nonneg_of_pos sn bp).le,sq_nonneg b]

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section
open PilotFrontier Weighted

structure FundedRamp (b V q U top : ℝ) where
  tail : List Block
  node : Block
  S : ℝ
  E : ℝ
  R : ℝ
  sn : 0 ≤ S
  en : 0 ≤ E
  bank : rentCap S E R
  raw : node.tree.mass = S+b
  work : node.tree.energy = E+V
  charge : rent tail+R ≤ q
  ordered : PilotFrontier.ordered (node::tail)
  funded : PilotFrontier.funded (node::tail) U
  height : node.tree.height ≤ top

lemma poolRamp (L : List Block) (B : Block) {S E R b V y q U top : ℝ}
    (bp : 0 < b) (dy : y ≤ 2*b) (density : b^2 ≤ 3*V)
    (sn : 0 ≤ S) (en : 0 ≤ E) (bank : rentCap S E R)
    (rawB : B.tree.mass = S+(b+y)) (energyB : B.tree.energy = E+(V+y^2))
    (angle : ∀ A ∈ L, E+V ≤ A.tree.height*(S+b))
    (order : ordered L) (history : funded L U) (cost : rent L+R ≤ q)
    (issued : rent L+B.tree.fee ≤ U) (free : q+12 ≤ U) (cap : B.tree.height ≤ top) :
    ∃ C : FundedRamp (b+y) (V+y^2) q U top,
      word (C.node::C.tail) = word L++B.tree.word ∧ C.tail.Sublist L := by
  induction L generalizing B S E R with
  | nil =>
    exact ⟨⟨[],B,S,E,R,sn,en,bank,rawB,energyB,cost,⟨trivial,by simp⟩,⟨trivial,issued⟩,cap⟩,rfl,List.Sublist.refl _⟩
  | cons A L ih =>
    by_cases meet : A.tree.height ≤ B.tree.height
    · let G := glue A B meet
      have eqA : A.tree.height*A.tree.mass = A.tree.energy := by
        rw [A.attained,div_mul_cancel₀ _ A.mass_pos.ne']
      have eqB : B.tree.height*B.tree.mass = B.tree.energy := by
        rw [B.attained,div_mul_cancel₀ _ B.mass_pos.ne']
      have gm : G.tree.mass = A.tree.mass+B.tree.mass := rfl
      have ge : G.tree.energy = A.tree.energy+B.tree.energy := rfl
      have gcap : G.tree.height ≤ B.tree.height := by
        rw [G.attained,div_le_iff₀ G.mass_pos,gm,ge]
        nlinarith only [eqA,eqB,mul_le_mul_of_nonneg_right meet A.mass_pos.le]
      have anew := moreRent A bank
      have massNew : 0 ≤ S+A.tree.mass := add_nonneg sn A.mass_pos.le
      have enNew : 0 ≤ E+A.tree.energy := add_nonneg en A.energy_pos.le
      have payD : (S+A.tree.mass+b+y)/A.tree.height ≤ R+A.rent+12 := by
        apply angleAfterRamp massNew enNew bp A.height_pos dy density anew
        nlinarith only [eqA,angle A (List.mem_cons_self ..)]
      have cnew : rent L + (R+A.rent) ≤ q := by
        change rent L+A.rent+R ≤ q at cost
        linarith only [cost]
      have bill : rent L+G.tree.fee ≤ U := by
        apply glue_funded A B meet history.2 issued
        rw [rawB]
        have id : A.tree.mass+(S+(b+y))=S+A.tree.mass+b+y := by ring
        rw [id];linarith only [payD,cnew,free]
      have extended : ∀ X ∈ L, E+A.tree.energy+V ≤ X.tree.height*(S+A.tree.mass+b) := by
        intro X hx
        nlinarith only [angle X (List.mem_cons_of_mem _ hx),eqA,
          mul_le_mul_of_nonneg_right (order.2 X hx) A.mass_pos.le]
      obtain ⟨F,w,origin⟩ := ih G massNew enNew anew
        (show G.tree.mass=S+A.tree.mass+(b+y) by rw [gm,rawB];ring)
        (show G.tree.energy=E+A.tree.energy+(V+y^2) by rw [ge,energyB];ring)
        extended order.1 history.1 cnew bill (gcap.trans cap)
      refine ⟨F,?_,origin.cons A⟩
      rw [w]
      change word L++(A.tree.word++B.tree.word)=(word L++A.tree.word)++B.tree.word
      exact (List.append_assoc ..).symm
    · have orderedB : ordered (B::A::L) := by
        refine ⟨order,?_⟩
        intro X hx
        rcases List.mem_cons.mp hx with rfl|far
        · exact le_of_not_ge meet
        · exact (le_of_not_ge meet).trans (order.2 X far)
      exact ⟨⟨A::L,B,S,E,R,sn,en,bank,rawB,energyB,cost,orderedB,⟨history,issued⟩,cap⟩,rfl,List.Sublist.refl _⟩

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section
open PilotFrontier Weighted

lemma startRamp (L : List Block) {x q U : ℝ} (xp : 0 < x)
    (ceiling : ∀ A ∈ L, x ≤ A.tree.height)
    (ord : ordered L) (hf : funded L U) (cost : rent L ≤ q) (free : q+12 ≤ U) :
    ∃ F : FundedRamp x (x^2) q U x, word (F.node::F.tail) = word L++[(x,1)] ∧ F.tail.Sublist L := by
  let B := lastBlock x 1 xp zero_lt_one le_rfl
  have hm : B.tree.mass=x := by simp [B,lastBlock,Recipe.mass]
  have he : B.tree.energy=x^2 := by simp [B,lastBlock,Recipe.energy]
  have hh : B.tree.height=x := by rw [B.attained,hm,he];field_simp
  have fee : B.tree.fee=1 := by simp [B,lastBlock,Recipe.fee]
  have rank : ordered (B::L) := ⟨ord,by simpa only [hh] using ceiling⟩
  exact ⟨⟨L,B,0,0,0,le_rfl,le_rfl,emptyRent,by simpa using hm,by simpa using he,
    by simpa using cost,rank,⟨hf,by linarith only [fee,cost,free]⟩,hh.le⟩,
    by simp [PilotFrontier.word,B,lastBlock,Recipe.word],List.Sublist.refl _⟩

lemma stepRamp {b V q U top y : ℝ} (F : FundedRamp b V q U top) (bp : 0 < b)
    (yp : 0 < y) (dy : y ≤ 2*b) (density : b^2 ≤ 3*V)
    (asc : top ≤ y) (free : q+12 ≤ U) :
    ∃ G : FundedRamp (b+y) (V+y^2) q U y,
      word (G.node::G.tail) = word (F.node::F.tail)++[(y,1)] ∧ G.tail.Sublist F.tail := by
  let Z := F.node
  have eqn : Z.tree.height*(F.S+b)=F.E+V := by
    rw [←F.raw,←F.work,Z.attained,div_mul_cancel₀ _ Z.mass_pos.ne']
  have room := angleAfterRamp F.sn F.en bp Z.height_pos dy density F.bank eqn.ge
  have total : Z.tree.mass+y ≤ (U-rent F.tail)*Z.tree.height := by
    rw [F.raw]
    apply (div_le_iff₀ Z.height_pos).mp
    linarith only [room,F.charge,free]
  obtain ⟨B,w,m,e,c⟩ := lastWithRoom Z yp zero_lt_one (le_refl (1:ℝ))
    (show Z.tree.fee ≤ U-rent F.tail by linarith only [F.funded.2])
    (by simpa using F.height.trans asc) total
  have raised : B.tree.height ≤ y := by
    rw [B.attained,div_le_iff₀ B.mass_pos,m,e,mul_one]
    nlinarith only [mul_le_mul_of_nonneg_right (F.height.trans asc) Z.mass_pos.le,
      (show Z.tree.height*Z.tree.mass=Z.tree.energy by rw [Z.attained,div_mul_cancel₀ _ Z.mass_pos.ne'])]
  have roomA (A : Block) (inL : A ∈ F.tail) : F.E+V ≤ A.tree.height*(F.S+b) := by
    rw [←eqn]
    exact mul_le_mul_of_nonneg_right (F.ordered.2 A inL) (add_nonneg F.sn bp.le)
  obtain ⟨G,out,origin⟩ := poolRamp F.tail B bp dy density F.sn F.en F.bank
    (show B.tree.mass=F.S+(b+y) by rw [m,F.raw];ring)
    (show B.tree.energy=F.E+(V+y^2) by rw [e,F.work,mul_one];ring)
    roomA F.ordered.1 F.funded.1 F.charge (by linarith only [c]) free raised
  refine ⟨G,?_,origin⟩
  rw [out,w]
  exact (List.append_assoc ..).symm

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section
open PilotFrontier Weighted

lemma fundedDyad (L : List Block) {x q U : ℝ} (xp : 0 < x)
    (ceiling : ∀ A ∈ L, x ≤ A.tree.height) (ord : ordered L)
    (hf : funded L U) (cost : rent L ≤ q) (free : q+12 ≤ U) (t : ℕ) :
    ∃ F : FundedRamp (mass x (t+1)) (work x (t+1)) q U (raw x t),
      word (F.node::F.tail) = word L ++ Motif.word (raw x) (fun _ => 1) 0 (t+1) ∧ F.tail.Sublist L := by
  induction t with
  | zero =>
    have m : mass x (0+1)=x := by simp [mass,raw]
    have e : work x (0+1)=x^2 := by simp [work,raw]
    have h : raw x 0=x := by simp [raw]
    rw [m,e,h]
    simpa [Motif.word,raw] using startRamp L xp ceiling ord hf cost free
  | succ t ih =>
    obtain ⟨F,fw,source⟩ := ih
    have yp : 0 < raw x (t+1) := by unfold raw;positivity
    have top : raw x (t+1) = 2*raw x t := by simp [raw,pow_succ];ring
    have last : raw x t ≤ mass x (t+1) := Finset.single_le_sum
      (s:=Finset.range (t+1)) (f:=raw x) (fun i _ => by unfold raw;positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self t))
    have rn : 0 ≤ raw x t := by unfold raw;positivity
    obtain ⟨mp,den,_,_⟩ := prices xp (le_refl (t+1)) (Nat.zero_lt_succ t)
    obtain ⟨G,gw,part⟩ := stepRamp F mp yp (by linarith only [top,last]) den (by linarith only [top,rn]) free
    have md : mass x (t+1+1) = mass x (t+1) + raw x (t+1) := Finset.sum_range_succ ..
    have wr : work x (t+1+1) = work x (t+1) + (raw x (t+1))^2 := Finset.sum_range_succ ..
    rw [md,wr]
    refine ⟨G,?_,part.trans source⟩
    rw [gw,fw,Motif.word_add (raw x) (fun _ => 1) 0 (t+1) 1,List.append_assoc]
    simp [Motif.word]

end
end LogisticRenewal.MixedPilot

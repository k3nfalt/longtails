import LongTails.Proofs.SeparableLogisticIsotonic.PilotRampCash

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma retainPilot {S a q H P b m d K E W x V : ℝ} (sp : 0 < S) (ap : 0 < a)
    (qp : 0 < q) (hard : q*H ≤ S+2*a)
    (wide : 1048576*(S+a)^2 ≤ q*a^2)
    (pmin : 31*S ≤ 32*P) (pmax : P ≤ 2*S) (bn : 0 ≤ b) (bst : b ≤ S/32)
    (terminal : 3*a ≤ 4*m) (mtop : m ≤ 2*a) (dn : 0 ≤ d) (dsmall : d ≤ S/64)
    (kn : 0 ≤ K) (right : K ≤ S/2) (ep : 0 ≤ E) (et : E ≤ H*K)
    (low : a^2/2 ≤ W) (high : W ≤ m^2+a*S/16)
    (xp : 0 < x) (small : x ≤ S/32) (ramp : 16*(S+a)*(K+x) ≤ q*x^2)
    (taper : q*x^2 ≤ 16384*(S+a)*(K+x))
    (density : x^2 ≤ 3*V) (vsmall : V ≤ x^2) :
    let B := P+b+m-d
    let t := B-K-x
    0 < t ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧ ((t*D)^2 + (E+V) = W) ∧
      H*(K+x) < E+V ∧ (K+x)*B ≤ q*(E+V) ∧
      E+V ≤ (K+x)*(t*D^2) := by
  intro B t
  have kp : 0 < K+x := add_pos_of_nonneg_of_pos kn xp
  have mp : 0 < m := by linarith only [terminal,ap]
  have tt : m+S/4 ≤ t := by dsimp [t,B];linarith only [pmin,bn,right,small,dsmall,sp.le]
  have tp : 0 < t := by linarith only [tt,mp,sp]
  have ks : K+x ≤ S := by linarith only [right,small,sp.le]
  have Bcap : B ≤ 3*(S+a) := by dsimp only [B];linarith only [pmax,bst,mtop,dn,sp.le,ap.le]
  have Bpos : 0 < B := by dsimp [t] at tt;linarith only [tt,mp,kp,xp,sp.le]
  have v0 : 0 ≤ V := by linarith only [density,sq_nonneg x]
  have qE : q*E ≤ 2*(S+a)*(K+x) := by
    nlinarith only [mul_le_mul_of_nonneg_left et qp.le,
      mul_le_mul_of_nonneg_right hard kn,mul_nonneg sp.le kn,mul_nonneg (add_nonneg sp.le ap.le) xp.le]
  have full : q*(E+V) ≤ 16386*(S+a)*(K+x) := by
    nlinarith only [qE,taper,mul_le_mul_of_nonneg_left vsmall qp.le]
  have preE : 16*(E+V)*(S+a) ≤ (K+x)*a^2/2 := by
    apply le_of_mul_le_mul_left (a:=q) _ qp
    nlinarith only [mul_le_mul_of_nonneg_right full (add_nonneg sp.le ap.le),
      mul_le_mul_of_nonneg_left wide kp.le,mul_nonneg kp.le (sq_nonneg (S+a))]
  have lim : (E+V)*B < W*(K+x) := by
    nlinarith only [preE,mul_le_mul_of_nonneg_left Bcap (add_nonneg ep v0),
      mul_le_mul_of_nonneg_right low kp.le,mul_pos (sq_pos_of_pos ap) kp]
  have F : 0 < W-(E+V) := by
    have inside : K+x < B := by dsimp only [t] at tp;linarith only [tp]
    by_contra! no
    nlinarith only [lim,mul_le_mul_of_nonneg_right (show W ≤ E+V by linarith only [no]) kp.le,
      mul_le_mul_of_nonneg_left inside.le (add_nonneg ep v0)]
  have upper : W-(E+V) ≤ t^2 := by
    nlinarith only [high,ep,v0,pow_le_pow_left₀ (by positivity:0≤m+S/4) tt 2,
      mul_le_mul_of_nonneg_right terminal sp.le,sq_nonneg S,mul_nonneg ap.le sp.le]
  let D := Real.sqrt ((W-(E+V))/t^2)
  have ds : D^2 = (W-(E+V))/t^2 := Real.sq_sqrt (div_nonneg F.le (sq_nonneg t))
  have eqn : t^2*D^2 = W-(E+V) := by rw [ds,mul_div_cancel₀ _ (sq_pos_of_pos tp).ne']
  refine ⟨tp,D,Real.sqrt_pos.mpr (div_pos F (sq_pos_of_pos tp)),?_,?_,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ zero_le_one
    rw [ds,one_pow,div_le_iff₀ (sq_pos_of_pos tp)]
    simpa using upper
  · rw [mul_pow,eqn];ring
  · apply lt_of_mul_lt_mul_left (a:=q) _ qp.le
    nlinarith only [ramp,mul_le_mul_of_nonneg_left density qp.le,
      mul_le_mul_of_nonneg_right hard kp.le,mul_nonneg kp.le sp.le,mul_nonneg qp.le ep,mul_pos kp (add_pos sp ap)]
  · nlinarith only [mul_le_mul_of_nonneg_left Bcap kp.le,
      mul_le_mul_of_nonneg_left density qp.le,ramp,mul_nonneg qp.le ep,mul_nonneg kp.le (add_nonneg sp.le ap.le)]
  · apply le_of_mul_le_mul_right (a:=t) _ tp
    have e := congrArg (fun z:ℝ => z*(K+x)) eqn
    dsimp only [t] at lim ⊢ e
    nlinarith only [lim.le,e]

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section
open Weighted PilotFrontier

def firstMoment (w : List (ℝ × ℝ)) : ℝ := (w.map Prod.fst).sum
def secondMoment (w : List (ℝ × ℝ)) : ℝ := (w.map (fun u => (u.1*u.2)^2)).sum

lemma recipeTotals (X : Recipe) : firstMoment X.word=X.mass ∧ secondMoment X.word=X.energy := by
  induction X <;> simp_all [firstMoment,secondMoment,Recipe.word,Recipe.mass,Recipe.energy]

lemma listBelow (L : List Block) {h : ℝ} (below : ∀ A ∈ L, A.tree.height ≤ h) :
    secondMoment (word L) ≤ h*firstMoment (word L) := by
  induction L with
  | nil => simp [word,firstMoment,secondMoment]
  | cons A L ih =>
    have small := ih (fun B hB => below B (List.mem_cons_of_mem _ hB))
    have lim := (div_le_iff₀ A.mass_pos).mp (A.attained ▸ below A (List.mem_cons_self ..))
    obtain ⟨m,e⟩ := recipeTotals A.tree
    change secondMoment (word L++A.tree.word) ≤ h*firstMoment (word L++A.tree.word)
    simp only [firstMoment,secondMoment,List.map_append,List.sum_append] at *
    nlinarith only [small,lim,congrArg (fun t:ℝ => h*t) m,e]

lemma dyadTotals (x : ℝ) (t : ℕ) :
    firstMoment (Motif.word (raw x) (fun _=>1) 0 t) = mass x t ∧
    secondMoment (Motif.word (raw x) (fun _=>1) 0 t) = work x t := by
  simp [firstMoment,secondMoment,Motif.word,List.map_ofFn,List.sum_ofFn,mass,work,Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun i => (raw x i)^2) t

lemma closedDyad (L : List Block) {x q U H : ℝ} (xp : 0 < x)
    (ceiling : ∀ A ∈ L, x ≤ A.tree.height) (ord : ordered L)
    (hf : funded L U) (cost : rent L ≤ q) (free : q+12 ≤ U) (t : ℕ)
    (base : ∀ A ∈ L, A.tree.height ≤ H)
    (lift : H*(firstMoment (word L)+mass x (t+1)) < secondMoment (word L)+work x (t+1)) :
    ∃ B : Block, B.tree.word = word L ++ Motif.word (raw x) (fun _ => 1) 0 (t+1) ∧
      B.tree.mass=firstMoment (word L)+mass x (t+1) ∧
      B.tree.energy=secondMoment (word L)+work x (t+1) ∧ B.tree.fee ≤ U := by
  obtain ⟨F,shape,origin⟩ := fundedDyad L xp ceiling ord hf cost free t
  obtain ⟨pilotM,pilotE⟩ := dyadTotals x (t+1)
  have mm := congrArg firstMoment shape
  have ee := congrArg secondMoment shape
  have madd (l r : List (ℝ × ℝ)) : firstMoment (l++r)=firstMoment l+firstMoment r := by simp [firstMoment]
  have eadd (l r : List (ℝ × ℝ)) : secondMoment (l++r)=secondMoment l+secondMoment r := by simp [secondMoment]
  rw [madd,pilotM] at mm
  rw [eadd,pilotE] at ee
  have empty : F.tail=[] := by
    by_contra ne
    obtain ⟨A,hA⟩ := List.exists_mem_of_ne_nil F.tail ne
    have bounded (B : Block) (hb : B ∈ F.node::F.tail) : B.tree.height ≤ H := by
      rcases List.mem_cons.mp hb with rfl | inside
      · exact (F.ordered.2 A hA).trans (base A (origin.subset hA))
      · exact base B (origin.subset inside)
    have bad := listBelow _ bounded
    rw [mm,ee] at bad
    linarith only [bad,lift]
  have identity : word (F.node::F.tail)=F.node.tree.word := by simp [word,empty]
  rw [identity] at shape mm ee
  obtain ⟨m,e⟩ := recipeTotals F.node.tree
  have fees := F.funded.2
  rw [empty] at fees
  exact ⟨F.node,shape,m.symm.trans mm,e.symm.trans ee,by simpa [rent] using fees⟩

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section
open Weighted PilotFrontier

lemma snapshotDose {S K u : ℝ} (sp : 0 < S) (kn : 0 ≤ K) (ks : K ≤ S)
    (up : 0 < u) (tiny : 16777216*u ≤ S) :
    let v := Real.sqrt (K*u)
    let x := 64*(v+u)
    0 < x ∧ x ≤ S/32 ∧ 16*u*(K+x) ≤ x^2 ∧ x^2 ≤ 16384*u*(K+x) := by
  intro v x
  have vn : 0 ≤ v := Real.sqrt_nonneg _
  have v2 : v^2=K*u := Real.sq_sqrt (mul_nonneg kn up.le)
  have lim : 4096*v ≤ S := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) sp.le
    nlinarith only [v2,mul_le_mul_of_nonneg_right tiny sp.le,mul_le_mul_of_nonneg_right ks up.le]
  dsimp only [x]
  refine ⟨by linarith only [vn,up],by linarith only [lim,tiny,up.le],
    by nlinarith only [v2,mul_nonneg vn up.le,sq_nonneg u,mul_nonneg kn up.le],?_⟩
  nlinarith only [v2,mul_nonneg vn up.le,sq_nonneg u,mul_nonneg kn up.le]

lemma finishSnapshot (L : List Block) {K E x V m d H q U initial : ℝ} (t : ℕ)
    (xp : 0 < initial) (below : ∀ A ∈ L, initial ≤ A.tree.height) (ord : ordered L)
    (hf : funded L U) (money : rent L+12 ≤ U) (qu : q ≤ U)
    (heights : ∀ A ∈ L, A.tree.height ≤ H)
    (snapshotMass : firstMoment (word L)=K) (snapshotEnergy : secondMoment (word L)=E)
    (rampMass : mass initial (t+1)=x) (rampWork : work initial (t+1)=V)
    (mp : 0 < m) (dp : 0 < d) (du : d ≤ 1)
    (lift : H*(K+x) < E+V) (tariff : (K+x)*(K+x+m) ≤ q*(E+V))
    (closing : E+V ≤ (K+x)*(m*d^2)) :
    ∃ B : Block,
      B.tree.word = word L ++ Motif.word (raw initial) (fun _ => 1) 0 (t+1) ++ [(m,d)] ∧
      B.tree.mass=K+x+m ∧ B.tree.energy=E+V+(m*d)^2 ∧ B.tree.fee≤U := by
  obtain ⟨A,w,ma,en,cost⟩ := closedDyad L xp below ord hf le_rfl money t heights
    (by rwa [snapshotMass,snapshotEnergy,rampMass,rampWork])
  rw [snapshotMass,rampMass] at ma
  rw [snapshotEnergy,rampWork] at en
  have cash : A.tree.mass*(A.tree.mass+m) ≤ U*A.tree.energy := by
    rw [ma,en]
    exact tariff.trans (mul_le_mul_of_nonneg_right qu (en ▸ A.energy_pos.le))
  have ready : A.tree.mass+m ≤ U*A.tree.height := by
    rw [A.attained,←mul_div_assoc,le_div_iff₀ A.mass_pos]
    linarith only [cash,mul_comm (A.tree.mass+m) A.tree.mass]
  have rises : A.tree.height ≤ m*d^2 := by
    rw [A.attained,div_le_iff₀ A.mass_pos,ma,en,mul_comm (m*d^2)]
    exact closing
  obtain ⟨B,wordB,mb,eb,price⟩ := lastWithRoom A mp dp du cost rises ready
  exact ⟨B,by rw [wordB,w],by rw [mb,ma],by rw [eb,en],price⟩

end
end LogisticRenewal.MixedPilot

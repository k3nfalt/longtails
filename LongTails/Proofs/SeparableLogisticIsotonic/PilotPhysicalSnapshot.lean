import LongTails.Proofs.SeparableLogisticIsotonic.PilotPhysicalPilot

namespace LogisticRenewal.PilotFrontier.Frozen
open MixedPilot Weighted
noncomputable section

lemma replacement (L saved : List Pair) {S a h H q U b debit T y init : ℝ} {t : ℕ}
    (sm : blockMass (originals L)=S) (sp : 0<S) (ap : 0<a) (hp : 0<H) (ha : H≤a)
    (width : corridor L) (under : ∀X∈L,X.original.tree.height≤h)
    (qp : 0<q) (hard : q*h≤S+2*a) (wide : 1048576*(S+a)^2≤q*a^2)
    (bn : 0≤b) (small : b≤S/32) (smallA : 32*b≤a) (height : 256*h≤b)
    (dn : 0≤debit) (ds : debit≤S/64) (da : debit≤a/64)
    (decrease : -a*(a-H)/32≤T) (increase : T≤a*(a-H)/4)
    (amount : (2*a-H)*y=T+H*b)
    (ord : ordered (actuals saved)) (fund : funded (actuals saved) U)
    (cost : rent (actuals saved)+12≤U) (qu : q≤U) (prior : ∀X∈saved,X.original.tree.height≤h)
    (short : blockMass (actuals saved)≤S/2)
    (ip : 0 < init) (seed : ∀X∈saved,init≤X.original.tree.height)
    (xs : mass init (t+1) ≤ S/32)
    (ramp : 16*(S+a)*(blockMass (actuals saved)+mass init (t+1))≤q*(mass init (t+1))^2)
    (taper : q*(mass init (t+1))^2≤16384*(S+a)*(blockMass (actuals saved)+mass init (t+1))) :
    ∃ (B : Block) (v d : ℝ), 0<v ∧ 0<d ∧ d≤1 ∧
      B.tree.word=word (actuals saved)++Motif.word (raw init) (fun _=>1) 0 (t+1)++[(v,d)] ∧
      B.tree.mass=blockMass (actuals L)+b+(a+y)-debit ∧
      B.tree.energy=blockEnergy (actuals L)+a^2+2*a*y-H*debit ∧ B.tree.fee≤U := by
  let P := blockMass (actuals L)
  let E := blockEnergy (actuals L)
  let K := blockMass (actuals saved)
  let e := blockEnergy (actuals saved)
  let W := E+a^2+2*a*y-H*debit
  let x := mass init (t+1)
  let V := work init (t+1)
  have bounds := massBounds L width
  rw [sm] at bounds
  have ml : 31*S≤32*P := bounds.1
  have mu : 4*P≤5*S := bounds.2
  have above (F : List Pair) (g : ∀B∈F,B.original.tree.height≤h) (X : Block) (hx : X∈actuals F) :
      X.tree.height≤h := by
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hx
    exact B.height_eq ▸ g B hB
  have cap : E≤h*P := totalsBelow _ (above L under)
  have ec : e≤h*K := totalsBelow _ (above saved prior)
  have en (F : List Block) : 0≤blockEnergy F :=
    List.sum_nonneg (fun x hx=>by obtain ⟨B,_,rfl⟩:=List.mem_map.mp hx;exact B.energy_pos.le)
  have kn : 0≤K := List.sum_nonneg (fun x hx=>by obtain ⟨B,_,rfl⟩:=List.mem_map.mp hx;exact B.mass_pos.le)
  have den : 0<2*a-H := by linarith only [ha,ap]
  have yl : -a/32≤y := by
    apply le_of_mul_le_mul_left (a:=2*a-H) _ den
    nlinarith only [amount,decrease,mul_nonneg hp.le bn,sq_nonneg a]
  have yu : y≤a/2 := by
    apply le_of_mul_le_mul_left (a:=2*a-H) _ den
    nlinarith only [amount,increase,mul_le_mul_of_nonneg_left smallA hp.le,
      mul_le_mul_of_nonneg_right ha ap.le,sq_nonneg a]
  have hd : H*debit≤a^2/64 := by
    nlinarith only [mul_le_mul_of_nonneg_left da hp.le,mul_le_mul_of_nonneg_right ha ap.le]
  have hn : h≤a/32 := by linarith only [height,smallA,ap]
  have pn : 0≤P := by linarith only [ml,sp]
  have low : a^2/2≤W := by
    dsimp only [W];nlinarith only [mul_le_mul_of_nonneg_left yl ap.le,en (actuals L),hd,sq_nonneg a]
  have high : W≤(a+y)^2+a*S/16 := by
    dsimp only [W]
    nlinarith only [cap,mul_le_mul_of_nonneg_right hn pn,mul_le_mul_of_nonneg_left mu ap.le,
      mul_nonneg hp.le dn,sq_nonneg y,mul_nonneg ap.le sp.le]
  have bg := prices ip (k:=t+1) (n:=t+1) le_rfl (Nat.zero_lt_succ t)
  obtain ⟨vp,d,dp,du,bal,lift,tariff,close⟩ := retainPilot sp ap qp hard wide ml
    (show P≤2*S by linarith only [mu,sp]) bn small (show 3*a≤4*(a+y) by linarith only [yl,ap])
    (show a+y≤2*a by linarith only [yu,ap]) dn ds kn short (en _) ec low high bg.1 xs ramp taper bg.2.1 bg.2.2.1
  let v := P+b+(a+y)-debit-K-x
  have len : K+x+v=P+b+(a+y)-debit := by dsimp only [v];ring
  have first (X : Block) (hx : X∈actuals saved) : init≤X.tree.height := by
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hx
    exact B.height_eq ▸ seed B hB
  obtain ⟨B,w,m,eff,fee⟩ := finishSnapshot (actuals saved) t ip first ord fund cost qu (above saved prior)
    (wordMoments _).1 (wordMoments _).2 (rfl : mass init (t+1)=x) (rfl : work init (t+1)=V)
    (show 0<v from vp) dp du lift (by change (K+x)*(K+x+v)≤q*_;rwa [len]) close
  exact ⟨B,v,d,vp,dp,du,w,m.trans len,by change _=W;linarith only [eff,bal],fee⟩

end
end LogisticRenewal.PilotFrontier.Frozen

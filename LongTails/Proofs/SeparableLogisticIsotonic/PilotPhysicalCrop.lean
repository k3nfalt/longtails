import LongTails.Proofs.SeparableLogisticIsotonic.PilotScaledStack

namespace LogisticRenewal.PilotFrontier.Frozen
open MixedPilot Weighted
noncomputable section

lemma raiseDose {a y d V loss : ℝ} (mp : 0<a+y) (dp : 0<d)
    (low : 0≤loss) (hi : loss≤V) (old : ((a+y)*d)^2=a^2+2*a*y-V) :
    ∃ D : ℝ, 0<D ∧ D≤1 ∧ d^2≤D^2 ∧ ((a+y)*D)^2=a^2+2*a*y-V+loss := by
  let m := a+y
  let F := (m*d)^2+loss
  have fp : 0<F := add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos mp dp)) low
  let D := Real.sqrt (F/m^2)
  have dpos : 0<D := Real.sqrt_pos.mpr (div_pos fp (sq_pos_of_pos mp))
  have eq : D^2=F/m^2 := Real.sq_sqrt (div_nonneg fp.le (sq_nonneg m))
  refine ⟨D,dpos,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ zero_le_one
    rw [eq,one_pow,div_le_iff₀ (sq_pos_of_pos mp)];dsimp only [F,m];nlinarith only [old,hi,sq_nonneg y]
  · rw [eq,le_div_iff₀ (sq_pos_of_pos mp)]
    dsimp only [F];nlinarith only [low]
  · change (m*D)^2=_
    rw [mul_pow,eq,mul_div_cancel₀ _ (sq_pos_of_pos mp).ne']
    dsimp only [F,m];rw [old]

lemma scaledCrop (L : List Block) {S a h q U b init r y : ℝ} {t : ℕ}
    (sp : 0<S) (ap : 0<a) (hp : 0≤h) (qp : 0<q) (bp : 0<b)
    (rp : 0<r) (ru : r≤1) (massId : r*blockMass L+b=blockMass L)
    (small : 32*b≤a) (dose : Dose S (2*a) h q b)
    (size : blockMass L≤2*S) (oldE : blockEnergy L≤h*blockMass L)
    (slack : q*(h*blockMass L-blockEnergy L)≤4*S*a)
    (yl : -a/4≤y) (yu : y≤2*a)
    (ord : ordered L) (old : funded L U) (cash : rent L≤q) (room : q+12≤U)
    (ip : 0 < init) (start : ∀X∈L,init≤r*X.tree.height)
    (base : ∀X∈L,X.tree.height≤h) (sum : mass init (t+1)=b) :
    ∃ (B : Block) (d : ℝ), 0<d ∧ d≤1 ∧ B.tree.word=(word L).map (fun x=>(r*x.1,x.2))++
      Motif.word (raw init) (fun _=>1) 0 (t+1)++[(a+y,d)] ∧
      B.tree.mass=blockMass L+(a+y) ∧ B.tree.energy=blockEnergy L+a^2+2*a*y ∧ B.tree.fee≤U := by
  let P := blockMass L
  let E := blockEnergy L
  let V := work init (t+1)
  let k := V/b^2
  have mp : 0<a+y := by linarith only [yl,ap]
  have pn : 0≤P := List.sum_nonneg (fun x hx=>by obtain ⟨B,_,rfl⟩:=List.mem_map.mp hx;exact B.mass_pos.le)
  have en : 0≤E := List.sum_nonneg (fun x hx=>by obtain ⟨B,_,rfl⟩:=List.mem_map.mp hx;exact B.energy_pos.le)
  have den := sq_pos_of_pos bp
  have kv : k*b^2=V := div_mul_cancel₀ _ den.ne'
  have pows := prices ip (k:=t+1) (n:=t+1) le_rfl (Nat.zero_lt_succ t)
  rw [sum] at pows
  have kmin : 1/4≤k := (le_div_iff₀ den).mpr (by dsimp only [V];nlinarith only [pows.2.1,den.le])
  have kmax : k≤1 := (div_le_one den).mpr pows.2.2.1
  have rs : r^2≤1 := by simpa using pow_le_pow_left₀ rp.le ru 2
  have loss : 0≤E-r^2*E := by nlinarith only [mul_le_mul_of_nonneg_right rs en]
  have rb : (1-r)*P=b := by change r*P+b=P at massId;linarith only [massId,mul_sub 1 r P,sub_mul 1 r P]
  have covered : E-r^2*E ≤ V := by
    have u := mul_le_mul_of_nonneg_left oldE (sub_nonneg.mpr rs)
    change (1-r^2)*E≤(1-r^2)*(h*P) at u
    have id : (1-r^2)*(h*P)=(1+r)*(h*b) := by rw [←rb];ring
    rw [id] at u
    nlinarith only [u,mul_le_mul_of_nonneg_right ru (mul_nonneg hp bp.le),
      mul_le_mul_of_nonneg_right dose.base bp.le,pows.2.1,sq_nonneg b]
  have capped (X : Block) (hx : X∈shrunk L rp) : X.tree.height≤r*h := by
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hx
    change (Seal.scale r A.tree).height≤_
    rw [Seal.sh rp];exact mul_le_mul_of_nonneg_left (base A hA) rp.le
  have seeded (X : Block) (hx : X∈shrunk L rp) : init≤X.tree.height := by
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hx
    change _≤(Seal.scale r A.tree).height
    rw [Seal.sh rp];exact start A hA
  have price := (rentSquare L).trans (mul_le_mul_of_nonneg_right cash en)
  have modDose : Dose S (2*a) (r*h) q b :=
    ⟨by nlinarith only [dose.base,mul_le_mul_of_nonneg_right ru hp],dose.square,dose.linear,dose.upper⟩
  have scaledSlack : q*(r*h*(r*P)-r^2*E)≤4*S*a := by
    have gap : 0≤h*P-E := sub_nonneg.mpr oldE
    change q*(h*P-E)≤_ at slack
    nlinarith only [slack,mul_le_mul_of_nonneg_right rs (mul_nonneg qp.le gap)]
  obtain ⟨d,dp,_,eq,lift,close,tariff⟩ := reserveAt sp ap qp bp kmin kmax (mul_nonneg rp.le pn)
    (show r*P≤2*S by nlinarith only [mul_le_mul_of_nonneg_right ru pn,size])
    (show r^2*E≤r*h*(r*P) by nlinarith only [mul_le_mul_of_nonneg_left oldE (sq_nonneg r)])
    (show (r*P)^2≤q*(r^2*E) by nlinarith only [mul_le_mul_of_nonneg_left price (sq_nonneg r)])
    scaledSlack yl yu modDose small
  rw [kv] at eq lift close tariff
  obtain ⟨D,dpos,du,up,eq2⟩ := raiseDose mp dp loss covered eq
  obtain ⟨bill,massScaled,energyScaled,w⟩ := scaleList L rp
  have mm := (wordMoments (shrunk L rp)).1.trans massScaled
  have ee := (wordMoments (shrunk L rp)).2.trans energyScaled
  have improve := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left up mp.le)
    (add_nonneg (mul_nonneg rp.le pn) bp.le)
  obtain ⟨B,wordB,m,e,fee⟩ := finishSnapshot (shrunk L rp) t ip seeded (scaleOrdered L rp ord)
    (scaleFunded L rp old) (by rw [bill];linarith only [cash,room]) (by linarith only [room]) capped
    mm ee sum (rfl : work init (t+1)=V) mp dpos du lift tariff (close.trans improve)
  rw [w] at wordB
  refine ⟨B,D,dpos,du,wordB,by rw [m,massId],?_,fee⟩
  change B.tree.energy=E+a^2+2*a*y
  change B.tree.energy=r^2*E+V+((a+y)*D)^2 at e
  linarith only [e,eq2]

end
end LogisticRenewal.PilotFrontier.Frozen

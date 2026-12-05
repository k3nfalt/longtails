import LongTails.Proofs.SeparableLogisticTower.Initialization
import LongTails.Proofs.SeparableLogisticNestedLifts.Matched

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting
open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace
noncomputable section
variable {e:Five} {x:e.X}
lemma Run.geometry₅ (A:Run e x):Nonempty (Nine.Geometry (e.family.G x) e.v):=by
  let w:=e.model x
  let f:=projected e.δ e.r (e.core x)
  let k:=w.Kx
  let s:=slope e.N (e.core x)
  let u₀:=helper e.N (e.core x)
  let oldRows:=FiveGram.row f k s u₀ w.h
  let q:=FiveGram.dual f k s u₀ w.h
  have Z:=A.ready.seed.scales
  have gates:=(gateFit (e.core x) Z.time.noise.le).core
  have src:=source Z.size (e.core x)
  have cap:1000≤e.v*e.δ:=by linarith only [Z.separated]
  obtain ⟨_,_,kp,_,ku,mult,room,cost⟩:=FiveGram.bounds Z.core gates.1 gates.2.1 src.2.2.1.le src.2.2.2.1 cap
  change 0<k at kp
  change k≤1/2 at ku
  change 0<1-k*s^2 at mult
  change f.z≤1-6*k at room
  change FiveGram.price f k s u₀=e.v at cost
  have k1:k<1:=ku.trans_lt (by norm_num)
  have un:u₀≤ -1:=by change -2+25*s/8≤ -1; have h:s≤1/100:=src.2.2.2.1;linarith only [h]
  have ub:|u₀|≤2:=by change |-2+25*s/8|≤2;rw [abs_le];constructor <;> linarith only [src.2.2.1,src.2.2.2.1]
  have hs:|w.h|≤k:=by
    have eq:w.h=k*(s*(Shooting.launch (e.core x) true-Shooting.launch (e.core x) false)/e.N):=by dsimp [w,Five.model,physical,k,s];ring
    rw [eq,abs_mul,abs_of_pos kp]
    exact mul_le_of_le_one_right kp.le (src.2.2.2.2.trans (by norm_num))
  have bounds:=Z.core.bounds gates.1 gates.2.1
  have box:SeparableLogisticMixedGates.Box f e.δ:=bounds.1
  have ang:f.a∈Set.Ico (0:ℝ) 1:=by rw [box.angle];exact ⟨by linarith only [Z.core.tiny],by linarith only [Z.core.pos]⟩
  have fm:0≤f.m:=Z.core.pos.le.trans box.m_range.1
  have fs:0<f.s:=by
    have lo:=bounds.2.1
    change 46/100≤f.s*((e.N:ℝ)/2) at lo
    exact pos_of_mul_pos_left (by linarith only [lo] : 0<f.s*((e.N:ℝ)/2)) (by linarith only [Z.size])
  have nn:∀i,0≤q i:=FiveGram.positive f kp ku src.2.2.1.le un (hs.trans ku) ang
    (by linarith only [box.first.1]) (by linarith only [box.multiple.1]) fs mult
  have sm:(∑i,q i)=e.v:=(FiveGram.mass f ang.2 fs).trans cost
  have rd(i:Fin 5):readVec oldRows q i=1:=by
    simp only [readVec,oldRows,q,sum_inner,real_inner_smul_left,FiveGram.rowGram f kp.le k1 mult.le]
    exact FiveGram.intercepts f kp k1 ang.2 fs fm mult i
  have dot(i j:Fin 5):⟪oldRows i,oldRows j⟫=gramAt e.δ e.r e.N e.v (e.core x) i j:=by
    have entry:=FiveGram.rowRead (v:=s) (u:=u₀) (h:=w.h) f kp k1 mult fm fs.le (fun a:Fin 5=>if a=i then 1 else 0) j
    change ⟪∑a : Fin 5,(if a=i then (1:ℝ) else 0) • oldRows a,oldRows j⟫=gramAt e.δ e.r e.N e.v (e.core x) i j at entry
    simpa only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using entry
  exact ⟨⟨oldRows,q,nn,sm,rd,(FiveGram.radius_bounds f kp ku mult ub hs fm fs room).1,dot⟩⟩


def Five.priceAt (e:Five) : ℕ → ℝ
  | 0 => e.v
  | j+1 => e.price j

lemma Run.geometry (A:Run e x) {r:ℕ} (hr:r≤e.depth):
    Nonempty (Nine.Geometry (grams (e.family.G x) (e.family.A x).u (e.family.A x).k r) (e.priceAt r)):=by
  have hd:r≤e.layout.r:=hr
  apply all_geometry (e.family.G x) (e.family.A x).u (e.family.A x).k e.priceAt (fun j=>e.layout.sj (j-1)) A.geometry₅
  · intro j hj
    cases j with
    | zero=>exact A.ready.bounded.price
    | succ j=>exact (by linarith only [(A.ready.physics.sched j (by omega)).1] : 0≤e.layout.q j)
  · intro j hj
    exact A.ready.physics.hardware x (by omega)
  · intro j hj
    have cal:=fee_calibrated A.ready.bounded A.fixed (⟨j,by omega⟩:Fin e.layout.r)
    cases j <;> simpa [Five.priceAt,Family.previous,Five.family,Five.layout] using cal

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open SeparableLogisticNestedPair LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace
noncomputable section
variable {e:Five} {x:e.X}
lemma Run.physical (A:Run e x) {l:ℕ} (lr:l<e.depth) {p:Params} (hn:(p.n:ℕ)=countRows 5 (l+1))
    {g:ℝ} (gp:0<g) (rp:0<p.R) (actual:p.R*g=p.γ) (fee:e.price l*g^2=1):
    let G:=grams (e.family.G x) (e.family.A x).u (e.family.A x).k (l+1)
    ∃r₀:Fin (countRows 5 (l+1))→Space (countRows 5 (l+1)),
      (margin (SeparableLogisticPairExtension.data hn r₀)=p.γ ∧ radius (SeparableLogisticPairExtension.data hn r₀)=p.R) ∧
      ∀i j,⟪r₀ i,r₀ j⟫=G i j:=by
  intro G
  let T:=e.family.A x
  obtain ⟨q⟩:=A.geometry lr.le
  have hd:l<e.layout.r:=lr
  have H:=A.ready.physics.hardware x hd
  obtain ⟨kp,ku,up,um,_,_,_,_,_,fit,_⟩:=H.rates
  have unit:0<(T.u l).unit (T.k l):=by change 3/4≤(T.u l).unit (T.k l) at fit;linarith only [fit]
  have pos:0≤e.priceAt l:=by
    cases l with
    | zero=>exact A.ready.bounded.price
    | succ j=>exact (by linarith only [(A.ready.physics.sched j (by omega)).1]:0≤e.layout.q j)
  have paid:((T.u l).cost (T.k l) (e.priceAt l))=e.price l:=by
    have cal:=fee_calibrated A.ready.bounded A.fixed (⟨l,hd⟩:Fin e.layout.r)
    cases l <;> simpa [T,Five.priceAt,Family.previous,Five.family,Five.layout] using cal
  exact ⟨rows (T.u l) (T.k l) q.points,realized hn _ kp (ku.trans (by norm_num)) pos up.le um.le unit _ _
    q.positive q.sum q.read q.norm gp rp actual (by change (T.u l).cost (T.k l) (e.priceAt l)*g^2=1;rw [paid];exact fee),
    SeparableLogisticPairExtension.Family.liftedGram _ kp.le (ku.trans_lt (by norm_num)) unit.le _ _ q.dot⟩
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

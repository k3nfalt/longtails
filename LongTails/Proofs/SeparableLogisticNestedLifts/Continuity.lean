import LongTails.Proofs.SeparableLogisticNestedLifts.Parameters
import LongTails.Proofs.SeparableLogisticNestedLifts.Targets

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
noncomputable section

variable {X:Type*} [TopologicalSpace X] {n J:ℕ}
variable {D:X→Schedule} {w:X→ℕ→Fin n→ℝ} {G:X→Fin n→Fin n→ℝ} {U:X→Tilt} {k:X→ℝ}

lemma cum_cont (cw:∀t i,Continuous (fun x=>w x t i)) (t:ℕ):
    Continuous (fun x=>cumulative (w x) t):=by
  induction t with
  | zero=>exact continuous_const
  | succ t ih=>exact ih.add (continuous_finsetSum _ (fun i _=>cw t i))

lemma orbit_cont (cg:∀i j,Continuous (fun x=>G x i j)) (cw:∀t i,Continuous (fun x=>w x t i)) (t:ℕ) (i:Fin n):
    Continuous (fun x=>orbit (G x) (w x) t i):=by
  induction t generalizing i with
  | zero=>exact continuous_const
  | succ t ih=>exact (ih i).add (continuous_finsetSum _ (fun a _=>(cw t a).mul (cg a i)))

lemma extended_cont (A:ContinuousSchedule D J) (f:ℕ→ℕ) (C:ℕ) (cw:∀t i,Continuous (fun x=>w x t i)) (t:ℕ) (i:Fin (n+2)):
    Continuous (fun x=>extended f C (D x) (w x) t i):=by
  simp only [extended,A.length]
  cases whereAt f C (2*J) t with
  | early t => exact Fin.cases continuous_const (fun j=>Fin.cases continuous_const (cw _) j) i
  | proper h d =>
    let b:=decide (d%2=1)
    have a:=A.amount (C-1-h) (J-1-d/2) b
    have p:Continuous (fun x=>if b then (D x).amount (C-1-h) (J-1-d/2) b else 0):=by
      by_cases hb:b=true <;> simp only [hb,ite_true,ite_false,Bool.false_eq_true] at * <;> first | exact a | exact continuous_const
    have m:Continuous (fun x=>if b then 0 else (D x).amount (C-1-h) (J-1-d/2) b):=by
      by_cases hb:b=true <;> simp only [hb,ite_true,ite_false,Bool.false_eq_true] at * <;> first | exact a | exact continuous_const
    exact Fin.cases p (fun s=>Fin.cases m (fun _=>continuous_const) s) i
  | ordinary h j=>exact Fin.cases continuous_const (fun s=>Fin.cases continuous_const (cw _) s) i

lemma state_cont (A:ContinuousSchedule D J) (f:ℕ→ℕ) (C:ℕ) (kc:Continuous k)
    (cw:∀t i,Continuous (fun x=>w x t i)) (t:ℕ):
    ContinuousScores (fun x=>oldState f C (D x) (k x) (w x) t):=by
  unfold oldState
  by_cases early:t<f 0
  · simp only [ite_eq_left early,initial]
    by_cases zero:t=0
    · simp only [zero,ite_true];exact ⟨continuous_const,continuous_const⟩
    · simp only [ite_eq_right zero]
      exact ⟨kc.sub (A.plus.mul (cum_cont cw t)),kc.sub (A.minus.mul (cum_cont cw t))⟩
  · let h:=oldBlock f C t
    have s:=A.stop (C-1-h)
    have r:=(cum_cont cw (f (h+1))).sub (cum_cont cw (f h+(t-f h)))
    simp only [ite_eq_right early]
    exact ⟨s.1.add (A.plus.mul r),s.2.add (A.minus.mul r)⟩

structure ContinuousTilt (U:X→Tilt) (k:X→ℝ):Prop where
  plus:Continuous (fun x=>(U x).plus)
  minus:Continuous (fun x=>(U x).minus)
  fee:Continuous k
  cheap:∀x,k x<1

variable (A:ContinuousTilt U k)
include A

lemma ContinuousTilt.unit:Continuous (fun x=>(U x).unit (k x)):=by
  have mean:=(A.plus.add A.minus).div_const 2
  have skew:=(A.plus.sub A.minus).div_const 2
  exact (continuous_const.sub (A.fee.mul (mean.pow 2))).sub (((A.fee.pow 2).mul (skew.pow 2)).div
    (continuous_const.sub A.fee) (fun x=>(sub_pos.mpr (A.cheap x)).ne'))

lemma ContinuousTilt.correction {z:X→Scores} (s:ContinuousScores z):
    Continuous (fun x=>(U x).correction (k x) (z x).p (z x).m):=by
  have mean:=(A.plus.add A.minus).div_const 2
  have skew:=(A.plus.sub A.minus).div_const 2
  exact (mean.neg.mul ((s.1.add s.2).div_const 2)).sub (((A.fee.mul skew).div
    (continuous_const.sub A.fee) (fun x=>(sub_pos.mpr (A.cheap x)).ne')).mul ((s.1.sub s.2).div_const 2))

lemma ContinuousTilt.matrix (cg:∀i j,Continuous (fun x=>G x i j)) (a i:Fin (n+2)):
    Continuous (fun x=>matrix (U x) (k x) (G x) a i):=by
  have p:=(A.fee.mul A.plus).neg
  have m:=(A.fee.mul A.minus).neg
  have q:=((continuous_const (y:=(2:ℝ))).mul A.fee).sub (continuous_const (y:=(1:ℝ)))
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun t=>?_) j) a
  · exact Fin.cases continuous_const (fun j=>Fin.cases q (fun _=>p) j) i
  · exact Fin.cases q (fun j=>Fin.cases continuous_const (fun _=>m) j) i
  · exact Fin.cases p (fun j=>Fin.cases m (fun s=>(A.unit.mul (cg t s)).add (continuous_const.sub A.unit)) j) i

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock
noncomputable section

lemma value_cont (e:Env) (i:e.Axis):Continuous (fun x:e.X=>x.val i):=
  (continuous_apply i).comp continuous_subtype_val
lemma core_cont (e:Env):Continuous e.core:=(continuous_pi (fun i=>value_cont e (.inl i))).subtype_mk _

lemma local_cont {C J:ℕ} {p:ℝ} (i:LocalAxis C J):Continuous (fun x:Local C J p=>x.val i):=
  (continuous_apply i).comp continuous_subtype_val
lemma knob_cont {C J:ℕ} {p:ℝ} (h j:ℕ) (b:Bool):Continuous (fun x:Local C J p=>knob x h j b):=by
  by_cases live:h<C ∧ j<J
  · simp only [knob,coords,dite_eq_left live];exact local_cont _
  · simp only [knob,coords,dite_eq_right live];exact continuous_const
lemma inner_cont (e:Env):Continuous e.inner:=(continuous_pi (fun i=>value_cont e (.inr (.inl i)))).subtype_mk _
lemma outer_cont (e:Env):Continuous e.outer:=(continuous_pi (fun i=>value_cont e (.inr (.inr i)))).subtype_mk _

lemma Data.tiltCont {e:Env} (Z:Data e):ContinuousTilt e.U e.k ∧ ContinuousTilt e.V e.l:=by
  have lg:=Z.size.2.2.1
  have den {C J:ℕ} {p S:ℝ} (s:0<S) (x:Local C J p):
      0<S+x.val (.inl 0) ∧ 0<S+x.val (.inl 1):=by
    have y:0≤x.val (.inl 0):=x.property.1 (.inl 0)
    have z:0≤x.val (.inl 1):=x.property.1 (.inl 1)
    exact ⟨add_pos_of_pos_of_nonneg s y,add_pos_of_pos_of_nonneg s z⟩
  constructor
  · refine ⟨continuous_const.div (continuous_const.add (value_cont e (.inr (.inl (.inl 0))))) (fun x=>((den (by linarith only [lg]:0<e.S) (e.inner x)).1).ne'),
      continuous_const.div (continuous_const.add (value_cont e (.inr (.inl (.inl 1))))) (fun x=>((den (by linarith only [lg]:0<e.S) (e.inner x)).2).ne'),value_cont _ _,?_⟩
    intro x
    linarith only [(Z.fees x).1.rates.2.1]
  · refine ⟨continuous_const.div (continuous_const.add (value_cont e (.inr (.inr (.inl 0))))) (fun x=>((den (by linarith only [lg]:0<e.S+1) (e.outer x)).1).ne'),
      continuous_const.div (continuous_const.add (value_cont e (.inr (.inr (.inl 1))))) (fun x=>((den (by linarith only [lg]:0<e.S+1) (e.outer x)).2).ne'),value_cont _ _,?_⟩
    intro x
    linarith only [(Z.fees x).2.rates.2.1]

structure Smooth (e:Env):Prop where
  seed:∀p,Continuous (fun x=>(e.W x).weight p)
  src:∀t i,Continuous (fun x=>e.source x t i)
  inner:ContinuousSchedule e.D e.L
  outer:ContinuousSchedule e.G e.M
  middle:∀t i,Continuous (fun x=>e.seven x t i)
  shift₁:∀t,Continuous (fun x=>e.shift₁ x t)
  shift₂:∀t,Continuous (fun x=>e.shift₂ x t)
  error:∀t i,Continuous (fun x=>e.error x t i)

lemma Data.smooth {e:Env} (Z:Data e):Smooth e:=by
  have S:=Z.seed.scales
  have vp:0<e.v:=by linarith only [Z.seed.large]
  have cw:=physicalContinuous S.core S.time S.size vp S.separated (t:=1/e.Q) («J»:=e.J)
  have weight(p):Continuous (fun x=>(e.W x).weight p):=(weight_cont cw p).comp (core_cont e)
  have src(t i):Continuous (fun x=>e.source x t i):=by
    have eq(x:e.X):e.source x t i=(e.W x).coefficients e.N e.burn (t+1) i-(e.W x).coefficients e.N e.burn t i:=by
      simp only [Model.coefficients,add_sub_cancel_left,Env.source]
    simp only [eq]
    exact ((coef_cont cw e.N e.burn (t+1) i).comp (core_cont e)).sub ((coef_cont cw e.N e.burn t i).comp (core_cont e))
  have sum(t):Continuous (fun x=>Dates.cumulative (e.W x) e.N e.burn t):=continuous_finsetSum _ (fun i _=>(coef_cont cw e.N e.burn t i).comp (core_cont e))
  have mass(h):Continuous (fun x=>e.mass x h):=(sum _).sub (sum _)
  obtain ⟨U,V⟩:=Z.tiltCont
  have A:ContinuousSchedule e.D e.L:=weighted_cont e.α e.L mass U.plus U.minus U.fee (fun _ _ _=>(knob_cont ..).comp (inner_cont e))
  have flat'(i):Continuous (fun x=>flat (e.D x) i):=A.fine (i/(2*e.L)) (i%(2*e.L))
  have B:ContinuousSchedule e.G e.M:=weighted_cont e.α e.M flat' V.plus V.minus V.fee (fun _ _ _=>(knob_cont ..).comp (outer_cont e))
  have mid(t i):Continuous (fun x=>e.seven x t i):=extended_cont A e.f e.C src t i
  have nine(t i):Continuous (fun x=>e.nine x t i):=extended_cont B e.F e.C₂ mid t i
  have gram(i j):Continuous (fun x=>e.A₅ x i j):=(readout_cont S.core S.time S.size vp S.separated (fun _ a=>if a=i then 1 else 0)
    (fun _=>continuous_const) j).comp (core_cont e)
  have mat(i j):Continuous (fun x=>e.A₉ x i j):=V.matrix (U.matrix gram) i j
  exact ⟨weight,src,A,B,mid,fun t=>U.correction (state_cont A e.f e.C U.fee src t),
    fun t=>V.correction (state_cont B e.F e.C₂ V.fee mid (e.middleDate t)),
    ghost_continuous e.B (1/e.d^20) e.tag₉ e.A₉ _ mat (orbit_cont mat nine)⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair SeparableLogisticNestedPair.Shooting StackClock Envelope
open SeparableLogisticBoxInverse (odds)
noncomputable section

variable {X:Type*} [TopologicalSpace X]
lemma oddsC {f:X→ℝ} (cf:Continuous f) (ok:∀x,0<f x ∧ f x<1):Continuous (fun x=>odds (f x)):=
  ((continuous_const.sub cf).div cf (fun x=>(ok x).1.ne')).log (fun x=>(div_pos (sub_pos.mpr (ok x).2) (ok x).1).ne')

lemma widthC {D:X→Schedule} {J:ℕ} (A:ContinuousSchedule D J) (α:ℝ) (h:ℕ):
    Continuous (fun x=>width (D x) α h):=by
  have car:Continuous (fun x=>carry (D x)):=by simp only [carry,A.length];exact (A.rate.pow 2).pow J
  exact continuous_const.mul (((A.rate.mul A.plus).add A.minus).mul ((history_cont car A.weight h).add (A.weight h)))

lemma shapeC {D:X→Schedule} {u:X→Tilt} {k:X→ℝ} {J:ℕ} (A:ContinuousSchedule D J) (U:ContinuousTilt u k)
    {old price S:ℝ} (H:∀x,Hardware (u x) (k x) S price) (cp:0<price) (v:0≤old) (sep:1024*old≤price)
    (hp:∀x,(D x).plus=k x*(u x).plus) (hm:∀x,(D x).minus=k x*(u x).minus) (C:ℕ) (i:Fin 3):
    Continuous (fun x=>shape (D x) C (u x) (k x) old price i):=by
  have unit(x:X):0<(u x).unit (k x):=by linarith only [(H x).rates.2.2.2.2.2.2.2.2.2.1]
  fin_cases i
  · exact (A.stop C).1.div A.plus (fun x=>by rw [hp];exact (mul_pos (H x).rates.1 (H x).rates.2.2.1).ne')
  · exact (A.stop C).2.div A.minus (fun x=>by rw [hm];exact (mul_pos (H x).rates.1 (H x).rates.2.2.2.1).ne')
  · have mean:=(U.plus.add U.minus).div_const 2
    apply continuous_const.div (continuous_const.sub ((continuous_const.mul ((continuous_const.add mean).pow 2)).div U.unit (fun x=>(unit x).ne')))
    intro x bad
    have h:=H x
    have one:1/S≤1:=(div_le_one (by linarith only [h.start])).mpr (by linarith only [h.start])
    have pos:=(narrowPriceBox (by linarith only [h.price]) sep v h.fee
      ⟨h.rates.2.2.1.le,h.plus.2.trans one⟩ ⟨h.rates.2.2.2.1.le,h.minus.2.trans one⟩).1
    change 1/price≤1/(price-old*(1+(u x).mean)^2/(u x).unit (k x)) at pos
    change price-old*(1+(u x).mean)^2/(u x).unit (k x)=0 at bad
    rw [bad,div_zero] at pos
    exact (not_le_of_gt (one_div_pos.mpr cp)) pos

lemma activeOdds {D:X→Schedule} {J C m:ℕ} {α P:ℝ} (A:ContinuousSchedule D J)
    (R:∀x,Ready (D x) α P C m) (pp:0<P) {h j:ℕ} (hc:h<C) (jc:j<J) (b:Bool):
    Continuous (fun x=>odds ((D x).amount h j b)):=by
  apply oddsC (A.amount h j b)
  intro x
  have a:=(R x).active h hc j (by rw [A.length];exact jc) b
  exact ⟨(one_div_pos.mpr (pow_pos pp _)).trans_le a.1,a.2.trans_lt (by norm_num)⟩

lemma Data.continuous {e:Env} (Z:Data e) (a:e.Axis):Continuous (fun x:e.X=>e.joint x a):=by
  have S:=Z.smooth
  obtain ⟨U,V⟩:=Z.tiltCont
  have R:=Z.seed.scales
  have vp:0<e.v:=by linarith only [Z.seed.large]
  have cp:0<e.c:=by linarith only [Z.seed.big]
  have dp:0<e.d:=by linarith only [Z.size.2.2.2.2.1]
  have up (x:e.X):0<(e.U x).unit (e.k x):=by linarith only [(Z.fees x).1.rates.2.2.2.2.2.2.2.2.2.1]
  have mp (x:e.X):0<(e.V x).unit (e.l x):=by linarith only [(Z.fees x).2.rates.2.2.2.2.2.2.2.2.2.1]
  have low:0<4/e.d^20:=by positivity
  have wc(h:ℕ) (hc:h<e.C) (x:e.X):0<width (e.D x) e.α h:=low.trans_le ((Z.both x).first.width h hc)
  have wd(h:ℕ) (hc:h<e.C₂) (x:e.X):0<width (e.G x) e.α h:=low.trans_le ((Z.both x).second.width h hc)
  rcases a with a|(a|a)
  · have old(p:Pivot e.K e.P e.J):Continuous (fun x:e.X=>e.oldGoal x p):=by
      let j:=sourceAddress e.burn p
      have w:=oddsC (S.seed p) (fun x=>by
        have b:=Model.all_weights (tuned R (e.core x)) p
        exact ⟨(one_div_pos.mpr (pow_pos vp 4)).trans_le ((min_weight R (e.core x)).trans b.1),b.2.trans_lt (by norm_num)⟩)
      exact (((w.div_const e.B).sub (S.error (e.finalDate j.1) j.2.succ.succ.succ.succ)).sub ((V.unit.mul (S.shift₁ j.1)).add (S.shift₂ j.1))).div
        (V.unit.mul U.unit) (fun x=>(mul_pos (mp x) (up x)).ne')
    rcases a with i|p
    · exact (feedback_cont (B:=e.B) (burn:=e.burn) R (.inl i)).comp (core_cont e)
    · cases p with
      | aux _ _ _ _ | joint _ _ =>exact old _
      | core k a=>
        have cw:=physicalContinuous R.core R.time R.size vp R.separated (t:=1/e.Q) («J»:=e.J)
        have kk:=cw.kx.comp (core_cont e)
        have slopeC:Continuous (fun x:e.X=>slope e.N (e.core x)):=by
          have s:=(cw.b.div cw.kx (fun x=>(cw.kp x).ne')).comp (core_cont e)
          convert s using 1
          funext x
          exact (mul_div_cancel_left₀ _ (cw.kp (e.core x)).ne').symm
        exact ((old _).sub ((correction_cont cw k a).comp (core_cont e))).div
          (continuous_const.sub (kk.mul (slopeC.pow 2))) (fun x=>(lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (slope_room R (e.core x)).2).ne')
  · rcases a with i|⟨h,j,b⟩
    · exact shapeC S.inner U (fun x=>(Z.fees x).1) cp vp.le (by nlinarith only [Z.small,vp]) (fun _=>rfl) (fun _=>rfl) _ i
    · have amt:=activeOdds S.inner (fun x=>(Z.both x).first) dp h.isLt j.isLt b
      let s:=address e h j b
      have stop:=S.outer.stop s
      have z:ContinuousScores (fun x=>(e.G x).endOfSweep s):=
        ⟨stop.1.add (S.outer.plus.mul (S.outer.weight s)),stop.2.add (S.outer.minus.mul (S.outer.weight s))⟩
      exact (((amt.div_const e.B).sub (S.error (innerDate e h j b) (row (n:=5) b).succ.succ)).sub (V.correction z)).div
        (V.unit.mul (widthC S.inner _ _)) (fun x=>(mul_pos (mp x) (wc _ h.isLt x)).ne')
  · rcases a with i|⟨h,j,b⟩
    · exact shapeC S.outer V (fun x=>(Z.fees x).2) dp cp.le (by nlinarith only [Z.large,cp]) (fun _=>rfl) (fun _=>rfl) _ i
    · have amt:=activeOdds S.outer (fun x=>(Z.both x).second) dp h.isLt j.isLt b
      exact ((amt.div_const e.B).sub (S.error (outerDate e h j b) (row b))).div (widthC S.outer _ _) (fun x=>(wd _ h.isLt x).ne')

lemma local_order {C J:ℕ} {p:ℝ} (pp:0<p):lower (C:=C) (J:=J) p≤upper p:=by
  have fee:1/p≤101/(100*p):=(div_le_div_iff₀ pp (by positivity)).mpr (by linarith)
  rintro (i|_)
  · fin_cases i <;> first | exact fee | norm_num [lower,upper]
  · exact zero_le_one

lemma Data.fixed {e:Env} (Z:Data e):∃x:e.X,e.joint x=x.val:=by
  have qp:0<e.Q:=by linarith only [Z.seed.scales.large]
  have τn:=Z.seed.scales.time.noise.le
  have v0:0≤1/e.Q:=(one_div_pos.mpr qp).le
  have order:e.lo≤e.hi:=by
    rintro (i|(i|i))
    · rcases i with i|p
      · fin_cases i <;> norm_num [Env.lo,Env.hi,low,high]
      · cases p <;> dsimp [Env.lo,Env.hi,low,high] <;> linarith
    · exact local_order (by linarith only [Z.seed.big]:0<e.c) i
    · exact local_order (by linarith only [Z.size.2.2.2.2.1]:0<e.d) i
  let f:ContinuousMap e.X e.X:=⟨fun x=>⟨e.joint x,Z.fits x⟩,(continuous_pi Z.continuous).subtype_mk _⟩
  obtain ⟨x,fx⟩:=brouwer_fixed_point e.X (convex_Icc ..) isCompact_Icc ⟨e.lo,le_rfl,order⟩ f
  exact ⟨x,congrArg Subtype.val fx⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

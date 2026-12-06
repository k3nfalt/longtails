import LongTails.Proofs.SeparableLogisticIntervals.Coverage
import LongTails.Proofs.SeparableLogisticIntervals.DateTree
open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticCoverage
open scoped RealInnerProductSpace Classical
namespace LongTails.Proofs.SeparableLogisticIntervals
noncomputable section

structure Run (E I:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] where
  x:I→E
  u:E
  B:ℝ
  θ:ℝ
  m:ℝ
  g:ℝ
  T:ℕ
  bp:0<B
  tp:0<θ
  mp:0<m
  gp:0<g
  un:‖u‖=1
  rad:∀i,‖x i‖≤1
  sep:∀i,g≤⟪u,x i⟫
  live:∀j<T,m≤∑i,weight x B j i
  heat:∀j<T,(Fintype.card I:ℝ)≤B*(∑i,weight x B j i)^2
  thermal:1/(B*θ)≤g^2*m/4
  dust:total x B T*((Fintype.card I:ℝ)*T*θ)≤g^2*m^2/4
namespace Run
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I]
variable (R:Run E I)

def dose (s t:ℕ):ℝ:=total R.x R.B t-total R.x R.B s

def distance (s t:ℕ):ℝ:=‖point R.x R.B t-point R.x R.B s‖

def price (s t:ℕ):ℝ:=(R.dose s t)^2/(R.distance s t)^2

def key (s t:ℕ):Label:=label R.m (R.dose s t) (R.price s t)

def feasible (s:ℕ):Prop:=∀i,0≤⟪point R.x R.B s,R.x i⟫

def dates:Finset ℕ:=(Finset.range R.T).filter R.feasible

def rows [DecidableEq I] (A:Finset ℕ):Finset I:=(Finset.Ico (least A) (last A)).biUnion (touch R.x R.B R.θ)

lemma dose_min {s t:ℕ}(st:s<t)(time:t≤R.T):R.m≤R.dose s t:=by
  have h:=total_mono R.x R.B (show s+1≤t by omega)
  rw [total_succ] at h
  dsimp only [dose];linarith only [h,R.live s (st.trans_le time)]

lemma direction {s t:ℕ}(st:s≤t):R.g*R.dose s t≤R.distance s t:=by
  have d:=SeparableLogisticMass.displacement_lower R.x (fun i=>coeff R.x R.B t i-coeff R.x R.B s i)
    R.un (fun i=>sub_nonneg.mpr (coeff_mono R.x R.B i st)) R.sep
  rw [←arc,Finset.sum_sub_distrib] at d
  exact d

lemma distance_pos {s t:ℕ}(st:s<t)(time:t≤R.T):0<R.distance s t:=
  (mul_pos R.gp (R.mp.trans_le (R.dose_min st time))).trans_le (R.direction st.le)

lemma price_one {s t:ℕ}(st:s<t)(time:t≤R.T):1≤R.price s t:=
  (one_le_div (sq_pos_of_pos (R.distance_pos st time))).mpr (pow_le_pow_left₀ (norm_nonneg _)
    (norm_diff_le R.x R.B R.rad st.le) 2)

lemma member {s:ℕ}(h:s∈R.dates):s<R.T ∧ R.feasible s:=by simpa [dates] using h

lemma group_key {A:Finset ℕ}{t z:ℕ}(st:least A<t)(mem:z∈group R.key A t):
    least A<z ∧ R.key (least A) z=R.key (least A) t:=by
  rcases Finset.mem_filter.mp mem with ⟨hz,eq⟩
  have zn:z≠least A:=by intro e;rw [mark,ite_eq_left e,mark,ite_eq_right st.ne'] at eq;contradiction
  exact ⟨lt_of_le_of_ne (least_le hz) zn.symm,by simpa [mark,st.ne',zn] using eq⟩

lemma skip [DecidableEq I] {A:Finset ℕ}{t:ℕ}(sub:A⊆R.dates)(ht:t∈A)(st:least A<t):
    (R.rows (group R.key A t)).card<(R.rows A).card:=by
  let G:=group R.key A t
  let s:=least A
  let r:=least G
  let v:=last G
  have tg:t∈G:=Finset.mem_filter.mpr ⟨ht,rfl⟩
  have rg:r∈G:=least_mem ⟨t,tg⟩
  have vg:v∈G:=last_mem ⟨t,tg⟩
  have smem:s∈A:=least_mem ⟨t,ht⟩
  have mem:v∈A:=(Finset.filter_subset ..) vg
  have vt:v≤R.T:=(R.member (sub mem)).1.le
  have rv:r≤v:=least_le vg
  have rl:=R.group_key st rg
  have vl:=R.group_key st vg
  have sr:s<r:=rl.1
  have sv:s<v:=vl.1
  have hrm:=R.dose_min sr (rv.trans vt)
  have hvm:=R.dose_min sv vt
  have keys:=rl.2.trans vl.2.symm
  have bin:=width R.mp hrm hvm (R.price_one sr (rv.trans vt)) keys
  have fees:=congrArg Label.fee keys
  change 32*((R.key s r).fee:ℝ)*(R.dose s v-R.dose s r)≤R.dose s v at bin
  change (R.key s r).fee=(R.key s v).fee at fees
  rw [fees] at bin
  have equal:R.dose s v-R.dose s r=R.dose r v:=by dsimp only [dose];ring
  rw [equal] at bin
  have dpos:=R.distance_pos sv vt
  let F:ℝ:=(R.key s v).fee
  have capped:R.dose s v ^2≤F*(R.distance s v)^2:=
    (div_le_iff₀ (sq_pos_of_pos dpos)).mp (roundFee (R.price_one sv vt)).1
  have fp:0<F:=(zero_lt_one.trans_le (R.price_one sv vt)).trans_le (roundFee (R.price_one sv vt)).1
  have whole k (sk:s≤k)(kv:k<v):touch R.x R.B R.θ k⊆R.rows A:=by
    intro i hi;exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_Ico.mpr ⟨sk,kv.trans_le (le_last mem)⟩,hi⟩
  have subrow:R.rows G⊆R.rows A:=by
    intro i hi
    obtain ⟨k,hk,hit⟩:=Finset.mem_biUnion.mp hi
    have ord:=Finset.mem_Ico.mp hk
    exact whole k (sr.le.trans ord.1) ord.2 hit
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr ⟨subrow,?_⟩
  intro eq
  have covered:=relativeCover R.x R.rad R.bp R.tp (R.rows A) sr.le rv vt (R.member (sub smem)).2 whole
    (fun i hi=>by
      rw [←eq] at hi
      obtain ⟨k,hk,hit⟩:=Finset.mem_biUnion.mp hi
      exact ⟨k,(Finset.mem_Ico.mp hk).1,(Finset.mem_Ico.mp hk).2,hit⟩)
  exact cannotCover R.gp R.mp hvm dpos (R.direction sv.le) fp capped bin R.thermal R.dust covered
end Run
end
end LongTails.Proofs.SeparableLogisticIntervals

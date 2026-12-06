import LongTails.Proofs.SeparableLogisticMarked.AdverseVisits
import LongTails.Proofs.SeparableLogisticMarked.MarkedRecursion

open scoped RealInnerProductSpace Classical
open LongTails.Proofs.SeparableLogisticTrajectory

namespace LongTails.Proofs.SeparableLogisticMarked.PairCertificate

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq I] in
lemma covered (x:I→E)(i:I){B a r h A τ:ℝ}(tu:0≤τ)(v:ℕ)
    (pair:∀j,a<neg x j i→∃l:ℝ,0≤l ∧ l≤A ∧ ∀k,r≤⟪x k,x j⟫+l*⟪x k,x i⟫)
    (hot:⟪point x B v,x i⟫≤τ)(heavy:h+A*τ<r*total x B v):¬near x B a h i v:=by
  rintro ⟨j,bad,low⟩
  obtain ⟨l,lp,lu,ok⟩:=pair j bad
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>mul_le_mul_of_nonneg_left (ok k) (coeff_nonneg x B v k))
  simp_rw [mul_add] at sum
  rw [Finset.sum_add_distrib,←Finset.sum_mul] at sum
  have eq(k):coeff x B v k*(l*⟪x k,x i⟫)=l*(coeff x B v k*⟪x k,x i⟫):=by ring
  simp_rw [eq] at sum;rw [←Finset.mul_sum] at sum
  have a'(j):⟪point x B v,x j⟫=∑k,coeff x B v k*⟪x k,x j⟫:=by rw [point_eq, sum_inner];simp only [real_inner_smul_left]
  rw [←a',←a'] at sum
  change total x B v*r≤_ at sum
  linarith only [sum,heavy,low,mul_le_mul_of_nonneg_left hot lp,mul_le_mul_of_nonneg_right lu tu]
lemma visits (x:I→E)(rad:∀i,‖x i‖≤1)(i:I){B θ a h Z ρ ℓ:ℝ}(bp:0<B)(tp:0<θ)(an:0≤a)(hp:0<h)
    (zp:0<Z)(rp:0≤ρ)(rz:ρ≤Z)(aff:ρ≤B*ℓ)(self:ℓ≤⟪x i,x i⟫)
    (clock:ℕ→ℕ)(cm:StrictMono clock)(T:ℕ)
    (ok:∀k<T,0≤⟪point x B (clock k),x i⟫ ∧ 2/Z≤weight x B (clock k) i):
    let visits:=(Finset.range T).filter fun k=>near x B a (-Real.log θ/B+h) i (clock k)
    let S:=total x B (clock T)-total x B (clock 0)
    ρ/2*T≤Z*(1+visits.card+(1/h+B*a)*S+B*((∑j,neg x j i)*θ)*((clock T:ℝ)-clock 0)):=by
  classical
  intro close S
  let M:=fun k=>total x B (clock k)
  let time:=fun k=>(clock k:ℝ)
  let A:=1/h+B*a
  let D:=B*((∑j,neg x j i)*θ)
  let hit:=fun k=>near x B a (-Real.log θ/B+h) i (clock k)
  let fee:=fun k=>min 1 (B*adverse x B i (clock k) (clock (k+1)))
  have ap:0≤A:=by dsimp [A];positivity
  have dp:0≤D:=by dsimp [D];exact mul_nonneg bp.le (mul_nonneg (Finset.sum_nonneg (fun j _=>le_max_left ..)) tp.le)
  have each(k):fee k≤(if hit k then 1 else 0)+A*(M (k+1)-M k)+D*(time (k+1)-time k):=by
    have st:clock k≤clock (k+1):=(cm (Nat.lt_succ_self _)).le
    by_cases e:hit k
    · simp only [e,ite_true];apply (min_le_left ..).trans
      have mn:0≤M (k+1)-M k:=sub_nonneg.mpr (total_mono x B st)
      have tn:0≤time (k+1)-time k:=sub_nonneg.mpr (by dsimp [time];exact_mod_cast st)
      linarith only [mul_nonneg ap mn,mul_nonneg dp tn]
    · simp only [e,ite_false,zero_add];exact gap x rad i bp tp an hp st e
  have sum:=Finset.sum_le_sum (s:=Finset.range T) (fun k _=>each k)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_range_sub,Finset.sum_range_sub] at sum
  have card:(∑k∈Finset.range T,if hit k then (1:ℝ) else 0)=close.card:=by simp [close,hit,Finset.sum_boole]
  rw [card] at sum
  apply (charge x i bp zp rp rz aff self clock cm T ok).trans
  apply mul_le_mul_of_nonneg_left _ zp.le
  dsimp only [fee,A,D,S,M,time] at *
  linarith only [sum]

lemma countLow (P:ℕ→Prop)(d:ℕ→ℝ){m U:ℝ}(mp:0<m)(up:0≤U)(start:0≤d 0)
    (mono:Monotone d)(T:ℕ)(gain:∀k<T,P k→d k≤U ∧ d k+m≤d (k+1)):
    m*(((Finset.range T).filter P).card:ℝ)≤U+m:=by
  classical
  let V:=fun k=>min (U+m) (d k)
  have step(k)(kt:k<T): (if P k then m else 0)≤V (k+1)-V k:=by
    by_cases hk:P k
    · simp only [hk,ite_true];obtain ⟨le,inc⟩:=gain k kt hk
      have small:d k≤U+m:=by linarith
      dsimp only [V];rw [min_eq_right small]
      exact le_sub_iff_add_le.mpr (le_min (by linarith) (by linarith))
    · simp only [hk,ite_false];exact sub_nonneg.mpr (min_le_min_left _ (mono (Nat.le_succ _)))
  have sm:=Finset.sum_le_sum (s:=Finset.range T) (fun k hk=>step k (Finset.mem_range.mp hk))
  rw [Finset.sum_range_sub,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul] at sm
  have z:0≤V 0:=le_min (by linarith) start
  have top:V T≤U+m:=min_le_left ..;linarith only [sm,z,top]
lemma uniform (x:I→E)(rad:∀i,‖x i‖≤1)(i:I){B θ a h Z ρ ℓ A r U τ:ℝ}(bp:0<B)(tp:0<θ)(an:0≤a)(hp:0<h)
    (zp:0<Z)(rp:0≤ρ)(rz:ρ≤Z)(aff:ρ≤B*ℓ)(self:ℓ≤⟪x i,x i⟫)(rr:0<r)(up:0≤U)(tn:0≤τ)
    (heat:-Real.log (2/Z)/B≤τ)(threshold:-Real.log θ/B+h+A*τ≤r*U)
    (pair:∀j,a<neg x j i→∃l:ℝ,0≤l ∧ l≤A ∧ ∀k,r≤⟪x k,x j⟫+l*⟪x k,x i⟫)
    (clock:ℕ→ℕ)(cm:StrictMono clock)(T:ℕ)
    (ok:∀k<T,0≤⟪point x B (clock k),x i⟫ ∧ 2/Z≤weight x B (clock k) i):
    let S:=total x B (clock T)-total x B (clock 0)
    ρ/2*T≤Z*(2+U/(2/Z)+(1/h+B*a)*S+B*((∑j,neg x j i)*θ)*((clock T:ℝ)-clock 0)):=by
  intro S
  let hit:=fun k=>near x B a (-Real.log θ/B+h) i (clock k)
  let D:=fun k=>total x B (clock k)
  have mon:Monotone D:=(total_mono x B).comp cm.monotone
  have gain(k)(kt:k<T)(live:hit k):D k≤U ∧ D k+2/Z≤D (k+1):=by
    constructor
    · by_contra! large
      have hot:⟪point x B (clock k),x i⟫≤τ:=(LocalFaceMass.hot_score x bp (by positivity) (ok k kt).2).trans heat
      exact covered x i tn (clock k) pair hot (threshold.trans_lt (mul_lt_mul_of_pos_left large rr)) live
    · have inc:=total_succ x B (clock k)
      have part:=Finset.single_le_sum (s:=Finset.univ) (f:=weight x B (clock k)) (fun j _=>Real.sigmoid_nonneg _) (Finset.mem_univ i)
      have after:=total_mono x B (show clock k+1≤clock (k+1) from cm (Nat.lt_succ_self k))
      dsimp only [D];linarith only [inc,part,after,(ok k kt).2]
  have dpos:0≤D 0:=Finset.sum_nonneg (fun j _=>coeff_nonneg x B (clock 0) j)
  have cnt:=countLow hit D (show 0<2/Z by positivity) up dpos mon T gain
  have card:(((Finset.range T).filter hit).card:ℝ)≤U/(2/Z)+1:=by
    have mult:(U/(2/Z)+1)*(2/Z)=U+2/Z:=by field_simp
    apply le_of_mul_le_mul_right (a:=2/Z) _ (by positivity);rw [mult];linarith only [cnt]
  apply (visits x rad i bp tp an hp zp rp rz aff self clock cm T ok).trans
  apply mul_le_mul_of_nonneg_left _ zp.le
  dsimp only [hit,S] at *
  linarith only [card]

lemma duration (x:I→E)(rad:∀i,‖x i‖≤1){B θ a h Z ρ ℓ A r U τ:ℝ}(bp:0<B)(tp:0<θ)(an:0≤a)(hp:0<h)
    (zp:0<Z)(rp:0≤ρ)(rz:ρ≤Z)(aff:ρ≤B*ℓ)(self:∀i,ℓ≤⟪x i,x i⟫)(rr:0<r)(up:0≤U)(tn:0≤τ)
    (heat:-Real.log (2/Z)/B≤τ)(threshold:-Real.log θ/B+h+A*τ≤r*U)
    (pair:∀i j,a<neg x j i→∃l:ℝ,0≤l ∧ l≤A ∧ ∀k,r≤⟪x k,x j⟫+l*⟪x k,x i⟫)
    (T:ℕ)(live:∀t<T,∃i,2/Z≤weight x B t i)
    (dust:(Fintype.card I:ℝ)*Z*(B*(Fintype.card I*θ))≤ρ/4):
    let S:=total x B T
    ρ/4*T≤ρ*S+(Fintype.card I:ℝ)*Z*(2+U/(2/Z)+(1/h+B*a)*S):=by
  classical
  intro S
  let ok:=fun i t=>0≤⟪point x B t,x i⟫ ∧ 2/Z≤weight x B t i
  let D:=fun i=>(Finset.range T).filter (ok i)
  let n:ℝ:=Fintype.card I
  let Q:=2+U/(2/Z)+(1/h+B*a)*S
  have dur(i):ρ/2*((D i).card:ℝ)≤Z*(Q+B*(n*θ)*T):=by
    obtain ⟨clock,cm,last,inside⟩:=WeightedReturn.sample (D i) T (fun t ht=>Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
    have main:=uniform x rad i bp tp an hp zp rp rz aff (self i) rr up tn heat threshold (pair i) clock cm _ (fun k hk=>(Finset.mem_filter.mp (inside k hk)).2)
    have ng:∑j,neg x j i≤n:=by
      calc
        ∑j,neg x j i≤∑_j:I,(1:ℝ):=Finset.sum_le_sum (fun j _=>max_le zero_le_one (by
          have b:|⟪x j,x i⟫|≤1:=(abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (rad _)).trans (rad _))
          linarith only [(abs_le.mp b).1]))
        _=n:=by simp [n]
    have small:total x B (clock (D i).card)-total x B (clock 0)≤S:=by
      rw [last];exact sub_le_self _ (Finset.sum_nonneg (fun j _=>coeff_nonneg x B _ j))
    have elapsed:(clock (D i).card:ℝ)-clock 0≤T:=by rw [last];linarith only [Nat.cast_nonneg (α:=ℝ) (clock 0)]
    have day:0≤(clock (D i).card:ℝ)-clock 0:=sub_nonneg.mpr (by exact_mod_cast cm.monotone (Nat.zero_le _))
    have sn:0≤∑j,neg x j i:=Finset.sum_nonneg (fun j _=>le_max_left ..)
    apply main.trans
    dsimp only [Q]
    apply mul_le_mul_of_nonneg_left _ zp.le
    gcongr
  have tick(t)(ht:t<T):1≤2*(total x B (t+1)-total x B t)+∑i,if ok i t then (1:ℝ) else 0:=by
    obtain ⟨i,large⟩:=live t ht
    have sn:0≤∑j,if ok j t then (1:ℝ) else 0:=Finset.sum_nonneg (fun j _=>by split <;> norm_num)
    by_cases good:0≤⟪point x B t,x i⟫
    · have yes:ok i t:=⟨good,large⟩
      have here:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>if ok j t then (1:ℝ) else 0) (fun j _=>by split <;> norm_num) (Finset.mem_univ i)
      simp only [yes,ite_true] at here
      linarith only [here,total_mono x B (Nat.le_succ t)]
    · have pos:0≤ -(B*⟪point x B t,x i⟫):=neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp.le (le_of_not_ge good))
      have hi:(1/2:ℝ)≤weight x B t i:=by simpa only [weight,Real.sigmoid_zero,one_div] using (Real.sigmoid_le_iff.mpr pos)
      have here:=Finset.single_le_sum (s:=Finset.univ) (f:=weight x B t) (fun j _=>Real.sigmoid_nonneg _) (Finset.mem_univ i)
      rw [total_succ];linarith only [hi,here,sn]
  have sum:=Finset.sum_le_sum (s:=Finset.range T) (fun t ht=>tick t (Finset.mem_range.mp ht))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_range_sub,Finset.sum_comm] at sum
  have card(i):(∑t∈Finset.range T,if ok i t then (1:ℝ) else 0)=(D i).card:=by
    rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [card] at sum
  simp only [total,coeff,Finset.range_zero,Finset.sum_empty,Finset.sum_const_zero,sub_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at sum
  change (T:ℝ)≤2*S+∑i,((D i).card:ℝ) at sum
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>dur i)
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at all
  change ρ/2*(∑i,((D i).card:ℝ))≤n*(Z*(Q+_)) at all
  change ρ/4*T≤ρ*S+n*Z*Q
  change n*Z*(B*(n*θ))≤ρ/4 at dust
  nlinarith only [mul_le_mul_of_nonneg_left sum (show 0≤ρ/2 by positivity),all,mul_le_mul_of_nonneg_right dust (Nat.cast_nonneg T)]

variable [Nonempty I]

lemma horizon (x:I→E)(u:E){B g a r A:ℝ}(b1:1≤B)(gp:0<g)(an:0≤a)(rr:0<r)(ap:0≤A)
    (un:‖u‖=1)(sep:∀i,g≤⟪u,x i⟫)(rad:∀i,‖x i‖≤1)(self:∀i,1/4≤⟪x i,x i⟫)
    (pair:∀i j,a<neg x j i→∃l:ℝ,0≤l ∧ l≤A ∧ ∀k,r≤⟪x k,x j⟫+l*⟪x k,x i⟫)
    (T:ℕ)(live:∀t<T,1/(100*B)≤∑i,weight x B t i):
    let n:ℝ:=Fintype.card I
    let S:=201*n/g^2
    let q:=Real.log (3200*B*n^3)
    (T:ℝ)≤4*S+3200*n^2*(2+100*n*(Real.sqrt B+(1+A)*q)/r+(Real.sqrt B+B*a)*S):=by
  intro n S q
  have np:0<n:=by dsimp [n];exact_mod_cast Fintype.card_pos (α:=I)
  have nu:1≤n:=by dsimp [n];exact_mod_cast (show 1≤Fintype.card I from Fintype.card_pos)
  have bp:=zero_lt_one.trans_le b1
  have n2:1≤n^2:=one_le_pow₀ nu
  have n3:n≤n^3:=by nlinarith only [mul_le_mul_of_nonneg_left n2 np.le]
  let Z:=200*B*n
  let θ:=1/(3200*B*n^3)
  let h:=1/Real.sqrt B
  let U:=(h+(1+A)*q/B)/r
  have zp:0<Z:=by dsimp only [Z];positivity
  have tp:0<θ:=by dsimp only [θ];positivity
  have sp:0<Real.sqrt B:=Real.sqrt_pos.mpr bp
  have hp:0<h:=by dsimp only [h];positivity
  have qpos:0≤q:=Real.log_nonneg (by nlinarith only [one_le_mul_of_one_le_of_one_le b1 (nu.trans n3)])
  have up:0≤U:=by dsimp only [U];positivity
  have ze:2/Z=1/(100*B*n):=by dsimp only [Z];field_simp;ring
  have base:1/(100*B)=n*(2/Z):=by rw [ze];field_simp
  have active(t)(ht:t<T):∃i,2/Z≤weight x B t i:=by
    by_contra! missed
    have z:=Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun i _=>missed i)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
    have l:=live t ht;rw [base] at l;exact z.not_ge l
  have heat:-Real.log (2/Z)/B≤q/B:=by
    rw [ze,one_div,Real.log_inv,neg_neg];apply div_le_div_of_nonneg_right _ bp.le
    apply Real.log_le_log (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left n3 bp.le,mul_nonneg bp.le np.le]
  have th:-Real.log θ/B+h+A*(q/B)≤r*U:=by dsimp only [U,θ,q];rw [one_div,Real.log_inv,neg_neg];field_simp;ring_nf;exact le_rfl
  have dust:n*Z*(B*(n*θ))≤(B/4)/4:=by dsimp only [Z,θ];apply le_of_eq;field_simp;ring
  have dur:=duration x rad bp tp an hp zp (by positivity:0≤B/4) (show B/4≤Z by dsimp only [Z];nlinarith only [mul_le_mul_of_nonneg_left nu bp.le,bp])
    (show B/4≤B*((1:ℝ)/4) by linarith) self rr up (div_nonneg qpos bp.le) heat th pair T active dust
  have mass:total x B T≤S:=by
    have s:=total_bound_factor (c:=200) x u B gp un sep rad (by positivity:0<1/(100*B)) bp (by norm_num) (by field_simp;norm_num) T live
    norm_num at s;exact s
  have price:U/(2/Z)=100*n*(Real.sqrt B+(1+A)*q)/r:=by
    have bh:B*h=Real.sqrt B:=by dsimp only [h];field_simp;nlinarith only [Real.sq_sqrt bp.le]
    rw [←bh];dsimp only [U,Z];field_simp;ring
  have inv:1/h=Real.sqrt B:=by simp [h]
  change (B/4)/4*T≤(B/4)*total x B T+n*Z*(2+U/(2/Z)+(1/h+B*a)*total x B T) at dur
  rw [price,inv] at dur
  have fact:0≤Real.sqrt B+B*a:=by positivity
  have comp:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mass fact) (mul_nonneg np.le zp.le)
  dsimp only [Z] at *
  apply le_of_mul_le_mul_left (a:=B) _ bp
  nlinarith only [dur,comp,mul_le_mul_of_nonneg_left mass bp.le]

end

end LongTails.Proofs.SeparableLogisticMarked.PairCertificate

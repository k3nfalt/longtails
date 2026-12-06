import LongTails.Proofs.SeparableLogisticMarked.Calendar

open scoped RealInnerProductSpace Classical
open LongTails.Proofs.SeparableLogisticTrajectory

namespace LongTails.Proofs.SeparableLogisticMarked.PairCertificate

noncomputable section

def level (Z s:ℝ):ℝ:=min Z (Real.exp s)

lemma fall (Z s d:ℝ)(zp:0<Z)(dn:0≤d):
    level Z s-level Z (s-d)≤Z*min 1 d:=by
  let r:=Real.exp (-d)
  have rn:0≤r:=(Real.exp_pos _).le
  have ru:r≤1:=Real.exp_le_one_iff.mpr (by linarith only [dn])
  have floor:r*level Z s≤level Z (s-d):=by
    apply le_min
    · exact (mul_le_mul_of_nonneg_left (min_le_left ..) rn).trans (mul_le_of_le_one_left zp.le ru)
    · rw [sub_eq_add_neg,Real.exp_add,mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_right ..) rn
  have pay:(1-r)*level Z s≤(1-r)*Z:=mul_le_mul_of_nonneg_left (min_le_left ..) (sub_nonneg.mpr ru)
  have cut:1-r≤min 1 d:=le_min (by linarith only [rn]) (by dsimp [r];linarith only [Real.add_one_le_exp (-d)])
  nlinarith only [floor,pay,mul_le_mul_of_nonneg_left cut zp.le]

lemma rise (Z s d ρ:ℝ)(zp:0<Z)(sn:0≤s)(hot:2/Z≤Real.sigmoid (-s))
    (dn:ρ*Real.sigmoid (-s)≤d)(rp:0≤ρ)(ru:ρ≤Z):
    ρ/2≤level Z (s+d)-level Z s:=by
  let z:=Real.exp s
  have zn:0<z:=Real.exp_pos _
  have z1:1≤z:=Real.one_le_exp sn
  have h:=hot
  rw [Real.sigmoid_def,neg_neg,inv_eq_one_div,div_le_div_iff₀ zp (by positivity)] at h
  change 2*(1+z)≤1*Z at h
  have ze:z≤Z:=by linarith only [zn,h]
  have dz:z*Real.sigmoid (-s)≥1/2:=by
    rw [Real.sigmoid_def,neg_neg,←div_eq_mul_inv]
    change (1:ℝ)/2≤z/(1+z)
    rw [le_div_iff₀ (show 0<1+z by positivity)]
    change 1/2*(1+z)≤z;linarith only [z1]
  have grow:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) zn.le
  rw [level,level,min_eq_right ze,le_sub_iff_add_le,Real.exp_add]
  apply le_min
  · linarith only [h,ru]
  · change ρ/2+z≤z*Real.exp d
    nlinarith only [grow,mul_le_mul_of_nonneg_left dn zn.le,mul_le_mul_of_nonneg_left dz rp]

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def adverse (x:I→E)(B:ℝ)(i:I)(s t:ℕ):ℝ:=∑j,(coeff x B t j-coeff x B s j)*max 0 (-⟪x j,x i⟫)
lemma impulse (x:I→E)(B:ℝ)(i:I){ℓ:ℝ}(self:ℓ≤⟪x i,x i⟫){s t:ℕ}(st:s<t):
    ⟪point x B s,x i⟫+ℓ*weight x B s i-adverse x B i s t≤⟪point x B t,x i⟫:=by
  let v:=fun j=>coeff x B t j-coeff x B s j
  have vn(j):0≤v j:=sub_nonneg.mpr (coeff_mono x B j st.le)
  have own:weight x B s i≤v i:=by
    have h:coeff x B (s+1) i=coeff x B s i+weight x B s i:=by simp [coeff,Finset.sum_range_succ]
    dsimp only [v];linarith only [h,coeff_mono x B i (show s+1≤t by omega)]
  have pay(j): (if j=i then ℓ*weight x B s i else 0)≤v j*⟪x j,x i⟫+v j*max 0 (-⟪x j,x i⟫):=by
    by_cases eq:j=i
    · subst j;simp only [ite_true,max_eq_left (neg_nonpos.mpr (show 0≤⟪x i,x i⟫ from real_inner_self_nonneg)),mul_zero,add_zero]
      rw [mul_comm ℓ];exact (mul_le_mul_of_nonneg_left self (Real.sigmoid_nonneg _)).trans (mul_le_mul_of_nonneg_right own real_inner_self_nonneg)
    · simp only [eq,ite_false]
      linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (-⟪x j,x i⟫)) (vn j)]
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>pay j)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_add_distrib] at sum
  rw [←point_interval x B s t,inner_add_left,sum_inner];simp only [real_inner_smul_left]
  change _+ℓ*weight x B s i-(∑j,v j*max 0 (-⟪x j,x i⟫))≤_+∑j,v j*⟪x j,x i⟫
  linarith only [sum]
lemma charge (x:I→E)(i:I){B Z ρ ℓ:ℝ}(bp:0<B)(zp:0<Z)(rp:0≤ρ)(rz:ρ≤Z)(aff:ρ≤B*ℓ)(self:ℓ≤⟪x i,x i⟫)
    (clock:ℕ→ℕ)(cm:StrictMono clock)(T:ℕ)
    (ok:∀k<T,0≤⟪point x B (clock k),x i⟫ ∧ 2/Z≤weight x B (clock k) i):
    ρ/2*T≤Z*(1+∑k∈Finset.range T,min 1 (B*adverse x B i (clock k) (clock (k+1)))):=by
  let p:=fun k=>B*⟪point x B (clock k),x i⟫
  let e:=fun k=>B*adverse x B i (clock k) (clock (k+1))
  let V:=fun k=>level Z (p k)
  have each(k)(kt:k<T):ρ/2≤V (k+1)-V k+Z*min 1 (e k):=by
    have st:=cm (Nat.lt_succ_self k)
    let w:=weight x B (clock k) i
    have wn:0≤w:=Real.sigmoid_nonneg _
    have ep:0≤e k:=mul_nonneg bp.le (Finset.sum_nonneg (fun j _=>mul_nonneg (sub_nonneg.mpr (coeff_mono x B j st.le)) (le_max_left ..)))
    have high:=rise Z (p k) (ρ*w) ρ zp (mul_nonneg bp.le (ok k kt).1) (ok k kt).2 le_rfl rp rz
    have low:=fall Z (p k+ρ*w) (e k) zp ep
    have raw:=mul_le_mul_of_nonneg_left (impulse x B i self st) bp.le
    have next:p k+ρ*w-e k≤p (k+1):=by dsimp only [p,e,w];nlinarith only [raw,mul_le_mul_of_nonneg_right aff wn]
    have cmp:=min_le_min_left Z (Real.exp_le_exp.mpr next)
    change level Z (p k+ρ*w-e k)≤V (k+1) at cmp
    change _≤V (k+1)-level Z (p k)+_
    linarith only [high,low,cmp]
  have sum:=Finset.sum_le_sum (s:=Finset.range T) (fun k hk=>each k (Finset.mem_range.mp hk))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_range_sub,←Finset.mul_sum] at sum
  have top:V T≤Z:=min_le_left ..
  have bot:0≤V 0:=le_min zp.le (Real.exp_pos _).le
  change _≤Z*(1+∑k∈Finset.range T,min 1 (e k))
  linarith only [sum,top,bot]

omit [DecidableEq I] in
lemma coldCoeff (x : I → E) (B : ℝ) (j : I) {s t : ℕ} {θ : ℝ} (st : s ≤ t)
    (cold : ∀ u, s ≤ u → u < t → weight x B u j ≤ θ) :
    coeff x B t j - coeff x B s j ≤ ((t-s : ℕ) : ℝ) * θ := by
  rw [Nat.cast_sub st]
  revert cold
  induction t, st using Nat.le_induction with
  | base => simp
  | succ t st ih =>
    intro live
    have prev := ih (fun u su ut => live u su (by omega))
    have step : coeff x B (t+1) j = coeff x B t j + weight x B t j := by
      simp [coeff, Finset.sum_range_succ]
    rw [step, Nat.cast_succ]
    linarith only [prev, live t st (by omega)]

def neg (x:I→E)(j i:I):ℝ:=max 0 (-⟪x j,x i⟫)
def near (x:I→E)(B a v:ℝ)(i:I)(s:ℕ):Prop:=∃j,a<neg x j i ∧ ⟪point x B s,x j⟫≤v
omit [DecidableEq I] in
lemma gap (x:I→E)(rad:∀i,‖x i‖≤1)(i:I){B θ a h:ℝ}(bp:0<B)(tp:0<θ)(an:0≤a)(hp:0<h)
    {s t:ℕ}(st:s≤t)(isol:¬near x B a (-Real.log θ/B+h) i s):
    let M:=total x B t-total x B s
    min 1 (B*adverse x B i s t)≤(1/h+B*a)*M+B*((∑j,neg x j i)*θ)*((t:ℝ)-s):=by
  intro M
  have mn:0≤M:=sub_nonneg.mpr (total_mono x B st)
  have tn:0≤(t:ℝ)-s:=sub_nonneg.mpr (by exact_mod_cast st)
  have sn:0≤∑j,neg x j i:=Finset.sum_nonneg (fun j _=>le_max_left ..)
  by_cases heavy:h≤M
  · apply (min_le_left ..).trans
    have q:(1:ℝ)≤1/h*M:=by rw [one_div,inv_mul_eq_div];exact (one_le_div hp).mpr heavy
    linarith only [q,mul_nonneg (mul_nonneg bp.le an) mn,mul_nonneg (mul_nonneg bp.le (mul_nonneg sn tp.le)) tn]
  · let d:=fun j=>coeff x B t j-coeff x B s j
    have dn(j):0≤d j:=sub_nonneg.mpr (coeff_mono x B j st)
    have one(j):d j*neg x j i≤a*d j+neg x j i*(θ*((t:ℝ)-s)):=by
      by_cases weak:neg x j i≤a
      · calc
          d j*neg x j i≤d j*a:=mul_le_mul_of_nonneg_left weak (dn j)
          _≤a*d j+neg x j i*(θ*((t:ℝ)-s)):=by rw [mul_comm (d j) a];exact le_add_of_nonneg_right (mul_nonneg (le_max_left ..) (mul_nonneg tp.le tn))
      · have cold(u)(su:s≤u)(ut:u<t):weight x B u j≤θ:=by
          by_contra! hot
          have heat:=LocalFaceMass.hot_score x bp tp hot.le
          have cost:⟪point x B s,x j⟫-⟪point x B u,x j⟫≤total x B u-total x B s:=by
            linarith only [(abs_le.mp (margin_move x B rad su j)).1]
          exact isol ⟨j,lt_of_not_ge weak,by dsimp only [M] at heavy;linarith only [heat,cost,total_mono x B ut.le,lt_of_not_ge heavy]⟩
        have l:=coldCoeff x B j st cold
        change d j≤(t-s:ℕ)*θ at l
        rw [Nat.cast_sub st] at l
        nlinarith only [mul_le_mul_of_nonneg_right l (show 0≤neg x j i from le_max_left ..),mul_nonneg an (dn j)]
    have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>one j)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul] at sum
    have eq:(∑j,d j)=M:=by simp only [d,Finset.sum_sub_distrib,total,M]
    rw [eq] at sum
    change adverse x B i s t≤a*M+_ at sum
    apply (min_le_right ..).trans
    nlinarith only [mul_le_mul_of_nonneg_left sum bp.le,mul_nonneg (one_div_nonneg.mpr hp.le) mn]

end

end LongTails.Proofs.SeparableLogisticMarked.PairCertificate

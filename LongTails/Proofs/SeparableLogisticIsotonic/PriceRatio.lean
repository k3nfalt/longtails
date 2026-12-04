import LongTails.Proofs.SeparableLogisticIsotonic.CutLebesgue
import LongTails.Proofs.SeparableLogisticIsotonic.RadixReserve

namespace LongTails.Proofs.SeparableLogisticIsotonic.PriceRatio
open LongTails.Algorithms.SeparableLogisticContactStep
open MeasureTheory Set

noncomputable def donor (z v:ℝ) := v-100*z/RadixReserve.width z v

lemma distance {z v E:ℝ} (zp:0<z) (vp:0<v) (ve:v≤E) :
    100*z/RadixReserve.width z v≤100*z/RadixReserve.width z E := by
  have vp':0<Real.sqrt v:=Real.sqrt_pos.mpr vp
  have ep:0<Real.sqrt E:=Real.sqrt_pos.mpr (vp.trans_le ve)
  have logs:=Real.log_le_log (div_pos zp ep)
    (div_le_div_of_nonneg_left zp.le vp' (Real.sqrt_le_sqrt ve))
  have w:RadixReserve.width z E≤RadixReserve.width z v:=by unfold RadixReserve.width;gcongr
  exact div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le (RadixReserve.positive z E)) w

lemma compare {n ε z v a:ℝ} {K:ℕ} (np:1≤n) (ep:0<ε) (zp:0<z)
    (ap:1≤a) (av:a≤donor z v) (close:v≤2*a)
    (indices:cutoff n a ε≤cutoff n v ε+K):
    let H:=fun b=>scale n b ε
    let u:=donor z v
    2^37*v/(H v*ε) ≤ (2:ℝ)^(K+182)*z^11*(u/(H u*ε*(2^143*z^11))) := by
  intro H u
  have a0:=zero_lt_one.trans_le ap
  have u0:=a0.trans_le av
  have sv:0<H v:=mul_pos (by positivity) (zero_lt_one.trans_le np)
  have su:0<H u:=mul_pos (by positivity) (zero_lt_one.trans_le np)
  have uv:u≤v:=sub_le_self _ (div_nonneg (by positivity) (zero_le_one.trans (RadixReserve.positive z v)))
  have du:=CutTypical.nearby np ep ap av (uv.trans close)
  change cutoff n u ε≤cutoff n a ε+1 at du
  have count:cutoff n u ε≤cutoff n v ε+(K+1):=by omega
  have scaled:H u≤H v*(2:ℝ)^(K+1):=by
    have b:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) count) (zero_le_one.trans np)
    change (2:ℝ)^_*n≤(2:ℝ)^_*n*_;rw [pow_add] at b;nlinarith only [b]
  have mass:v*H u≤(2*u)*(H v*(2:ℝ)^(K+1)):=mul_le_mul (by linarith only [av,close]) scaled su.le (by linarith only [u0])
  have z11:(z^11)≠0:=(pow_pos zp _).ne'
  field_simp [sv.ne',su.ne',ep.ne',z11,zp.ne']
  rw [pow_add] at *
  nlinarith only [mass,mul_nonneg u0.le (mul_nonneg sv.le (pow_nonneg (by norm_num : (0:ℝ)≤2) K)),
    mul_pos ep (pow_pos zp 11)]

lemma exceptional {n ε C V D:ℝ} {K:ℕ} (np:1≤n) (ep:0<ε) (base:10000000000≤Real.log n)
    (lower:2147483648*Real.log n≤C) (cv:C≤V) (cap:V+D≤2*C) (_high:V+D≤(Real.log n)^2)
    (lg:Real.log (V+D)≤Real.log n/100) (acc:5*Real.log n≤2*(-Real.log ε))
    (acc':2*(-Real.log ε)≤7*Real.log n) (kp:0<K)
    (wide:100*Real.log n/RadixReserve.width (Real.log n) (V+D)≤D) :
    let z:=Real.log n
    let H:=fun v=>scale n v ε
    let upper:=fun v=>2^37*v/(H v*ε)
    let lowerScale:=fun v=>donor z v/(H (donor z v)*ε*(2^143*z^11))
    (K:ℝ)*(volume.restrict (Ioc C V)).real {a | (2:ℝ)^(K+182)*z^11*lowerScale (a+D)<upper (a+D)} ≤
      D*(2*Real.log (4*(V+D))+32*z*Real.sqrt (8*z/C)+1) := by
  intro z H upper lowerScale
  have zp:0<z:=by change 0<Real.log n;linarith only [base]
  have cp:1≤C:=by linarith only [lower,base]
  have dw:0<D:=lt_of_lt_of_le (div_pos (mul_pos (by norm_num) zp) (zero_lt_one.trans_le (RadixReserve.positive z (V+D)))) wide
  have kpos:0<(K:ℝ):=by exact_mod_cast kp
  have scalar:=CutLebesgue.exceptional np ep (show 100000≤Real.log n by linarith only [base])
    lower cv dw.le cap lg acc acc' kpos
  let μ:=volume.restrict (Ioc C V)
  have bounds: μ.real {a | (2:ℝ)^(K+182)*z^11*lowerScale (a+D)<upper (a+D)} ≤
      μ.real {a | (K:ℝ)+1≤(cutoff n a ε:ℝ)-(cutoff n (a+D) ε:ℝ)}:=by
    dsimp only [μ];rw [measureReal_restrict_apply' measurableSet_Ioc,measureReal_restrict_apply' measurableSet_Ioc]
    apply measureReal_mono
    · intro a ha
      refine ⟨?_,ha.2⟩
      have am: C<a ∧ a≤V:=ha.2
      have ap:=cp.trans am.1.le
      have vp:0<a+D:=by linarith only [ap,dw]
      have delta:100*z/RadixReserve.width z (a+D)≤D:=(distance zp vp (by linarith only [am.2])).trans wide
      have retain:a≤donor z (a+D):=by unfold donor;linarith only [delta]
      by_contra! bad
      have cut:cutoff n a ε≤cutoff n (a+D) ε+K:=by
        by_contra! no
        have nn:cutoff n (a+D) ε+K+1≤cutoff n a ε:=by omega
        have rr:(cutoff n (a+D) ε:ℝ)+K+1≤(cutoff n a ε:ℝ):=by exact_mod_cast nn
        apply bad
        change (K:ℝ)+1≤(cutoff n a ε:ℝ)-(cutoff n (a+D) ε:ℝ)
        linarith only [rr]
      exact (not_lt_of_ge (compare np ep zp ap retain (by linarith only [cap,am.1,am.2]) cut)) ha.1
    · exact ne_top_of_le_ne_top (show volume (Ioc C V)≠⊤ by simp) (measure_mono inter_subset_right)
  exact (mul_le_mul_of_nonneg_left bounds kpos.le).trans scalar

end LongTails.Proofs.SeparableLogisticIsotonic.PriceRatio

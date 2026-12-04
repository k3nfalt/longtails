import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPrice
import LongTails.Proofs.SeparableLogisticIsotonic.RadixReserve
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
noncomputable section
open CalendarPrice LogisticRenewal.Motif

def pitch (C:ℝ):ℝ:=C^(1/3:ℝ)
def pilotSpare (z C:ℝ):ℝ:=min (1024*z/RadixReserve.width z C) (min (4096*(pitch C)^2) (2^62*C^(6/11:ℝ)))
def spare (z C:ℝ):ℝ:=min (1024*z/RadixReserve.width z C) (min (4096*(pitch C)^2) (min (2^62*C^(6/11:ℝ)) (2^96*Real.sqrt C)))
lemma spare_form (z C:ℝ):spare z C=min (pilotSpare z C) (2^96*Real.sqrt C):=by
  simp only [spare,pilotSpare,min_assoc]

def passes (z C:ℝ):ℕ:=⌈2048*z*spare z C/C⌉₊

lemma cube {C:ℝ} (cp:0<C):(pitch C)^3=C:=by
  unfold pitch
  rw [←Real.rpow_natCast,←Real.rpow_mul cp.le]
  norm_num

lemma levels_mono {C:ℝ}{n m:ℕ} (le:n≤m):cheapestRadix C n≤cheapestRadix C m:=by
  obtain ⟨k,_,eq⟩:=Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α:=Fin (m+1))) (fun k:Fin (m+1)=>radixCost C m k.val)
  change _≤(Finset.univ:Finset (Fin (m+1))).inf' _ _;rw [eq]
  by_cases kn:k.val≤n
  · apply (cheapestRadix_le C kn).trans
    unfold radixCost
    gcongr
  · have nk:n≤k.val:=by omega
    apply (cheapestRadix_le C (k:=n) le_rfl).trans
    have pos:0≤1+Real.sqrt C:=by linarith only [Real.sqrt_nonneg C]
    have fit:(n+n)/(n+1)≤1:=by
      apply (Nat.div_lt_iff_lt_mul (by omega:0<n+1)).mpr (by omega) |> Nat.le_of_lt_succ
    have one:1≤(m+k.val)/(k.val+1):=(Nat.le_div_iff_mul_le (by omega:0<k.val+1)).mpr (by have:=k.isLt;omega)
    have angular:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) (Nat.succ_le_succ nk)) pos
    have count:=((Nat.cast_le (α:=ℝ)).mpr (fit.trans one))
    change (2:ℝ)^(n+1)*(1+Real.sqrt C)≤2^(k.val+1)*(1+Real.sqrt C) at angular
    unfold radixCost
    linear_combination (norm := ring_nf) 2*angular + 4*count
    exact le_rfl

lemma radial {z P:ℝ} (large:10000000000≤z) (low:4294967296*z≤P) (high:P≤z^2):
    (2*cheapestRadix (P+5) (levels z)+40)*RadixReserve.width z P≤200*z:=by
  have zp:0<z:=by linarith only [large]
  have cp:0<P:=by linarith only [low,zp]
  have s:=Real.sqrt_pos.mpr cp
  have m:levels z≤CentralDesign.levels (2*z):=by
    unfold levels CentralDesign.levels;apply Nat.ceil_mono;linarith only [zp.le]
  have cheap:=levels_mono (C:=P+5) m
  have width:RadixReserve.width z P≤RadixReserve.width (2*z) P:=by
    unfold RadixReserve.width
    gcongr
    linarith only [zp.le]
  have H:=RadixReserve.cost (z:=2*z) (C:=P) (by linarith only [large]) (by linarith only [low]) (by nlinarith only [high,sq_nonneg z])
  have pos:0≤2*cheapestRadix (P+5) (CentralDesign.levels (2*z))+40:=by linarith only [cheapestRadix_ge (P+5) (CentralDesign.levels (2*z))]
  have both:=mul_le_mul (show 2*cheapestRadix (P+5) (levels z)+40≤2*cheapestRadix (P+5) (CentralDesign.levels (2*z))+40 by linarith only [cheap]) width (zero_le_one.trans (RadixReserve.positive _ _)) pos
  linarith only [both,H]

lemma feeSum {a b d e v P z:ℝ} (large:10000000000≤z) (low:4294967296*z≤P) (high:P≤z^2)
    (a1:1≤a) (b1:1≤b) (d1:1≤d) (e1:1≤e) (sum:a+b+d+e=v+27)
    (reserve:v+1024*z/RadixReserve.width z P≤P):
    fee a (levels z)+fee b (levels z)+fee d (levels z)+fee e (levels z)≤P-32:=by
  let w:=RadixReserve.width z P
  let J:=levels z
  have zp:0<z:=by linarith only [large]
  have wp:0<w:=zero_lt_one.trans_le (RadixReserve.positive _ _)
  have pc:=radial large low high
  change (2*cheapestRadix (P+5) J+40)*w≤200*z at pc
  have base: 2*cheapestRadix (P+5) J+40≤200*z/w:=(le_div_iff₀ wp).mpr pc
  have pos:=cheapestRadix_ge (P+5) J
  have fee'(x:ℝ)(le:x≤P):fee x J≤x+5+cheapestRadix (P+5) J:=by
    unfold fee
    linarith only [cheapestRadix_mono (show x+1+4≤P+5 by linarith only [le]) J]
  have zr:0≤z/w:=div_nonneg zp.le wp.le
  change v+1024*z/w≤P at reserve
  have big: 1024*z/w=1024*(z/w):=by ring
  have two: 200*z/w=200*(z/w):=by ring
  have x:∀u∈({a,b,d,e}:Set ℝ),u≤P:=by
    intro u hu;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with eq|eq|eq|eq <;> rw [eq] <;> linarith only [a1,b1,d1,e1,sum,reserve,base,pos,big,two]
  change fee a J+fee b J+fee d J+fee e J≤P-32
  linarith only [fee' a (x _ (by simp)),fee' b (x _ (by simp)),fee' d (x _ (by simp)),fee' e (x _ (by simp)),
    base,pos,sum,reserve,two,big]


end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch

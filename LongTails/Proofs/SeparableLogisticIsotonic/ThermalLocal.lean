import LongTails.Proofs.SeparableLogisticIsotonic.ThermalLarge
import LongTails.Proofs.SeparableLogisticIsotonic.ThermalAnchor

namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic
variable {ι : Type*} [Fintype ι]

def fee (s h : ℝ) := 2*s/h-(s^2+2*s*(1+Real.log ((2/s)/(1/h))))/h^2

lemma uniform_charge (a : ι→ℝ) (ap : ∀i,0<a i) {k s h : ℝ} (n : 0≤k)
    (sl : 8≤s) (hp : 0<h) (sz : (∑i,a i)=k*s)
    (room : (∑i,(a i^2+2*a i*(1+Real.log (2*s/a i))))+2*(∑i,a i)*Real.log 2 ≤ (∑i,a i)*s) :
    k*contact (warp s/warp h) ≤ ∑i,fee (a i) h := by
  let Q := ∑i,(a i^2+2*a i*(1+Real.log (2*s/a i)))
  have sp : 0<s:=by linarith
  have val := cell sl hp n sz room
  have eq i : fee (a i) h = 2*a i/h-((a i^2+2*a i*(1+Real.log (2*s/a i)))+
      a i*(2*Real.log (h/s)))/h^2 := by
    have ratio : (2/a i)/(1/h)=(2*s/a i)*(h/s):=by field_simp
    unfold fee;rw [ratio,Real.log_mul (div_pos (by positivity) (ap i)).ne' (div_pos hp sp).ne'];ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_div,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul]
  convert val using 1; ring
end
end LogisticRenewal.Thermal

import LongTails.Proofs.SeparableLogisticIsotonic.CentralCapacity
import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousCost

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralFactor

open CentralCapacity CentralDesign

lemma factor {z C:ℝ} (large:100000000≤z) (cp:0≤C) (price:C≤2*z^2) :
    let J:=(levels z:ℝ)
    let V:=(4:ℝ)^rounds*(2*((2:ℝ)^rounds*(262144*C*donorScale z)))
    8*V*((⌈C⌉₊:ℝ)+1)*(J+2)^2≤2^786575*z^11 :=
  LogisticRenewal.Simultaneous.total_cost (d:=rounds) (by linarith only [large]) cp price (levels_bounds (by linarith only [large])).2

end LongTails.Proofs.SeparableLogisticIsotonic.CentralFactor

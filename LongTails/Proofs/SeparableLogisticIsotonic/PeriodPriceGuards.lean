import LongTails.Proofs.SeparableLogisticIsotonic.PeriodWarmPrice
namespace LogisticRenewal.Motif.Segments
noncomputable section
open LogisticRenewal.Period
structure PhysicalGuards (N J:ℕ) (A b c Q target L B P ε:ℝ):Prop where
  ll : 256≤L
  cs : 64*(1+c)^2≤L
  sj : 4*(c+1)*(J+1)≤L
  aq : 2*Q≤L
  b1 : 1≤b
  bal : A=b^2
  range : 128*(1+c)*A≤(2:ℝ)^J
  axis : c+8*Real.sqrt (c+5)+8*(J+10)+40≤target
  paid : target≤L
  many : 256*L*b≤N
  gain : 2^16*Choice.physicalScale L*L*A≤B*N
  warm : 2^16*(1+Real.sqrt target)*Choice.physicalScale L*L^4*b*Real.sqrt b≤B*N
  zero : 2^8*target*(20*Real.log P+3)≤B*N
  step : 1≤B
  precision : ε*(B*N)<1
  big : B*N+N+16≤P
  heat : 20*Real.log P+2≤L
end
end LogisticRenewal.Motif.Segments

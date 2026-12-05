import LongTails.Proofs.SeparableLogisticIsotonic.CentralEngineering
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodPriceGuards

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralGuards

open LogisticRenewal.Motif.Segments CentralEngineering CentralDesign

lemma verify {N J:ℕ} {A b C c Q L h P ε:ℝ} (np:0<(N:ℝ)) (large:16≤(N:ℝ))
    (c0:0≤c) (cc:c≤C) (_cq:C≤Q) (qpos:0≤Q) (b1:1≤b) (bal:A=b^2)
    (κpos:0≤20*Real.log P+2)
    (layout:L=16384*(1+C+Q+(J:ℝ)+(20*Real.log P+2))^2)
    (area:128*(1+c)*A≤(2:ℝ)^J) (fee:c+2*LogisticRenewal.Motif.cheapestRadix (C+5) J+40≤C)
    (index:Feasible N h ε C A b (20*Real.log P+2) L (2048*L^3) P) :
    PhysicalGuards N J A b c Q C L (h/(N:ℝ)) P ε := by
  let κ:=20*Real.log P+2
  let S:=1+C+Q+(J:ℝ)+κ
  have nn:0≤(J:ℝ):=Nat.cast_nonneg _
  have cn:=c0.trans cc
  have s1:1≤S:=by dsimp only [S,κ];linarith only [nn,κpos,cn,qpos]
  have lin:16384*S≤L:=by rw [layout];change 16384*S≤16384*S^2;nlinarith only [mul_nonneg (sub_nonneg.mpr s1) (zero_le_one.trans s1)]
  have sl: S≤L:=by linarith only [lin,s1]
  have one:1+c≤S:=by dsimp only [S,κ];linarith only [κpos,qpos,cc,nn]
  have ja:(J:ℝ)+1≤S:=by dsimp only [S,κ];linarith only [κpos,cn,qpos]
  have ss:S^2≤L:=by rw [layout];change S^2≤16384*S^2;linarith only [sq_nonneg S]
  have kl: κ≤S:=by dsimp only [S];linarith only [cn,qpos,nn]
  have cap:=index.cap
  have mult:h/(N:ℝ)*(N:ℝ)=h:=div_mul_cancel₀ _ np.ne'
  have Lp:0≤L:=zero_le_one.trans (s1.trans sl)
  have ap:0≤A:=bal ▸ sq_nonneg b
  have sp:0≤2048*L^3:=by positivity
  have gain:Choice.physicalScale L=2048*L^3:=by unfold Choice.physicalScale LogisticRenewal.Period.Size.gain;ring
  constructor
  · linarith only [lin,s1]
  · rw [layout];change 64*(1+c)^2≤16384*S^2
    linarith only [pow_le_pow_left₀ (by linarith only [c0] : 0≤1+c) one 2,sq_nonneg S]
  · rw [layout];change 4*(c+1)*((J:ℝ)+1)≤16384*S^2
    nlinarith only [mul_le_mul (show c+1≤S by linarith only [one]) ja (by positivity) (zero_le_one.trans s1),sq_nonneg S]
  · have q:Q≤S:=by dsimp only [S,κ];linarith only [cn,nn,κpos]
    linarith only [q,lin,s1]
  · exact b1
  · exact bal
  · exact area
  · have root:=LogisticRenewal.Motif.cheapestRadix_mono (show c+5≤C+5 by linarith only [cc]) J
    linarith only [root,fee]
  · exact (by dsimp only [S,κ];linarith only [qpos,nn,κpos] : C≤S).trans sl
  · exact index.rows
  · rw [gain,mult,show (2:ℝ)^16=65536 by norm_num];exact index.total
  · rw [gain,mult,show (2:ℝ)^16=65536 by norm_num];exact index.warm
  · rw [mult]
    convert index.anchor using 1; ring
  · exact index.step
  · rw [mult];exact index.hit
  · rw [mult]
    have h0:0≤h:=by nlinarith only [index.total,mul_nonneg (mul_nonneg sp Lp) ap]
    linarith only [cap,h0,large,mul_nonneg (mul_nonneg sp Lp) ap]
  · exact kl.trans sl

end LongTails.Proofs.SeparableLogisticIsotonic.CentralGuards

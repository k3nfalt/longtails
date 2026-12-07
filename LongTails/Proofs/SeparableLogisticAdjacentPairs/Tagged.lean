import LongTails.Proofs.SeparableLogisticAdjacentPairs.Plan
import LongTails.Proofs.SeparableLogisticTaggedData.Band

open Real LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticTaggedData
namespace LongTails.Proofs.SeparableLogisticAdjacentPairs
noncomputable section

lemma tagged {p:Params} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (eu:p.ε<log 2)
    {b d:ℕ} (bb:64≤b) (room:2*(d+1)<(p.n:ℕ)) (bc:(b:ℝ)*(p.n:ℝ)≤(p.R/p.γ)^2)
    (helpers:4*(p.n:ℝ)^2≤(p.R/p.γ)^2*(((p.n:ℕ)-2*(d+1):ℕ):ℝ))
    (fund:Tariff.fee p.n b d ((p.R/p.γ)^2)≤log (1/((p.n:ℝ)*p.ε))) (η:ℝ)(ηp:0<η):
    ∃D:Instance p,obtuse D.val ∧ ∀t≤b^d,∀O:OracleTemplate.Oracle (Point p) (Point p×Bool),
      spec.admissible p D O→∀(seed:(gd p η).Seed)(ξ:(k:ℕ)→O.Seed k),
      p.ε<loss D.val (OracleTemplate.execute O (gd p η) (fun _=>t) seed ξ):=by
  let c:=(p.R/p.γ)^2
  let n:ℕ:=p.n
  let r:=2*(d+1)
  let N:=n-r
  change r<n at room
  have hN:1≤N:=by dsimp only [N];omega
  have N1:1≤(N:ℝ):=by exact_mod_cast hN
  have N0:0<(N:ℝ):=by linarith only [N1]
  have NN:(N:ℝ)≤(n:ℝ):=by exact_mod_cast (Nat.sub_le n r)
  have sum:(r:ℝ)+N=(n:ℝ):=by exact_mod_cast (show r+N=n by dsimp only [N];omega)
  have eq:(N:ℝ)*(1+(1+2*(r:ℝ)/N)^2)=2*N-4*n+4*(n:ℝ)^2/N:=by rw [←sum];field_simp;ring
  have cap:4*(n:ℝ)^2/N≤c:=(div_le_iff₀ N0).mpr helpers
  have tags:(N:ℝ)*(1+(1+2*(r:ℝ)/N)^2)≤c:=by rw [eq];linarith only [cap,NN,N0]
  have fit:1+(1+2*(r:ℝ)/N)^2≤c:=(le_mul_of_one_le_left (by positivity) N1).trans tags
  have short:64*((n:ℝ)-1)≤c:=by
    have br:64≤(b:ℝ):=by exact_mod_cast bb
    nlinarith only [bc,mul_le_mul_of_nonneg_right br (Nat.cast_nonneg n (α:=ℝ))]
  obtain ⟨F⟩:=plan ep bb room bc fit fund (le_refl (b^d))
  obtain ⟨D,off,miss⟩:=F.tagged rp gp ep eu (pow_pos (by omega:0<b) d) short tags η ηp
  refine ⟨D,off,fun t ht O ad seed ξ=>?_⟩
  rw [execute_stopped p D η O ad t seed ξ]
  exact miss t ht

end
end LongTails.Proofs.SeparableLogisticAdjacentPairs

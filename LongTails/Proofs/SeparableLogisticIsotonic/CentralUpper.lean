import LongTails.Proofs.SeparableLogisticIsotonic.CentralUnits
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralUpper

open LongTails.Algorithms.SeparableLogisticContactStep LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution SeparableLogisticAccuracyRange

lemma choose_old {r:Prop} [Decidable r] {v old new:ℕ} (backup:r→v≤new) (known:v≤old) :
    v≤(if r then min old new else old) := by
  split
  · exact le_min known (backup ‹r›)
  · exact known

lemma planned {p:Params} (D:Instance p) (yp:0<p.γ) (ep:0<p.ε) (cp:1≤(p.R/p.γ)^2)
    (region:band (Real.log (p.n:ℝ)) ((p.R/p.γ)^2) p.ε)
    (O:Oracle (Point p) (Point p × Bool)) (law:spec.admissible p D O) :
    let C:=(p.R/p.γ)^2
    let _h:=scale p.n C p.ε
    let η:=choice p.n C p.ε/p.R^2
    0<η ∧ ∀(s:(gd p η).Seed) (ξ:(k:ℕ)→O.Seed k),
      loss D.val (OracleTemplate.execute O (gd p η) (fun _=>count p) s ξ)≤p.ε := by
  intro C h η
  let z:=Real.log (p.n:ℝ)
  obtain ⟨large,floor,price,left,right⟩:=region
  have big:=CentralUnits.explicit_threshold large
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have z1:1≤z:=by change _≤Real.log (p.n:ℝ);linarith only [large]
  have z2:2≤z:=by change _≤Real.log (p.n:ℝ);linarith only [large]
  change C≤2*z^4 at price
  have c5:C≤z^5:=by nlinarith only [price,mul_nonneg (sub_nonneg.mpr z2) (pow_nonneg (zero_le_one.trans z1) 4)]
  have ct:=c5.trans (CentralUnits.le_monomial z1 big (by decide))
  have t1:1≤Real.exp (z/100):=Real.one_le_exp_iff.mpr (by linarith only [z1])
  obtain ⟨_,⟨_,_,_,tail⟩,_⟩:=CentralUnits.scales (n:=(p.n:ℝ)) (C:=C) (ε:=p.ε) rfl (by linarith only [large]) floor ct (le_refl 1) t1 np ep left right
  have hpos:0<h:=np.trans_le (Balance.crossing (n:=(p.n:ℝ)) (by exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)) cp ep).1
  have acc:h*p.ε*(p.n:ℝ)≤1:=by
    apply le_trans _ tail
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=12) t1) (mul_nonneg (mul_pos hpos ep).le np.le)
  have N:(p.n:ℝ)*C≤C/(h*p.ε):=by
    rw [le_div_iff₀ (mul_pos hpos ep)]
    linarith only [mul_le_mul_of_nonneg_right acc (zero_le_one.trans cp),show (p.n:ℝ)*C*(h*p.ε)=h*p.ε*(p.n:ℝ)*C by ring,one_mul C]
  have n1:1≤(p.n:ℝ):=by exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have k1:1≤C/(h*p.ε):=(one_le_mul_of_one_le_of_one_le n1 cp).trans N
  have cap:⌈34359738368*(1+(p.n:ℝ)*C+C/(h*p.ε))⌉₊≤count p:=by
    unfold count;dsimp only
    apply Nat.ceil_mono
    change _≤137438953472*C/(h*p.ε)
    rw [mul_div_assoc];linarith only [k1,N]
  have rp:0<p.R:=(SeparableLogisticNormalization.rows_scaled D yp).1
  refine ⟨div_pos (np.trans_le (le_max_left ..)) (sq_pos_of_pos rp),?_⟩
  intro s ξ
  have check:=Balance.accurate D yp ep cp O law s ξ
  rw [execute_stopped p D _ O law] at check ⊢
  exact stopped_later _ _ cap check


end LongTails.Proofs.SeparableLogisticIsotonic.CentralUpper

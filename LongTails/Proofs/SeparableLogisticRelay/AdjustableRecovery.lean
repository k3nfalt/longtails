import LongTails.Proofs.SeparableLogisticRelay.RelayReset
namespace LogisticUniformCollision.Reset
open Replay Real
lemma tilted_motion (B:ℝ) (f:Frame) (w:State) (i:ℕ) :
    let p:=orbit B f w i
    let q:=orbit B f w (i+1)
    (q.E+f.δ*q.lam)-(p.E+f.δ*p.lam)=f.δ*(weights B f p 0-(f.k+f.θ)*weights B f p 2):=by
  intro p q
  obtain ⟨h₁,h₂,_⟩:=raw_step B f w i
  change q.lam=p.lam+_-_-_ at h₁
  change q.E=p.E+_ at h₂
  rw [h₁,h₂];ring
lemma recovered {B κ ν:ℝ} {f:Frame} {w:State}
    (coef:f.k+f.θ=2+κ) (dp:0≤f.δ) (kp:κ∈Set.Icc (0:ℝ) 1) (_noise:0≤ν)
    (ones:|((∑ i:Fin 4,weights B f (orbit B f w i) 0)-2)|≤ν)
    (third:|((∑ i:Fin 4,weights B f (orbit B f w i) 2)-1)|≤ν):
    let v:=orbit B f w 4
    |(v.E+f.δ*v.lam)-(w.E+f.δ*w.lam)+κ*f.δ|≤4*ν*f.δ:=by
  intro v
  let g (i:ℕ):=let q:=orbit B f w i;q.E+f.δ*q.lam
  have stepwise (i:ℕ):g (i+1)-g i=f.δ*(weights B f (orbit B f w i) 0-(2+κ)*weights B f (orbit B f w i) 2):=by
    simpa only [coef,g] using tilted_motion B f w i
  let a:=∑i:Fin 4,weights B f (orbit B f w i) 0
  let b:=∑i:Fin 4,weights B f (orbit B f w i) 2
  have sum:g 4-g 0+κ*f.δ=f.δ*((a-2)-(2+κ)*(b-1)):=by
    dsimp only [a,b];simp only [Fin.sum_univ_four]
    change g 4-g 0+κ*f.δ=f.δ*((weights B f (orbit B f w 0) 0+weights B f (orbit B f w 1) 0+weights B f (orbit B f w 2) 0+weights B f (orbit B f w 3) 0-2)-(2+κ)*(weights B f (orbit B f w 0) 2+weights B f (orbit B f w 1) 2+weights B f (orbit B f w 2) 2+weights B f (orbit B f w 3) 2-1))
    linear_combination stepwise 0+stepwise 1+stepwise 2+stepwise 3
  change |g 4-g 0+κ*f.δ|≤_
  rw [sum,abs_mul,abs_of_nonneg dp]
  have small:|(a-2)-(2+κ)*(b-1)|≤4*ν:=by
    calc |(a-2)-(2+κ)*(b-1)|≤|a-2|+|(2+κ)*(b-1)|:=abs_sub _ _
         _≤ν+3*ν:=by
           rw [abs_mul,abs_of_nonneg (show 0≤2+κ by linarith only [kp.1])]
           exact add_le_add ones (mul_le_mul (by linarith only [kp.2]) third (abs_nonneg _) (by norm_num))
         _=4*ν:=by ring
  nlinarith only [mul_le_mul_of_nonneg_left small dp]
end LogisticUniformCollision.Reset

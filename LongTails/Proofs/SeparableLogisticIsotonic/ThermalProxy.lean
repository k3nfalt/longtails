import LongTails.Proofs.SeparableLogisticIsotonic.ThermalMacro

namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic
variable {ι : Type*} [Fintype ι] [Nonempty ι]

lemma proxy (a : ι→ℝ) (lo : ∀i,1/16≤a i) (n : 65536 ≤ Fintype.card ι)
    {b : ℝ} (bl : 65536≤b) (small : ∀i,2*a i≤b) :
    ∃ k : ℕ, ∃ s : ℝ, 0<k ∧ 8≤s ∧ s≤2*b ∧ (∀i,a i≤s) ∧ (∑i,a i)=k*s ∧
      (∀h,0<h→ k*contact (warp s/warp h) ≤ ∑i,fee (a i) h) := by
  let S:=∑i,a i
  have ap i : 0<a i:=by linarith only [lo i]
  have bl' : 0<b:=by linarith
  have sp : 4096≤S:=by
    have bound:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>lo i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
    have n' : (65536:ℝ)≤Fintype.card ι:=by exact_mod_cast n
    dsimp only [S];linarith only [n',bound]
  by_cases short : S≤2*b
  · refine ⟨1,S,by decide,by linarith,short,?_,by simp [S],?_⟩
    · intro i;exact Finset.single_le_sum (fun j _=>(ap j).le) (Finset.mem_univ i)
    · intro h hp
      apply uniform_charge a ap (by norm_num) (by linarith only [sp]) hp (by simp [S])
      simpa [pow_two,S] using single a lo (by exact_mod_cast n)
  · let k:=⌊S/b⌋₊
    have ratio : 2<S/b:=(lt_div_iff₀ bl').mpr (by linarith)
    have lower : 2≤k := Nat.le_floor (by exact_mod_cast ratio.le : (↑(2:ℕ):ℝ)≤S/b)
    have kp : (0:ℝ)<k:=by exact_mod_cast (show 0<k by omega)
    have lb:=Nat.floor_le (show 0≤S/b by linarith only [ratio])
    have ub:=Nat.lt_floor_add_one (S/b)
    change (k:ℝ)≤S/b at lb
    change S/b<k+1 at ub
    have smin : b≤S/k := (le_div_iff₀ kp).mpr (by linarith only [(le_div_iff₀ bl').mp lb])
    have ssize : S/k≤2*b := (div_le_iff₀ kp).mpr (by
      have kk : (1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
      nlinarith only [(div_lt_iff₀ bl').mp ub,mul_le_mul_of_nonneg_left kk bl'.le])
    have sum : (∑i,a i)=(k:ℝ)*(S/k):= by dsimp only [S];field_simp
    refine ⟨k,S/k,by omega,by linarith,ssize,fun i=>by linarith only [small i,smin,bl],sum,?_⟩
    intro h hp;apply uniform_charge a ap kp.le (by linarith) hp sum
    exact multiple a (bl.trans smin) lo (fun i=>(small i).trans smin)
end
end LogisticRenewal.Thermal

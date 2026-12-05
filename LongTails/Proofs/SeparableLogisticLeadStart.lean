import LongTails.Proofs.SeparableLogisticLeadBurn

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRepeatedData LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticFiring LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticHelperMultiplicity
open LongTails.Proofs.SeparableLogisticLeadBurn
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticLeadStart
noncomputable section

set_option maxHeartbeats 1600000 in
lemma starts {p : Params} {r k j : ℕ} (hj : j<r) (hj1 : 1≤j) (hk : 0<k)
    {a s g D B V xh yl P ν : ℝ} (ap : 0<a) (hs : s=1-((r:ℝ)-1)*a) (hs' : 3/4≤s)
    (hgap : 0<s-r*g^2)
    (hx : xh=g^2+(s-2*j*a+2*(1+a))/(3*k)) (hy : yl=g^2+(s-2*j*a)/(3*k))
    (hP : P=j*xh+((r:ℝ)-j)*yl)
    (hν : ν=g^2+(j*xh^2+((r:ℝ)-j)*yl^2+(a+g^2)*P^2/(s-r*g^2))/(1+a))
    (cap : ν≤1)
    (hotc : k*ν+8*V+2*D*(r+2*j)/(3*k)≤P-r*g^2+2*j*(xh-g^2))
    (coldc : P-r*g^2+8*V+4*D*P/(3*(s-r*g^2))≤k*ν)
    (hD : D≤a/2) (bp : 0<B) (vp : 0<V) (va : 24*V≤a)
    (room : (p.n:ℝ)*(2:ℕ)*Real.exp (-(B*(2*V)))≤min (2*V) (Real.exp (-(B*V)))) :
    LongTails.Proofs.SeparableLogisticRepeatedHorizon.Starts (p:=p) r k 2 a g D B V := by
  intro index u v w hu ho hv bound
  have lo i := (bound i).1
  have hi i := (bound i).2
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have jr : (j:ℝ)+1≤r := by exact_mod_cast hj
  have j1 : (1:ℝ)≤j := by exact_mod_cast hj1
  have ja : (j:ℝ)*a≤1/4 := by nlinarith only [hs,hs',jr,ap]
  have a4 : a≤1/4 := by nlinarith only [ja,j1,ap]
  have G0 : 0≤g^2 := sq_nonneg g
  let d := s-r*g^2
  let Δ := 2*D/(3*k)
  have D0 : 0≤D := (lo ⟨0,by omega⟩).trans (hi ⟨0,by omega⟩)
  have Δ0 : 0≤Δ := by positivity
  let c := aim a s k r j w
  let q := fun i => g^2-c i
  let q0 : Fin r → ℝ := fun i => if (i:ℕ)<j then xh else yl
  have yl0 : g^2+a/(3*k)≤yl := by
    rw [hy]
    have : a/(3*k)≤(s-2*j*a)/(3*k) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have xy : yl≤xh := by
    rw [hx,hy]
    have : (s-2*j*a)/(3*k)≤(s-2*j*a+2*(1+a))/(3*k) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have qq i : q i=q0 i-2*w i/(3*k) := by
    simp only [q,q0,c,aim,lead]
    split_ifs <;> (first | rw [hx] | rw [hy]) <;> field_simp <;> ring
  have qq' i : q i=q0 i-2*w i/(3*k) := qq i
  have wΔ i : 2*w i/(3*k)≤Δ := div_le_div_of_nonneg_right (by linarith [hi i]) (by positivity)
  have w0 i : 0≤2*w i/(3*k) := div_nonneg (by linarith [lo i]) (by positivity)
  have wa i : 2*w i/(3*k)≤a/(3*k) := div_le_div_of_nonneg_right (by linarith [hi i]) (by positivity)
  have q0y i : yl≤q0 i := by simp only [q0]; split_ifs <;> linarith
  have qn i : 0≤q i := by rw [qq]; linarith [q0y i,wa i]
  have qle i : q i≤q0 i := by rw [qq]; linarith [w0 i]
  have qge i : q0 i-Δ≤q i := by rw [qq]; linarith [wΔ i]
  have q0n i : 0≤q0 i := (qn i).trans (qle i)
  obtain ⟨t,ht,sm,he⟩ := coefficients (g:=g) (a:=a) (s:=s) q ap.le hs hgap qn
  have hc i : ⟪make u v t g,g • u+v i⟫=c i := by
    rw [helper_cross a g u v t hu ho hv]
    have hh := he i
    simp only [q] at hh
    linarith
  let h := make u v t g
  let y := fun i => g • u+v i
  have hax : ⟪u,h⟫=g := by simp [h,make,inner_sub_right,inner_sum,real_inner_smul_right,ho,hu]
  have hcv i : ⟪v i,h⟫ = -q i := by
    have hh := hc i
    rw [real_inner_comm,inner_add_left,real_inner_smul_left,hax] at hh
    simp only [q]; linarith
  have norm : ‖h‖^2=g^2+∑l,t l*q l := by
    rw [← real_inner_self_eq_norm_sq]; conv_lhs => lhs; unfold h make
    rw [inner_sub_left,real_inner_smul_left,hax,sum_inner]
    simp only [real_inner_smul_left,hcv,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add,pow_two]
  let Qs := ∑l,q l
  have dp : 0<d := hgap
  have T : (∑l,t l)*d=Qs := by rw [sm]; exact div_mul_cancel₀ _ dp.ne'
  have main : (1+a)*(∑l,t l*q l)*d=(∑l,q l^2)*d+(a+g^2)*Qs^2 := by
    have e1 l : (1+a)*(t l*q l)=q l^2+(a+g^2)*(∑l,t l)*q l := by linear_combination q l*he l
    rw [Finset.mul_sum,Finset.sum_congr rfl fun l _ => e1 l,Finset.sum_add_distrib,← Finset.mul_sum]
    linear_combination (a+g^2)*Qs*T
  have sumq0 : (∑l,q0 l)=P := by rw [hP]; exact sum_split hj.le xh yl
  have sumq0sq : (∑l,q0 l^2)=j*xh^2+((r:ℝ)-j)*yl^2 := by
    rw [← sum_split hj.le (xh^2) (yl^2)]
    exact Finset.sum_congr rfl fun l _ => by simp only [q0]; split_ifs <;> rfl
  have P0 : 0≤P := by rw [← sumq0]; exact Finset.sum_nonneg fun l _ => q0n l
  have Qle : Qs≤P := by rw [← sumq0]; exact Finset.sum_le_sum fun l _ => qle l
  have Qn : 0≤Qs := Finset.sum_nonneg fun l _ => qn l
  have Qge : P-r*Δ≤Qs := by
    have hh : (∑l:Fin r,(q0 l-Δ))≤Qs := Finset.sum_le_sum fun l _ => qge l
    rw [Finset.sum_sub_distrib,sumq0] at hh
    simpa using hh
  have sqle : (∑l,q l^2)≤j*xh^2+((r:ℝ)-j)*yl^2 := by
    rw [← sumq0sq]
    exact Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (qn l) (qle l) 2
  have sqge : j*xh^2+((r:ℝ)-j)*yl^2-2*Δ*P≤∑l,q l^2 := by
    have hh : (∑l,(q0 l^2-2*Δ*q0 l))≤∑l,q l^2 := Finset.sum_le_sum fun l _ => by
      nlinarith only [qn l,qle l,qge l,q0n l,Δ0]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,sumq0,sumq0sq] at hh
    exact hh
  have Q2le : Qs^2≤P^2 := pow_le_pow_left₀ Qn Qle 2
  have Q2ge : P^2-2*r*Δ*P≤Qs^2 := by
    nlinarith only [Qn,Qle,Qge,P0,mul_nonneg (show (0:ℝ)≤r by positivity) Δ0]
  have a1 : 0<1+a := by linarith
  have aG : 0≤a+g^2 := by positivity
  have dne : s-r*g^2≠0 := dp.ne'
  have νeq : (1+a)*(ν-g^2)*(s-r*g^2)=(j*xh^2+((r:ℝ)-j)*yl^2)*(s-r*g^2)+(a+g^2)*P^2 := by
    have hX : (a+g^2)*P^2/(s-r*g^2)*(s-r*g^2)=(a+g^2)*P^2 := div_mul_cancel₀ _ dne
    have h1 : (1+a)*(ν-g^2)=j*xh^2+((r:ℝ)-j)*yl^2+(a+g^2)*P^2/(s-r*g^2) := by
      rw [hν,add_sub_cancel_left,mul_div_cancel₀ _ a1.ne']
    linear_combination (s-r*g^2)*h1+hX
  have key : s-r*g^2+r*(a+g^2)=1+a := by rw [hs]; ring
  have up : ‖h‖^2≤ν := by
    rw [norm]
    have hh : (1+a)*(∑l,t l*q l)*d≤(1+a)*(ν-g^2)*d := by
      rw [main,νeq]
      nlinarith only [mul_le_mul_of_nonneg_right sqle dp.le,mul_le_mul_of_nonneg_left Q2le aG]
    linarith only [le_of_mul_le_mul_left (le_of_mul_le_mul_right hh dp) a1]
  have down : (ν-g^2)*d-2*Δ*P≤(∑l,t l*q l)*d := by
    have hh : (1+a)*((ν-g^2)*d-2*Δ*P)≤(1+a)*((∑l,t l*q l)*d) := by
      have e : (1+a)*((∑l,t l*q l)*d)=(∑l,q l^2)*d+(a+g^2)*Qs^2 := by rw [← main]; ring
      have e2 : (1+a)*((ν-g^2)*d-2*Δ*P)=(j*xh^2+((r:ℝ)-j)*yl^2-2*Δ*P)*d+(a+g^2)*(P^2-2*r*Δ*P) := by
        linear_combination νeq+2*Δ*P*key
      rw [e,e2]
      nlinarith only [mul_le_mul_of_nonneg_right sqge dp.le,mul_le_mul_of_nonneg_left Q2ge aG]
    exact le_of_mul_le_mul_left hh a1
  have sumc : (∑l,c l)=r*g^2-Qs := by
    simp only [Qs,q,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have sumew0 : 0≤∑l,lead r j l*(2*w l/(3*k)) :=
    Finset.sum_nonneg fun l _ => by rcases lead_cases r j l with e|e <;> rw [e] <;> simp [w0 l]
  have sumew : (∑l,lead r j l*(2*w l/(3*k)))≤j*Δ := by
    have hh : (∑l,lead r j l*(2*w l/(3*k)))≤∑l,lead r j l*Δ := Finset.sum_le_sum fun l _ => by
      rcases lead_cases r j l with e|e <;> rw [e] <;> simp [wΔ l]
    rwa [← Finset.sum_mul,sum_lead hj.le] at hh
  have sumeq0 : (∑l,lead r j l*q0 l)=j*xh := by
    have hh := sum_split hj.le xh 0
    rw [mul_zero,add_zero] at hh
    rw [← hh]
    exact Finset.sum_congr rfl fun l _ => by simp only [lead,q0]; split_ifs <;> simp
  have sumec : (∑l,lead r j l*c l)=j*g^2-j*xh+∑l,lead r j l*(2*w l/(3*k)) := by
    have e l : lead r j l*c l=lead r j l*g^2-lead r j l*q0 l+lead r j l*(2*w l/(3*k)) := by
      have hh := qq l
      simp only [q] at hh
      linear_combination -lead r j l*hh
    rw [Finset.sum_congr rfl fun l _ => e l,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,sum_lead hj.le,sumeq0]
  have hnorm1 : ‖h‖≤1 := by nlinarith only [up,cap,norm_nonneg h]
  have ΔD : (k:ℝ)*Δ=2*D/3 := by simp only [Δ]; field_simp
  have dD : 4*D*P/(3*d)*d=4*D*P/3 := by field_simp
  have coldw : 8*V≤(∑i,aim a s k r j w i)+k*‖h‖^2 := by
    change 8*V≤(∑l,c l)+k*‖h‖^2
    rw [sumc,norm]
    have h1 : (k:ℝ)*((ν-g^2)*d-2*Δ*P)≤k*((∑l,t l*q l)*d) := mul_le_mul_of_nonneg_left down kp.le
    have h2 : (P-r*g^2+8*V+4*D*P/(3*d))*d≤k*ν*d := mul_le_mul_of_nonneg_right coldc dp.le
    rw [add_mul,dD] at h2
    have ΔP : (k:ℝ)*(2*Δ*P)=4*D*P/3 := by linear_combination 2*P*ΔD
    have h3 : (8*V)*d≤(r*g^2-Qs+k*(g^2+∑l,t l*q l))*d := by
      linarith only [h1,h2,ΔP,mul_le_mul_of_nonneg_right Qle dp.le]
    exact le_of_mul_le_mul_right h3 dp
  have hotw : (∑i,aim a s k r j w i)+k*‖h‖^2+2*∑i,lead r j i*aim a s k r j w i≤ -(8*V) := by
    change (∑l,c l)+k*‖h‖^2+2*∑l,lead r j l*c l≤_
    rw [sumc,sumec]
    have h1 : (k:ℝ)*‖h‖^2≤k*ν := mul_le_mul_of_nonneg_left up kp.le
    have e : 2*D*(r+2*j)/(3*k)=r*Δ+2*(j*Δ) := by simp only [Δ]; field_simp
    linarith only [h1,hotc,e,Qge,sumew]
  have gram (l i : Fin r) : ⟪y l,y i⟫=column a l i := centered_gram a g u v hu ho hv i l
  obtain ⟨entry,early⟩ := burn index y h hj hj1 ap hs hs' bp vp va room w lo
    (fun i => (hi i).trans hD) gram hc hk hnorm1 coldw hotw
  refine ⟨t,ht,hnorm1,?_,entry,?_⟩
  · intro i
    change (k:ℝ)*|⟪h,y i⟫|≤1
    rw [show ⟪h,y i⟫=c i from hc i]
    have e1 : g^2-c i=q0 i-2*w i/(3*k) := qq i
    have cn : c i≤0 := by linarith only [e1,q0y i,wa i,yl0]
    have q0x : q0 i≤xh := by simp only [q0]; split_ifs <;> linarith
    have e3 : (k:ℝ)*(xh-g^2)=(s-2*j*a+2*(1+a))/3 := by rw [hx]; field_simp; ring
    have e4 : (k:ℝ)*(g^2-c i)≤k*(xh-g^2)+k*g^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left (show g^2-c i≤xh by linarith only [e1,q0x,w0 i]) kp.le]
    rw [abs_of_nonpos cn]
    nlinarith only [e3,e4,hs,jr,j1,ap,mul_nonneg kp.le G0]
  · intro l hl; exact early (l+1) (by omega) (by omega)

end
end LongTails.Proofs.SeparableLogisticLeadStart

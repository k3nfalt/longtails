import LongTails.Proofs.SeparableLogisticHelperMultiplicity
open LongTails.Proofs.SeparableLogisticFiring LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticHelperMultiplicity
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticFourSeedGeometry
noncomputable section

def left (a w : ℝ) := -(3-a)/6+w/3
def right (a w : ℝ) := -(1-3*a)/6+w/3
def base (a c : ℝ) := (5-3*a)/18+25/(9*(c-2/(1-a)))

lemma price {c a : ℝ} (cl : 7<c) (cu : c≤10) (ha : a=min ((c-7)/64) (1/32)) :
    0<a ∧ a≤1/32 ∧ 1/2≤base a c ∧ base a c≤(5-3*a)/6-2*a := by
  have h : 7+64*a≤c:=by linarith only [ha, min_le_left ((c-7)/64) (1/32)]
  have ap : 0<a:=by rw [ha]; exact lt_min (by linarith) (by norm_num)
  have au : a≤1/32:=by rw [ha];exact min_le_right ..
  have d : 0<1-a:=by linarith
  have q : 2≤2/(1-a) := (le_div_iff₀ d).mpr (by linarith)
  have upper : 2/(1-a)≤2+3*a := (div_le_iff₀ d).mpr (by nlinarith only [mul_nonneg ap.le (show 0≤1-3*a by linarith)])
  have den : 0<c-2/(1-a):=by linarith
  unfold base
  refine ⟨ap,au,?_,?_⟩
  · have u : 1/3≤25/(9*(c-2/(1-a))) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · have v : 25/(9*(c-2/(1-a)))≤(5-3*a)/9-2*a := by
      apply (div_le_iff₀ (by positivity)).mpr
      have p:=mul_le_mul_of_nonneg_left (show 5+61*a≤c-2/(1-a) by linarith) (show 0≤5-21*a by linarith)
      nlinarith only [p,mul_nonneg ap.le (show 0≤200-1281*a by linarith)]
    linarith

lemma base_norm {c a G : ℝ} (cl : 7<c) (cu : c≤10) (ha : a=min ((c-7)/64) (1/32))
    (cg : c*G=1) :
    G+((2*G+(2/3)*(1-a))^2/(2*(1-a-2*G)))+
      (((1+a)/3)^2/(2*(1+a)))=base a c := by
  have p:=price cl cu ha
  have d : 0<1-a:=by linarith only [p.2.1]
  have z : G=1/c:=(eq_div_iff (by linarith : c≠0)).mpr (by linarith only [cg,mul_comm c G])
  rw [z];unfold base
  have h1 : c*(1-a)>2 := by nlinarith only [mul_le_mul_of_nonneg_left p.2.1 (show 0≤c by linarith),cl,cu]
  have n : -2+c-c*a≠0 := by nlinarith only [h1]
  field_simp
  ring_nf
  field_simp [n]
  ring


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def target (a : ℝ) (w : Fin 2→ℝ) (i : Fin 2) := if i=0 then left a (w 0) else right a (w 1)

lemma create (u : E) (v : Fin 2→E) {a g c : ℝ} (cl : 7<c) (cu : c≤10) (ha : a=min ((c-7)/64) (1/32))
    (cg : c*g^2=1) (w : Fin 2→ℝ) (wl : ∀i,0≤w i) (wr : ∀i,w i≤a/16)
    (hu : ‖u‖=1) (ho : ∀i,⟪u,v i⟫=0) (hv : ∀j i,⟪v j,v i⟫=column a j i-g^2) :
    ∃ t : Fin 2→ℝ, (∀i,0≤t i) ∧
      (∀i,⟪make u v t g,g • u+v i⟫=target a w i) ∧
      2/5≤‖make u v t g‖^2 ∧ ‖make u v t g‖^2≤(5-3*a)/6-2*a := by
  classical
  let G:=g^2
  have cg : c*G=1:=cg
  have gp : 1/10≤G:=by nlinarith only [cg,mul_le_mul_of_nonneg_right cu (sq_nonneg g)];
  have gu : G≤1/7:=by nlinarith only [cg,mul_le_mul_of_nonneg_right cl.le (sq_nonneg g)]
  have ⟨ap,au,_,cap⟩:=price cl cu ha
  have gap : 0<1-a-2*G:=by linarith
  let p:=fun i=>G-target a w i
  let z:=fun i=>G-target a (fun _=>0) i
  have pp i : 0≤p i:=by fin_cases i <;> simp [p,target,left,right] <;> linarith [wr 0,wr 1]
  have pz i : p i≤z i:=by fin_cases i <;> simp [p,z,target,left,right] <;> linarith [wl 0,wl 1]
  have zp i : 0≤z i:=(pp i).trans (pz i)
  obtain ⟨t,ht,sm,he⟩:=coefficients (g:=g) (a:=a) (s:=1-a) p ap.le (by norm_num)
    (by norm_num;dsimp only [G] at gap;linarith) pp
  have hc i : ⟪make u v t g,g • u+v i⟫=target a w i:=by
    rw [helper_cross a g u v t hu ho hv];have hh:=he i;change _=G-target a w i at hh;dsimp only [G] at hh;linarith
  refine ⟨t,ht,hc,?_⟩
  let h:=make u v t g
  have hax : ⟪u,h⟫=g:=by simp [h,make,inner_sub_right,inner_add_right,real_inner_smul_right,ho,hu]
  have hcv (i) : ⟪v i,h⟫ = -p i := by
    have hh:=hc i
    rw [real_inner_comm,inner_add_left,real_inner_smul_left,hax] at hh
    dsimp only [p,G];linarith
  have norm : ‖h‖^2=G+∑j,t j*p j:=by
    rw [← real_inner_self_eq_norm_sq];conv_lhs=>lhs;unfold h make
    rw [inner_sub_left,real_inner_smul_left,hax,sum_inner]
    simp only [real_inner_smul_left,hcv,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add,G,pow_two]
  let q:=(∑j,z j)/(1-a-2*G)
  have qs : (∑j,t j)≤q:=by
    rw [sm];dsimp only [q,G];norm_num
    exact div_le_div_of_nonneg_right (add_le_add (pz 0) (pz 1)) gap.le
  let t0:=fun i=>(z i+(a+G)*q)/(1+a)
  have tu i : t i≤t0 i:=by
    apply (le_div_iff₀ (by linarith : 0<1+a)).mpr
    have hh:=he i
    change (1+a)*t i-(a+G)*(∑j,t j)=p i at hh
    nlinarith only [hh,pz i,mul_le_mul_of_nonneg_left qs (by linarith : 0≤a+G)]
  have tmin : (1+a)*t 0≥p 0:=by
    have hh:=he 0
    change _-(a+G)*(∑j,t j)=_ at hh
    linarith only [hh,mul_nonneg (show 0≤a+G by linarith) (Finset.sum_nonneg (s:=Finset.univ) (fun i _=>ht i))]
  have prod:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul (tu i) (pz i) (pp i) ((ht i).trans (tu i)))
  have formula : G+(∑j,t0 j*z j) = base a c := by
    rw [←base_norm cl cu ha cg]
    simp [t0,q,z,target,Fin.sum_univ_two,left,right]
    have plus : 1+a≠0:=by linarith
    have den : 1-G*2-a≠0:=by linarith
    field_simp [plus,gap.ne']
    ring_nf
    field_simp [den]
    ring
  have p0 : 9/16≤p 0:=by simp [p,target,left];linarith [wr 0]
  have t0lo : 1/2≤t 0:=by nlinarith only [p0,tmin,mul_le_mul_of_nonneg_right au (ht 0)]
  change 2/5≤‖h‖^2 ∧ ‖h‖^2≤_
  rw [norm];constructor
  · have prod0:=Finset.single_le_sum (s:=Finset.univ) (f:=fun i=>t i*p i) (fun i _=>mul_nonneg (ht i) (pp i)) (Finset.mem_univ (0:Fin 2))
    have better : 27/50≤t 0:=by nlinarith only [tmin,p0,mul_le_mul_of_nonneg_right au (ht 0),sq_nonneg a]
    nlinarith only [prod0,gp,mul_le_mul better p0 (by norm_num) (ht 0)]
  · linarith only [formula,prod,cap]
end
end LongTails.Proofs.SeparableLogisticFourSeedGeometry

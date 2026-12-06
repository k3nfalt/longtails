import LongTails.Proofs.SeparableLogisticFiniteFace.Five.Geometry

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma minRead (i j k v:E) (w:Fin 5→ℝ) (pos:∀n,0≤w n) (cap:∀n,w n≤1)
    (si:‖i‖≤1) (sj:‖j‖≤1) (sk:‖k‖≤1) (sv:‖v‖≤1)
    (d A:ℝ) (de:d=ho w) (dp:0<d) (ae:4*A=9-‖i+j+k‖^2)
    (avg:d • v=young i j k w) :
    let m:=min (⟪v,i⟫) (min (⟪v,j⟫) (⟪v,k⟫))
    (1+‖v‖^2)/2-2*A/d≤m ∧ d*‖v‖^2-2≤(d-2)*m ∧
      max (d*‖v‖^2+(3-d)*m) (3-4*A/d) ≤ ⟪v,i+j+k⟫ := by
  intro m
  have get (a b c : E) (u s t : ℝ)
      (h1:‖a‖≤1) (h2:‖b‖≤1) (h3:‖c‖≤1) (u0:0≤u) (s0:0≤s) (t0:0≤t)
      (u1:u≤1) (s1:s≤1) (t1:t≤1) (hl:d=u+s+t) (he:4*A=9-‖a+b+c‖^2)
      (ha:d • v=u • a+s • b+t • c) :
      (1+‖v‖^2)/2-2*A/d≤⟪v,a⟫ ∧ d*‖v‖^2-2≤(d-2)*⟪v,a⟫ := by
    have hz:=cloudRead a b c v u s t h1 h2 h3 u0 s0 t0 u1 s1 t1 (hl ▸ ha)
    have hd:=cloudDense a b c v u s t h1 h2 h3 sv s0 t0 s1 t1 (hl ▸ ha)
    rw [←hl,←he] at hz
    rw [←hl] at hd
    constructor
    · have eq : (1+‖v‖^2)/2-2*A/d=((1+‖v‖^2)*d/2-2*A)/d:=by field_simp
      rw [eq];apply (div_le_iff₀ dp).mpr;linarith only [hz]
    · exact hd
  have ha:=get i j k (w 2) (w 3) (w 4) si sj sk (pos _) (pos _) (pos _)
    (cap _) (cap _) (cap _) de ae avg
  have hb:=get j i k (w 3) (w 2) (w 4) sj si sk (pos _) (pos _) (pos _)
    (cap _) (cap _) (cap _) (by simpa [ho,add_comm,add_left_comm,add_assoc] using de)
    (by simpa [add_comm,add_left_comm,add_assoc] using ae)
    (by simpa [young,add_comm,add_left_comm,add_assoc] using avg)
  have hc:=get k i j (w 4) (w 2) (w 3) sk si sj (pos _) (pos _) (pos _)
    (cap _) (cap _) (cap _) (by simpa [ho,add_comm,add_left_comm,add_assoc] using de)
    (by simpa [add_comm,add_left_comm,add_assoc] using ae)
    (by simpa [young,add_comm,add_left_comm,add_assoc] using avg)
  have m1:m≤⟪v,i⟫:=min_le_left ..;have m2:m≤⟪v,j⟫:=(min_le_right ..).trans (min_le_left ..)
  have m3:m≤⟪v,k⟫:=(min_le_right ..).trans (min_le_right ..)
  refine ⟨le_min ha.1 (le_min hb.1 hc.1),?_,?_⟩
  · rcases min_cases (⟪v,i⟫) (min (⟪v,j⟫) (⟪v,k⟫)) with hh|hh
    · simpa [m,hh.1] using ha.2
    · rcases min_cases (⟪v,j⟫) (⟪v,k⟫) with hj|hj
      · simpa [m,hh.1,hj.1] using hb.2
      · simpa [m,hh.1,hj.1] using hc.2
  · apply max_le
    · have eq:=congrArg (fun p : E => ⟪v,p⟫) avg
      simp only [young,real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq] at eq
      simp only [inner_add_right]
      nlinarith only [eq,de,mul_nonneg (sub_nonneg.mpr (cap 2)) (sub_nonneg.mpr m1),
        mul_nonneg (sub_nonneg.mpr (cap 3)) (sub_nonneg.mpr m2),
        mul_nonneg (sub_nonneg.mpr (cap 4)) (sub_nonneg.mpr m3),
        show d*m=(w 2+w 3+w 4)*m by rw [de,ho]]
    · have h:=cloudMissing i j k v (w 2) (w 3) (w 4) si sj sk (cap _) (cap _) (cap _) (by rw [de] at avg;exact avg)
      change ho w * (3-⟪v,i+j+k⟫)≤9-‖i+j+k‖^2 at h
      rw [←de,←ae] at h
      have l:(3-⟪v,i+j+k⟫)≤4*A/d:=(le_div_iff₀ dp).mpr (by linarith only [h])
      linarith only [l]

lemma warmBill (x y i j k v P:E) (u:Fin 5→ℝ) (pos:∀n,0≤u n) (r m I:ℝ)
    (sx:-(64103/100000:ℝ)≤⟪x,v⟫) (sy:-(64103/100000:ℝ)≤⟪y,v⟫)
    (rr:r= -⟪(1/2:ℝ) • (x+y),v⟫) (yi:m≤⟪v,i⟫) (yj:m≤⟪v,j⟫) (yk:m≤⟪v,k⟫)
    (base:I≤⟪v,i+j+k⟫) (pt:P=(1/2:ℝ) • (x+y)+(1/2:ℝ) • (i+j+k)+all x y i j k u)
    (read:⟪P,v⟫≤1/1000) :
    I/2-r+m*ho u-1/1000≤(64103/100000:ℝ)*co u := by
  simp only [pt,all,old,young,inner_add_left,real_inner_smul_left] at read
  simp only [inner_add_right] at base
  rw [real_inner_comm v i,real_inner_comm v j,real_inner_comm v k] at read
  simp only [real_inner_smul_left,inner_add_left] at rr
  unfold co ho
  nlinarith only [read,rr,base,mul_le_mul_of_nonneg_left yi (pos 2),
    mul_le_mul_of_nonneg_left yj (pos 3),mul_le_mul_of_nonneg_left yk (pos 4),
    mul_le_mul_of_nonneg_left sx (pos 0),mul_le_mul_of_nonneg_left sy (pos 1)]

end LongTails.Proofs.SeparableLogisticFiniteFace.Five

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticMass
namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def halfCenter (x:Fin 5→E) := (1/2:ℝ) • (x 0+x 1)
noncomputable def cloud (x:Fin 5→E) : ℝ := (9-‖x 2+x 3+x 4‖^2)/4
noncomputable def paid (x:Fin 5→E) (B:ℝ) (s:ℕ) (j:Fin 5) : ℝ := coeff x B s j-1/2
def dose (x:Fin 5→E) (w:Fin 5→ℝ) := all (x 0) (x 1) (x 2) (x 3) (x 4) w

lemma sumVec (x:Fin 5→E) (w:Fin 5→ℝ) : (∑j,w j • x j)=dose x w := by
  simp [Fin.sum_univ_succ,dose,all,old,young,add_assoc]
lemma sumNum (w:Fin 5→ℝ) : (∑j,w j)=co w+ho w := by simp [Fin.sum_univ_succ,co,ho,add_assoc]
lemma paidPoint (x:Fin 5→E) (B:ℝ) (s:ℕ) :
    point x B s=halfCenter x+(1/2:ℝ) • (x 2+x 3+x 4)+dose x (paid x B s) := by
  rw [point_eq,sumVec]
  simp only [halfCenter,dose,all,old,young,paid,sub_smul,smul_add];abel
lemma paidMass (x:Fin 5→E) (B:ℝ) (s:ℕ) :
    total x B s=5/2+co (paid x B s)+ho (paid x B s) := by
  rw [total,sumNum];unfold paid co ho;ring
lemma paidPos (x:Fin 5→E) (B:ℝ) (s:ℕ) (s1:1≤s) (j:Fin 5) : 0≤paid x B s j :=
  sub_nonneg.mpr (LongTails.Proofs.SeparableLogisticFiniteFace.start x B s1 j)
lemma nextPoint (x:Fin 5→E) (B:ℝ) (s:ℕ) :
    point x B (s+1)=point x B s+dose x (weight x B s) := by change _+_= _;rw [sumVec];rfl

lemma readModel (x:Fin 5→E) (U:E) (B:ℝ) (s:ℕ) (s1:1≤s) (heat:3000≤B)
    (sz:∀j,‖x j‖≤1) (uc:‖U‖^2≤39/7+1/10^15) (sep:∀j,1≤⟪U,x j⟫)
    (pk:⟪x 0,x 1⟫≤1/10^15) (large:1≤ho (weight x B s)) :
    let w:=weight x B s
    let d:=ho w
    let v:=(1/d) • young (x 2) (x 3) (x 4) w
    let z:=‖v‖^2
    let r:= -⟪halfCenter x,v⟫
    let m:=min ⟪v,x 2⟫ (min ⟪v,x 3⟫ ⟪v,x 4⟫)
    let A:=cloud x
    let C:=co (paid x B s)
    let H:=ho (paid x B s)
    17948/100000≤z ∧ z≤1 ∧ -1≤r ∧ r≤33334/100000 ∧ -(64103/100000:ℝ)≤m ∧
      (1+z)/2-2*A/d≤m ∧ d*z-2≤(d-2)*m ∧
      max (d*z+(3-d)*m) (3-4*A/d)/2-r+m*H-1/1000≤(64103/100000:ℝ)*C ∧
      -(64103/100000:ℝ)≤⟪x 0,v⟫ ∧ -(64103/100000:ℝ)≤⟪x 1,v⟫ ∧ ‖v‖≤1 ∧
      d • v=young (x 2) (x 3) (x 4) w := by
  intro w d v z r m A C H
  have dp:0<d:=by linarith only [large]
  have avg:d • v=young (x 2) (x 3) (x 4) w:=by
    dsimp only [v];rw [smul_smul,mul_one_div_cancel dp.ne',one_smul]
  have wp (i:Fin 5):0≤w i:=Real.sigmoid_nonneg _
  have wu (i:Fin 5):w i≤1:=Real.sigmoid_le_one _
  have vn:‖v‖≤1:=by
    have a:=ymNorm (x 2) (x 3) (x 4) w wp (sz _) (sz _) (sz _)
    rw [←avg,norm_smul,Real.norm_eq_abs,abs_of_pos dp] at a
    exact (le_of_mul_le_mul_left (a.trans_eq (by change d= d*1;ring)) dp)
  have gu:1≤⟪U,v⟫:=by
    have f:=congrArg (fun p:E=>⟪U,p⟫) avg
    simp only [young,real_inner_smul_right,inner_add_right] at f
    apply (le_of_mul_le_mul_left (a:=d) _ dp)
    · change d*1≤d*⟪U,v⟫;rw [f];dsimp only [d,ho]
      nlinarith only [mul_le_mul_of_nonneg_left (sep 2) (wp 2),mul_le_mul_of_nonneg_left (sep 3) (wp 3),
        mul_le_mul_of_nonneg_left (sep 4) (wp 4)]
  have ec:‖halfCenter x‖^2≤(1+1/10^15)/2:=by
    simp only [halfCenter,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),mul_pow,norm_add_sq_real]
    nlinarith only [pk,pow_le_pow_left₀ (norm_nonneg _) (sz 0) 2,pow_le_pow_left₀ (norm_nonneg _) (sz 1) 2]
  have en:‖halfCenter x‖≤1:=by nlinarith only [ec,norm_nonneg (halfCenter x)]
  have ge:1≤⟪U,halfCenter x⟫:=by simp only [halfCenter,real_inner_smul_right,inner_add_right];linarith only [sep 0,sep 1]
  have me:=minRead (x 2) (x 3) (x 4) v w wp wu (sz _) (sz _) (sz _) vn d A rfl dp
    (by dsimp only [A,cloud];ring) avg
  have negp (j:Fin 5): -(64103/100000:ℝ)≤⟪v,x j⟫:=lowerDot U v (x j) uc vn (sz _) gu (sep j)
  have need (j:Fin 5): -(64103/100000:ℝ)≤⟪x j,v⟫:=by rw [real_inner_comm];exact negp j
  have warm:⟪point x B s,v⟫≤1/1000:=by
    have f:=congrArg (fun p:E=>⟪point x B s,p⟫) avg
    simp only [young,real_inner_smul_right,inner_add_right] at f
    have h (j:Fin 5):B*(w j*⟪point x B s,x j⟫)≤1:=by
      simpa [w,weight,mul_comm,mul_assoc,mul_left_comm] using logistic_work (B*⟪point x B s,x j⟫)
    by_contra! bad
    have e:1/1000<d*⟪point x B s,v⟫:=
      bad.trans_le (by nlinarith only [mul_nonneg (sub_nonneg.mpr large) (show 0≤⟪point x B s,v⟫ by linarith only [bad])])
    rw [f] at e
    nlinarith only [mul_lt_mul_of_pos_left e (show 0<B by linarith only [heat]),heat,h 2,h 3,h 4]
  have bill:=warmBill (x 0) (x 1) (x 2) (x 3) (x 4) v (point x B s) (paid x B s)
    (paidPos x B s s1) r m _ (need 0) (need 1) rfl (min_le_left ..) ((min_le_right ..).trans (min_le_left ..))
    ((min_le_right ..).trans (min_le_right ..)) me.2.2 (paidPoint ..) warm
  refine ⟨floorZ U v uc gu,by simpa [z] using pow_le_pow_left₀ (norm_nonneg _) vn 2,?_,?_,
    le_min (negp 2) (le_min (negp 3) (negp 4)),me.1,me.2.1,bill,need 0,need 1,vn,avg⟩
  · change -1≤-⟪halfCenter x,v⟫;apply neg_le_neg
    exact (real_inner_le_norm ..).trans (by simpa using mul_le_mul en vn (norm_nonneg _) (by norm_num : (0:ℝ)≤1))
  · dsimp only [r];linarith only [meanDot U (halfCenter x) v uc ec vn ge gu]

end LongTails.Proofs.SeparableLogisticFiniteFace.Five

open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma past {I : Type*} (s:Finset I) (w h v:I→ℝ) (wp:∀i∈s,0≤w i) (hp:∀i∈s,0≤h i)
    (wc:∀i∈s,w i≤2) (hc:∀i∈s,h i≤3) (b:ℝ)
    (each:∀i∈s,v i≤b*w i+(h i)^2+(66668/100000:ℝ)*h i+w i*h i) :
    let C:=∑i∈s,w i
    let H:=∑i∈s,h i
    ∑i∈s,v i≤b*C+min (3*H) (H^2)+(66668/100000:ℝ)*H+min (3*C) (min (2*H) (C*H)) := by
  classical
  intro C H
  have sw (i:I) (mem:i∈s) : w i≤C:=Finset.single_le_sum wp mem
  have sh (i:I) (mem:i∈s) : h i≤H:=Finset.single_le_sum hp mem
  have one (k:ℝ) (rate:∀i∈s,h i≤k) : (∑i∈s,(h i)^2)≤k*H:=by
    change _≤k*∑i∈s,h i;rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro i hi;rw [sq]
    exact mul_le_mul_of_nonneg_right (rate i hi) (hp i hi)
  have two (k:ℝ) (rate:∀i∈s,h i≤k) : (∑i∈s,w i*h i)≤k*C:=by
    change _≤k*∑i∈s,w i;rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro i hi;rw [mul_comm k]
    exact mul_le_mul_of_nonneg_left (rate i hi) (wp i hi)
  have alt:(∑i∈s,w i*h i)≤2*H:=by
    change _≤2*∑i∈s,h i;rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro i hi;exact mul_le_mul_of_nonneg_right (wc i hi) (hp i hi)
  have bounded:=Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at bounded
  change _≤b*C+_+(66668/100000:ℝ)*H+_ at bounded
  have a2:=le_min (one 3 hc) (by simpa [sq] using one H sh)
  have a3:=le_min (two 3 hc) (le_min alt (by simpa [mul_comm H C] using two H sh))
  rw [←sq] at a2
  linarith only [bounded,a2,a3]

lemma heatStep (e P d:E) : ‖P+d-e‖^2-‖P-e‖^2 =
    2*⟪P,d⟫+(‖d‖^2-2*⟪e,d⟫) := by
  rw [show P+d-e=(P-e)+d by abel,norm_add_sq_real,inner_sub_left];ring

lemma pastEnergy (e:E) (P d:ℕ→E) (t:ℕ) (rec:∀i<t,P (i+1)=P i+d i) :
    ‖P t-e‖^2-‖P 0-e‖^2=
      (∑i∈Finset.range t,2*⟪P i,d i⟫)+(∑i∈Finset.range t,(‖d i‖^2-2*⟪e,d i⟫)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have z:=ih (fun i hi=>rec i (by omega))
    rw [Finset.sum_range_succ,Finset.sum_range_succ,rec t (by omega)]
    linarith only [z,heatStep e (P t) (d t)]

end LongTails.Proofs.SeparableLogisticFiniteFace.Five

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def work (x:Fin 5→E) (w:Fin 5→ℝ) : ℝ :=
  ‖dose x w‖^2-2*⟪halfCenter x,dose x w⟫
noncomputable def cost (x:Fin 5→E) (B:ℝ) (t:ℕ) : ℝ := ∑j∈Finset.range t,work x (weight x B (j+1))

lemma paid_sum (x:Fin 5→E) (B:ℝ) (t:ℕ) (j:Fin 5) :
    paid x B (t+1) j=∑i∈Finset.range t,weight x B (i+1) j := by
  induction t with
  | zero => norm_num [paid,coeff,weight,point]
  | succ t ih =>
    rw [Finset.sum_range_succ,←ih];simp only [paid,coeff,Finset.sum_range_succ];ring

lemma bounds (x:Fin 5→E) (B:ℝ) (s:ℕ) :
    0≤co (weight x B s) ∧ co (weight x B s)≤2 ∧
      0≤ho (weight x B s) ∧ ho (weight x B s)≤3 := by
  have a (i:Fin 5):0≤weight x B s i:=Real.sigmoid_nonneg _
  have b (i:Fin 5):weight x B s i≤1:=Real.sigmoid_le_one _
  unfold co ho
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a 0,a 1,a 2,a 3,a 4,b 0,b 1,b 2,b 3,b 4]

lemma co_sum (x:Fin 5→E) (B:ℝ) (t:ℕ) :
    co (paid x B (t+1))=∑i∈Finset.range t,co (weight x B (i+1)) := by
  simp [co,paid_sum,Finset.sum_add_distrib]
lemma ho_sum (x:Fin 5→E) (B:ℝ) (t:ℕ) :
    ho (paid x B (t+1))=∑i∈Finset.range t,ho (weight x B (i+1)) := by
  simp [ho,paid_sum,Finset.sum_add_distrib]
lemma fee (x:Fin 5→E) (U:E) (uc:‖U‖^2≤39/7+1/10^15) (sz:∀j,‖x j‖≤1)
    (sep:∀j,1≤⟪U,x j⟫) (pk:⟪x 0,x 1⟫≤1/10^15) (w:Fin 5→ℝ)
    (pos:∀j,0≤w j) (cap:∀j,w j≤1) :
    work x w≤max 0 (-⟪x 0,x 1⟫)*co w+(ho w)^2+(66668/100000:ℝ)*ho w+co w*ho w := by
  have ec:‖halfCenter x‖^2≤(1+1/10^15)/2:=by
    simp only [halfCenter,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num: (0:ℝ)≤1/2),mul_pow,norm_add_sq_real]
    nlinarith only [pk,pow_le_pow_left₀ (norm_nonneg _) (sz 0) 2,pow_le_pow_left₀ (norm_nonneg _) (sz 1) 2]
  have ge:1≤⟪U,halfCenter x⟫:=by simp only [halfCenter,real_inner_smul_right,inner_add_right];linarith only [sep 0,sep 1]
  have raw (i:Fin 5) : -(64103/100000:ℝ)≤⟪x 0,x i⟫ ∧ -(64103/100000:ℝ)≤⟪x 1,x i⟫ ∧
      -(⟪x 0,x i⟫+⟪x 1,x i⟫)≤66668/100000 := by
    refine ⟨lowerDot U _ _ uc (sz _) (sz _) (sep _) (sep _),lowerDot U _ _ uc (sz _) (sz _) (sep _) (sep _),?_⟩
    have z:=meanDot U (halfCenter x) (x i) uc ec (sz _) ge (sep i)
    simp only [halfCenter,real_inner_smul_left,inner_add_left] at z;linarith only [z]
  apply kineticPrior _ _ _ _ _ _ pos cap (sz _) (sz _) (sz _) (sz _) (sz _)
  intro a ha; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl
  · exact raw 2
  · exact raw 3
  · exact raw 4

lemma pastFee (x:Fin 5→E) (U:E) (B:ℝ) (t:ℕ) (uc:‖U‖^2≤39/7+1/10^15) (sz:∀j,‖x j‖≤1)
    (sep:∀j,1≤⟪U,x j⟫) (pk:⟪x 0,x 1⟫≤1/10^15) :
    let C:=co (paid x B (t+1))
    let H:=ho (paid x B (t+1))
    cost x B t≤max 0 (-⟪x 0,x 1⟫)*C+
      min (3*H) (H^2)+(66668/100000:ℝ)*H+min (3*C) (min (2*H) (C*H)) := by
  dsimp only [cost]
  rw [co_sum,ho_sum]
  apply past
  · intro i _;exact (bounds x B (i+1)).1
  · intro i _;exact (bounds x B (i+1)).2.2.1
  · intro i _;exact (bounds x B (i+1)).2.1
  · intro i _;exact (bounds x B (i+1)).2.2.2
  · intro i _;exact fee x U uc sz sep pk _ (fun _=>Real.sigmoid_nonneg _) (fun _=>Real.sigmoid_le_one _)

lemma accumulated (x:Fin 5→E) (B:ℝ) (t:ℕ) (bp:0<B) :
    ‖point x B (t+1)-halfCenter x‖^2-‖point x B 1-halfCenter x‖^2≤
      cost x B t+(10/B)*t := by
  have f:=pastEnergy (halfCenter x) (fun i=>point x B (i+1)) (fun i=>dose x (weight x B (i+1))) t
    (fun i _=>nextPoint x B (i+1))
  have h (i:ℕ) : 2*⟪point x B (i+1),dose x (weight x B (i+1))⟫≤10/B:=by
    have z:=LongTails.Proofs.SeparableLogisticFiniteFace.heat x bp (i+1)
    simp only [LongTails.Proofs.SeparableLogisticFiniteFace.mix,sumVec,Fintype.card_fin] at z
    norm_num at z
    rw [show (10:ℝ)/B=2*(5/B) by ring];linarith only [z]
  have z:=Finset.sum_le_sum (s:=Finset.range t) (fun i _=>h i)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at z
  change _=(∑i∈Finset.range t,2*⟪point x B (i+1),dose x (weight x B (i+1))⟫)+cost x B t at f
  linarith only [z,f]

end LongTails.Proofs.SeparableLogisticFiniteFace.Five

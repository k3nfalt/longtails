import LongTails.Proofs.SeparableLogisticFourSeedBurn

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRepeatedData LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticFiring LongTails.Proofs.SeparableLogisticHelper
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticLeadBurn
noncomputable section

def lead (r j : ℕ) (i : Fin r) : ℝ := if (i:ℕ)<j then 1 else 0

def aim (a s k : ℝ) (r j : ℕ) (w : Fin r → ℝ) (i : Fin r) : ℝ :=
  (2*w i-2*(1+a)*lead r j i+2*j*a-s)/(3*k)

lemma lead_cases (r j : ℕ) (i : Fin r) : lead r j i=0 ∨ lead r j i=1 := by
  unfold lead; split <;> simp

lemma sum_split {r j : ℕ} (hj : j≤r) (A C : ℝ) :
    (∑ i : Fin r,if (i:ℕ)<j then A else C)=j*A+((r:ℝ)-j)*C := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i<j then A else C) r,Finset.sum_ite,
    Finset.sum_const,Finset.sum_const]
  have h1 : (Finset.range r).filter (fun i => i<j)=Finset.range j := by
    ext i; simp only [Finset.mem_filter,Finset.mem_range]; omega
  have h2 : ((Finset.range r).filter (fun i => ¬ i<j)).card=r-j := by
    have h3 : (Finset.range r).filter (fun i => ¬ i<j)=Finset.Ico j r := by
      ext i; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]; omega
    rw [h3,Nat.card_Ico]
  rw [h1,h2,Finset.card_range,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub hj]

lemma sum_lead {r j : ℕ} (hj : j≤r) : (∑ i,lead r j i)=j := by
  have h := sum_split hj 1 0
  simpa [lead] using h

lemma burn {p : Params} {r k j : ℕ} (index : (Fin r⊕Fin k)≃Fin p.n) (y : Fin r→Point p)
    (h : Point p) (hj : j<r) (hj1 : 1≤j) {a s B V : ℝ} (ap : 0<a)
    (hs : s=1-((r:ℝ)-1)*a) (hs' : 3/4≤s) (bp : 0<B) (vp : 0<V) (va : 24*V≤a)
    (room : (p.n:ℝ)*(2:ℕ)*Real.exp (-(B*(2*V)))≤min (2*V) (Real.exp (-(B*V))))
    (w : Fin r→ℝ) (wl : ∀i,0≤w i) (wr : ∀i,w i≤a/2)
    (gram : ∀l i,⟪y l,y i⟫=column a l i) (cross : ∀i,⟪h,y i⟫=aim a s k r j w i)
    (hk : 0<k) (norm : ‖h‖≤1)
    (cold : 8*V≤(∑i,aim a s k r j w i)+k*‖h‖^2)
    (hot : (∑i,aim a s k r j w i)+k*‖h‖^2+2*∑i,lead r j i*aim a s k r j w i≤ -(8*V)) :
    let x:=normalized index y h
    (∀i,|⟪point x B 3,y i⟫-w i|≤Real.exp (-(B*V))) ∧
      (∀t,1≤t→t≤2→∃i,⟪point x B t,x i⟫≤0) := by
  classical
  intro x
  let W:=point x B
  let e:=lead r j
  let c:=aim a s k r j w
  let A:Finset (Fin p.n):=Finset.univ.filter fun i=>Sum.elim (fun l:Fin r=>(l:ℕ)<j) (fun _=>False) (index.symm i)
  let C:Finset (Fin p.n):=Finset.univ.filter fun i=>Sum.elim (fun _:Fin r=>False) (fun _=>True) (index.symm i)
  have kp : 0<(k:ℝ):=by exact_mod_cast hk
  have jr : (j:ℝ)+1≤r:=by exact_mod_cast hj
  have j1 : (1:ℝ)≤j:=by exact_mod_cast hj1
  have nr : (Fintype.card (Fin p.n):ℝ)=p.n:=by simp
  have ja : (j:ℝ)*a≤1/4:=by nlinarith only [hs,hs',jr,ap]
  have a4 : a≤1/4:=by nlinarith only [ja,j1,ap]
  have v48 : V≤1/96:=by linarith
  have fA : (∑i∈A,x i)=∑l,e l • y l:=by
    rw [Finset.sum_filter,←index.sum_comp]
    simp [x,normalized,Fintype.sum_sum_type,e,lead,ite_smul]
    exact Finset.sum_congr rfl fun l _ => by split_ifs with q <;> simp [q]
  have fC : (∑i∈C,x i)=(k:ℝ) • h:=by
    rw [Finset.sum_filter,←index.sum_comp]
    simp [x,normalized,Fintype.sum_sum_type,Nat.cast_smul_eq_nsmul]
  have yi i : ‖y i‖=1:=by
    have q:=gram i i;rw [real_inner_self_eq_norm_sq] at q;simp only [column,ite_true] at q
    nlinarith only [q,norm_nonneg (y i)]
  have hx i : ‖x i‖≤1:=by
    obtain ⟨z,rfl⟩:=index.surjective i
    cases z with
    | inl i=>simp [x,normalized,yi]
    | inr i=>simpa [x,normalized] using norm
  have rowsum i : (∑l,⟪y l,y i⟫)=s:=by
    have q:=gram_sum a (fun _:Fin r=>(1:ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at q
    simp only [gram];rw [q,hs];ring
  have leadsum i : (∑l,e l*⟪y l,y i⟫)=(1+a)*e i-a*j:=by
    simp only [gram];rw [gram_sum a e i,show (∑l,e l)=j from sum_lead hj.le]
  have first v : ⟪W 1,v⟫=((∑l,⟪y l,v⟫)+k*⟪h,v⟫)/2:=by
    change ⟪point x B 0+∑i,Real.sigmoid (-(B*⟪point x B 0,x i⟫)) • x i,v⟫=_
    simp only [point,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add,
      ←Finset.smul_sum,real_inner_smul_left,sum_inner]
    rw [show (∑i,⟪x i,v⟫)=_ from sum_rows index y h (fun z=>⟪z,v⟫)]
    simp only [nsmul_eq_mul];ring
  let Y:=W 1+∑l,e l • y l
  have s1 i : ⟪W 1,y i⟫=(s+w i-(1+a)*e i+j*a)/3:=by
    rw [first,rowsum,cross];simp only [aim];field_simp;ring
  have h1 : ⟪W 1,h⟫=((∑l,c l)+k*‖h‖^2)/2:=by
    rw [first,real_inner_self_eq_norm_sq]
    simp only [real_inner_comm h,cross,c]
  have s2 i : ⟪Y,y i⟫=(s+w i+2*(1+a)*e i-2*j*a)/3:=by
    simp only [Y,inner_add_left,sum_inner,real_inner_smul_left]
    rw [s1,leadsum];ring
  have h2 : ⟪Y,h⟫=((∑l,c l)+k*‖h‖^2)/2+∑l,e l*c l:=by
    simp only [Y,inner_add_left,sum_inner,real_inner_smul_left]
    rw [h1];simp only [real_inner_comm h,cross,c]
  have s3 i : ⟪Y+(k:ℝ) • h,y i⟫=w i:=by
    rw [inner_add_left,real_inner_smul_left,s2,cross];simp only [aim,e];field_simp;ring
  let E:=Real.exp (-(B*(2*V)))
  have ee : 0<E:=Real.exp_pos _
  have np : 0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have low : (p.n:ℝ)*E+(p.n:ℝ)*E≤2*V:=by
    have q:=room.trans (min_le_left _ _)
    push_cast at q;linarith
  have fin : (p.n:ℝ)*E+(p.n:ℝ)*E≤Real.exp (-(B*V)):=by
    have q:=room.trans (min_le_right _ _)
    push_cast at q;linarith
  have active1 : ∀i∈A,⟪W 1,x i⟫≤ -(2*(2*V)) :=by
    intro i hi;obtain ⟨z,rfl⟩:=index.surjective i
    cases z with
    | inl l=>
      have hl : (l:ℕ)<j:=by simpa [A] using hi
      have el : e l=1:=by simp [e,lead,hl]
      have q:=s1 l;rw [el] at q
      simp only [x,normalized,Equiv.symm_apply_apply,Sum.elim_inl];rw [q]
      nlinarith only [hs,wr l,jr,ap,va]
    | inr l=>simp [A] at hi
  have cold1 : ∀i∉A,2*(2*V)≤⟪W 1,x i⟫ :=by
    intro i hi;obtain ⟨z,rfl⟩:=index.surjective i
    cases z with
    | inl l=>
      have hl : ¬(l:ℕ)<j:=by simpa [A] using hi
      have el : e l=0:=by simp [e,lead,hl]
      have q:=s1 l;rw [el] at q
      simp only [x,normalized,Equiv.symm_apply_apply,Sum.elim_inl];rw [q]
      nlinarith only [hs',wl l,mul_nonneg (show (0:ℝ)≤j by positivity) ap.le,v48]
    | inr l=>
      simp only [x,normalized,Equiv.symm_apply_apply,Sum.elim_inr];rw [h1]
      linarith only [cold]
  have p1:=LongTails.Proofs.SeparableLogisticHotPrefix.dose x hx A (W 1) bp.le (show (0:ℝ)≤2*V by positivity) 1 (by simp [W]) active1 cold1
  rw [fA,nr] at p1
  change ‖W 2-Y‖≤0+(p.n:ℝ)*E at p1
  have active2 : ∀i∈C,⟪Y,x i⟫≤ -(2*(2*V)) := by
    intro i hi;obtain ⟨z,rfl⟩:=index.surjective i
    cases z with
    | inl l=>simp [C] at hi
    | inr l=>
      simp only [x,normalized,Equiv.symm_apply_apply,Sum.elim_inr];rw [h2]
      linarith only [hot]
  have cold2 : ∀i∉C,2*(2*V)≤⟪Y,x i⟫ :=by
    intro i hi;obtain ⟨z,rfl⟩:=index.surjective i
    cases z with
    | inl l=>
      simp only [x,normalized,Equiv.symm_apply_apply,Sum.elim_inl];rw [s2]
      rcases lead_cases r j l with q|q <;> rw [show e l=_ from q] <;>
        nlinarith only [hs',wl l,ja,ap,v48]
    | inr l=>simp [C] at hi
  have p2:=LongTails.Proofs.SeparableLogisticHotPrefix.dose x hx C Y bp.le (show (p.n:ℝ)*E≤2*V by nlinarith only [low,mul_pos np ee]) 2 (show ‖W 2-Y‖≤(p.n:ℝ)*E by linarith) active2 cold2
  rw [fC,nr] at p2
  change ‖W 3-(Y+(k:ℝ) • h)‖≤(p.n:ℝ)*E+(p.n:ℝ)*E at p2
  constructor
  · intro i;rw [←s3 i,←inner_sub_left]
    have b:=abs_real_inner_le_norm (W 3-(Y+(k:ℝ) • h)) (y i)
    rw [yi,mul_one] at b;exact b.trans (p2.trans fin)
  · intro t ht hu
    obtain rfl|rfl : t=1 ∨ t=2:=by omega
    · exact ⟨index (.inl ⟨0,by omega⟩),(active1 _ (by simp [A];omega)).trans (by linarith)⟩
    · have q : 0<k:=hk
      let z:=index (.inr ⟨0,q⟩)
      refine ⟨z,?_⟩
      have nom:=active2 z (by simp [C,z])
      have b:=abs_real_inner_le_norm (W 2-Y) (x z)
      rw [inner_sub_left] at b
      have mu:=mul_le_mul (show ‖W 2-Y‖≤(p.n:ℝ)*E by linarith) (hx z) (norm_nonneg _) (by positivity)
      change ⟪W 2,x z⟫≤0
      nlinarith only [(abs_le.mp b).2,mu,nom,low,ee,mul_pos np ee]

end
end LongTails.Proofs.SeparableLogisticLeadBurn

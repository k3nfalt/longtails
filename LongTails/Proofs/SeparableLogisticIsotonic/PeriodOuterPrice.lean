import LongTails.Proofs.SeparableLogisticIsotonic.PeriodCoarse
namespace LogisticRenewal.Motif.Segments.Groups
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal
variable {a:ℕ→ℝ} {b A M:ℝ} {T:ℕ} (G:Groups a b A M T)
def N:ℕ:=ends G.copies G.J
def ownerG (l:ℕ):ℕ:=owner (ends G.copies) l
def p (l:ℕ):ℝ:=if l<G.N then G.lin (G.ownerG l) else 1
def d (l:ℕ):ℝ:=if l<G.N then Real.sqrt (G.en (G.ownerG l))/G.p l else 1
lemma inside {i:ℕ} (h:i<G.N):G.ownerG i<G.J:=by
  have o:=owner_slot (ends G.copies) (empty _) (increasing _ G.copies_pos) i
  by_contra! no;have el:=(increasing _ G.copies_pos).monotone no
  change ends G.copies G.J≤ends G.copies (owner (ends G.copies) i) at el;change i<ends G.copies G.J at h;omega
lemma pulses (bp:0<b) (ba:b≤A) (mn:0≤M) (bd:∀i<T,0≤a i ∧ a i≤A) (i:ℕ):
    0<G.p i ∧ 1/2≤G.d i ∧ G.d i≤1:=by
  by_cases h:i<G.N
  · have c:=G.cell bp ba mn bd _ (G.inside h)
    rw [p,ite_eq_left h,d,ite_eq_left h,p,ite_eq_left h]
    refine ⟨c.1,(le_div_iff₀ c.1).mpr ?_,(div_le_one c.1).mpr ?_⟩
    · nlinarith only [c.2.2.2.2.2.1,Real.sq_sqrt c.2.1.le,Real.sqrt_nonneg (G.en (G.ownerG i)),c.1]
    · nlinarith only [c.2.2.2.2.2.2.1,Real.sq_sqrt c.2.1.le,Real.sqrt_nonneg (G.en (G.ownerG i)),c.1]
  · norm_num [p,d,h]
lemma costs (bp:0<b) (ba:b≤A) (mn:0≤M) (bd:∀i<T,0≤a i ∧ a i≤A) (i:ℕ) (h:i<G.N):
    pulseEnergy G.p G.d i=G.en (G.ownerG i):=by
  have pp:0<G.p i:=(G.pulses bp ba mn bd i).1
  have eq:G.p i*G.d i=Real.sqrt (G.en (G.ownerG i)):=by rw [d,ite_eq_left h];field_simp
  rw [pulseEnergy,eq,Real.sq_sqrt (G.cell bp ba mn bd _ (G.inside h)).2.1.le]

lemma fees {c:ℝ} (bp:0<b) (ba:b≤A) (mn:0≤M) (cn:0≤c) (fn:0≤G.fee) (bd:∀i<T,0≤a i ∧ a i≤A)
    (cert:∀j≤T,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→∑i∈Finset.range j,contact (a i*v i)≤c):
    tests G.p (pulseEnergy G.p G.d) 0 G.N (G.fee+4):=by
  have cp:=G.cell bp ba mn bd
  let sel j:=G.sel j=true
  have all:=complete (J:=G.J) sel G.oldK G.copies a G.lin G.en bp cn fn G.kp G.copies_pos
     (fun j hj=>(cp j hj).2.1.le) (fun j hj=>(cp j hj).2.2.1)
     (fun j hj=>(cp j hj).2.2.2.1) (fun j hj=>(cp j hj).2.2.2.2.1)
     (fun j hj=>cert _ (((increasing _ G.kp).monotone hj).trans G.stop)) G.cheap
     (fun j hj hit=>⟨by simp [copies,show G.sel j=true from hit],(cp j hj).2.1,by linarith only [(cp j hj).2.2.2.2.2.1]⟩)
     (fun j hj no=>G.next_sel j hj (Bool.eq_false_of_not_eq_true no))
  intro l lh v vp vm
  let j:=G.ownerG l
  have jb:j<G.J:=G.inside lh
  let u:=ends G.copies
  have range:u j≤l ∧ l<u (j+1):=owner_slot u (empty _) (increasing _ G.copies_pos) l
  let z:=l-u j
  have exactL:u j+z=l:=by dsimp only [z];omega
  have block (t i:ℕ) (lt:t<G.J) (uLt:i<G.copies t): (G.p (u t+i),pulseEnergy G.p G.d (u t+i))=(G.lin t,G.en t):=by
    have ub:u t+i<u (t+1):=by change u t+i<ends G.copies (t+1);rw [next];exact Nat.add_lt_add_left uLt _
    have under:u t+i<G.N:=ub.trans_le ((increasing _ G.copies_pos).monotone lt)
    have ow:G.ownerG (u t+i)=t:=owner_at u (empty _) (increasing _ G.copies_pos) (Nat.le_add_right ..) ub
    rw [G.costs bp ba mn bd _ under,p,ite_eq_left under,ow]
  have pref:(∑t∈Finset.range (u j),value (G.p t) (pulseEnergy G.p G.d t) (v t))=expense G.copies G.lin G.en v j:=by
    rw [←join,expense];apply Finset.sum_congr rfl;intro h hh;apply Finset.sum_congr rfl;intro i hi
    have eq:=block h i ((Finset.mem_range.mp hh).trans jb) (Finset.mem_range.mp hi)
    exact congrArg (fun x:ℝ×ℝ=>value x.1 x.2 _) eq
  have cap:z≤G.copies j:=by
    have r:=range.2;change l<ends G.copies (j+1) at r;rw [next] at r;change l-ends G.copies j≤G.copies j;omega
  have rest:(∑t∈Finset.range z,value (G.p (u j+t)) (pulseEnergy G.p G.d (u j+t)) (v (u j+t)))=
      ∑t∈Finset.range z,value (G.lin j) (G.en j) (v (u j+t)):=by
    apply Finset.sum_congr rfl;intro t ht;have eq:=block j t jb ((Finset.mem_range.mp ht).trans_le cap)
    exact congrArg (fun x:ℝ×ℝ=>value x.1 x.2 _) eq
  simp only [Nat.zero_add];rw [←exactL,Finset.sum_range_add,pref,rest]
  by_cases h:z=0
  · simpa [h] using all j jb.le v vp vm
  · apply middle G.copies G.lin G.en v vm vp j z (Nat.pos_of_ne_zero h) cap (cp _ jb).2.1.le (all j jb.le) (all _ jb)
end
end LogisticRenewal.Motif.Segments.Groups

import LongTails.Proofs.SeparableLogisticIsotonic.PeriodGap
import LongTails.Proofs.SeparableLogisticIsotonic.PoolOrbit
namespace LogisticRenewal.Motif.Segments
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal
structure Groups (a:ℕ→ℝ) (b A M:ℝ) (T:ℕ) where
  oldK : ℕ→ℕ
  J : ℕ
  sel : ℕ→Bool
  kp : ∀j,0<oldK j
  stop : ends oldK J≤T
  fee : ℝ
  cheap : ∀j<J,sel j=true → past a (ends oldK j) (1/b)≤fee
  next_sel : ∀j<J,sel j=false→j+1<J ∧ sel (j+1)=true
  dona : ℕ→ℝ
  donor : ∀j<J,b≤dona j ∧ dona j≤total a (ends oldK j) (oldK j)
  reserve : ∀j<J,sel j=true→
    (∑i∈Finset.range (oldK j),(a (ends oldK j+i))^2)≤dona j*(total a (ends oldK j) (oldK j)) ∧
    M≤8*(total a (ends oldK j) (oldK j)-dona j)
namespace Groups
variable {a:ℕ→ℝ} {b A M:ℝ} {T:ℕ}
variable (G:Groups a b A M T)
def S (j:ℕ):ℝ:=total a (ends G.oldK j) (G.oldK j)
def V (j:ℕ):ℝ:=∑i∈Finset.range (G.oldK j),(a (ends G.oldK j+i))^2
def copies (j:ℕ):ℕ:=if G.sel j then 1 else repeats A (G.S j)
def lin (j:ℕ):ℝ:=64*G.S j/G.copies j
def en (j:ℕ):ℝ:=if G.sel j then energy (G.S j) (G.V j) b else (G.lin j)^2
lemma copies_pos (j:ℕ):0<G.copies j:=by cases h:G.sel j <;> simp [copies,h,repeats]
lemma ends_le (j:ℕ) (h:j<G.J):ends G.oldK j+G.oldK j≤T:=by
  rw [←next];exact ((increasing _ G.kp).monotone h).trans G.stop
lemma cell (bp:0<b) (ba:b≤A) (mn:0≤M) (bound:∀i<T,0≤a i ∧ a i≤A) (j:ℕ) (hj:j<G.J):
  0<G.lin j ∧ 0<G.en j ∧ G.lin j≤G.en j/(64*b) ∧
    (G.copies j:ℝ)*G.lin j=64*G.S j ∧ 64^2*G.V j ≤ (G.copies j:ℝ)*G.en j ∧
    (G.lin j)^2/4≤G.en j ∧ G.en j≤(G.lin j)^2 ∧
    (G.sel j=true → G.en j+M^2≤(G.lin j-M)^2 ∧ 7*M≤G.lin j-M):=by
  obtain ⟨d,ds⟩:=G.donor j hj
  change G.dona j≤G.S j at ds
  have bs:b≤G.S j:=d.trans ds
  have sp:0<G.S j:=bp.trans_le bs
  have vn:0≤G.V j:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have upper:=G.ends_le j hj
  have unit(i:ℕ) (hi:i∈Finset.range (G.oldK j)):=bound (ends G.oldK j+i) (by have q:=Finset.mem_range.mp hi;omega)
  have va:G.V j≤A*G.S j:=by
    unfold V S total;rw [Finset.mul_sum];apply Finset.sum_le_sum;intro i hi
    nlinarith only [mul_nonneg (unit i hi).1 (sub_nonneg.mpr (unit i hi).2)]
  have vs:G.V j≤(G.S j)^2:=by
    have le i (hi:i∈Finset.range (G.oldK j)):a (ends G.oldK j+i)≤G.S j:=Finset.single_le_sum (fun i hi=>(unit i hi).1) hi
    have e:=Finset.sum_le_sum (s:=Finset.range (G.oldK j)) (fun i hi=>mul_le_mul_of_nonneg_right (le i hi) (unit i hi).1)
    simpa only [V,S,total,←pow_two,←Finset.mul_sum] using e
  have mp:0<(G.copies j:ℝ):=by exact_mod_cast G.copies_pos j
  have linPos:0<G.lin j:=div_pos (mul_pos (by norm_num) sp) mp
  have eq:(G.copies j:ℝ)*G.lin j=64*G.S j:=by unfold lin;field_simp
  refine ⟨linPos,?_⟩
  cases s:G.sel j with
  | false=>
    have count:G.copies j=repeats A (G.S j):=by simp [copies,s]
    obtain ⟨_one,_num,minim,maxim,quad⟩:=repeat_bounds bp ba bs vs va
    rw [←count] at minim quad
    have low:64*b≤G.lin j:=by unfold lin;nlinarith only [mul_le_mul_of_nonneg_left minim (show 0≤(64:ℝ) by norm_num),show 64*(G.S j/G.copies j)=64*G.S j/G.copies j by ring]
    have e:G.en j=(G.lin j)^2:=by simp [en,s]
    refine ⟨e ▸ sq_pos_of_pos linPos,?_,eq,?_,?_,e.le,by simp⟩
    · rw [e];apply (le_div_iff₀ (by positivity)).mpr;nlinarith only [mul_nonneg linPos.le (sub_nonneg.mpr low)]
    · rw [e];apply (mul_le_mul_iff_left₀ mp).mp
      nlinarith only [quad,congrArg (fun x:ℝ=>x^2) eq]
    · rw [e];nlinarith only [sq_nonneg (G.lin j)]
  | true=>
    obtain ⟨cap,small⟩:=G.reserve j hj s
    change G.V j≤G.dona j*G.S j at cap
    change M≤8*(G.S j-G.dona j) at small
    have one:G.copies j=1:=by simp [copies,s]
    have val:G.lin j=64*G.S j:=by simp [lin,one]
    have xl:G.en j=energy (G.S j) (G.V j) b:=by simp [en,s]
    obtain ⟨pos,quadr,clip,exp,rect⟩:=selected bp d ds vn cap mn small (sq_nonneg M) le_rfl
    have enP:0<G.en j:=by rw [xl,energy];positivity
    rw [val,xl,one];push_cast;simp only [one_mul]
    have qq:0<energy (G.S j) (G.V j) b:=xl ▸ enP
    refine ⟨qq,?_,trivial,quadr,?_,?_,fun _=>⟨rect,?_⟩⟩
    · apply (le_div_iff₀ (by positivity)).mpr;exact (div_le_div_iff₀ qq (by positivity)).mp clip |>.trans_eq (one_mul _)
    · linarith only [(div_le_iff₀ qq).mp exp]
    · nlinarith only [rect,mul_nonneg (show 0≤64*G.S j by positivity) mn]
    · have m8:M≤8*G.S j:=by linarith only [small,d,bp]
      linarith only [m8]
end Groups
end
end LogisticRenewal.Motif.Segments

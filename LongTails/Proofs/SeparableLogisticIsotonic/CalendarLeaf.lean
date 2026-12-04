import LongTails.Proofs.SeparableLogisticIsotonic.CalendarCalibration
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodFine

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarLeaf
noncomputable section
open LogisticRenewal.Motif LogisticRenewal.Period CalendarTrace
open scoped RealInnerProductSpace
variable {p d:ℕ→ℝ} {n:ℕ} {C:ℝ} (X:FiniteBank p d 0 (n+1) C)

abbrev Label (n:ℕ) := Fin (n+1)
abbrev Ambient (E:Type*) (n:ℕ) := WithLp 2 (E × WithLp 2 (Space (n+1) × Space (n+1)))
def chart (x:X.E) (v w:Space (n+1)) : Ambient X.E n := combine x (combine v w)

lemma dot_chart (x y:X.E) (a b v w:Space (n+1)) :
    ⟪chart X x a b,chart X y v w⟫=⟪x,y⟫+⟪a,v⟫+⟪b,w⟫:=by simp only [chart,dot];ring

def atTime (n t:ℕ) : Option (Label n) := if h:t<n+1 then some ⟨t,h⟩ else none

lemma time_val (j:Label n) : atTime n j=some j:=by simp [atTime,j.isLt]
lemma time_end : atTime n (n+1)=none:=by simp [atTime]
lemma time_next (j:Label n) : atTime n (j.val+1)=next j:=rfl

variable (α δ G:ℝ)
local notation "P" => (fun i:Label n=>p i)
local notation "f" => flag P G
def row (j:Label n) := chart X (α • X.r j) (EuclideanSpace.single j δ) ((p j)⁻¹ • (f (next j)-f (some j)))
def pos (t:ℕ) := chart X (α • X.pos t) (full P δ t) (f (atTime n t)-f (some 0))
def axis := chart X (α⁻¹ • X.u) 0 0

lemma origin : pos X α δ G 0=0:=by
  simp only [pos,X.origin,smul_zero,private_zero,show atTime n 0=some 0 from time_val 0,sub_self];rfl

lemma moves (j:Label n) (pp:0<p j) :
    pos X α δ G (j.val+1)=pos X α δ G j+p j • row X α δ G j :=by
  have a:=X.evolves j j.isLt
  simp only [Nat.zero_add] at a
  have b: f (next j)-f (some 0) = (f (some j)-f (some 0))+p j • ((p j)⁻¹ • (f (next j)-f (some j))):=by
    rw [smul_smul,mul_inv_cancel₀ pp.ne',one_smul];abel
  have h:α • X.pos (j.val+1)=α • X.pos j + p j • (α • X.r j):=by rw [a,smul_add,smul_comm]
  simp only [pos,time_next,time_val,row,h,private_next,b]
  rfl

lemma separates (an:α≠0) (j:Label n) : ⟪axis X α,row X α δ G j⟫=1:=by
  simp only [axis,row,dot_chart,real_inner_smul_left,real_inner_smul_right,X.separates j j.isLt,
    inner_zero_left,add_zero,mul_one,mul_inv_cancel₀ an]

lemma gap (j:Label n) {t:ℕ} (ht:t≤n+1) (away:t≠j.val) (pp:∀i,0<p i) (gn:0≤G) (dn:0≤δ):
    G≤⟪pos X α δ G t,row X α δ G j⟫-⟪pos X α δ G j,row X α δ G j⟫:=by
  have dif:atTime n t≠some j:=by
    unfold atTime;split <;> simp_all [Fin.ext_iff]
  have cold:=flag_away P G j (atTime n t) (next j) dif
  have hot:=flag_spend P gn (fun i=>pp i) j (next j) (next_diff _)
  have old:=X.supports j j.isLt t ht
  have main:=mul_nonneg (sq_nonneg α) old
  have priv:=private_nonneg P (fun i=>pp i) dn t j
  simp only [pos,row,dot_chart,time_val,real_inner_smul_right,real_inner_smul_left,inner_sub_left,
    X.contact j j.isLt,mul_zero,private_own,zero_add,hot]
  have eq:(p j)⁻¹ * (G*p j)=G:=by field_simp [(pp _).ne']
  nlinarith only [main,priv,eq,mul_nonneg (inv_pos.mpr (pp j)).le cold]

lemma terminal_original (pp:∀i,0<p i) (unit:∀i≤n,d i=1)
    (large:2*(∑i∈Finset.range n,p i)≤p n) {k:ℕ} (hk:k≤n):
    (p n)^2/2≤⟪X.pos (n+1)-X.pos k,X.pos (n+1)⟫:=by
  have norm1 (i:ℕ) (hi:i≤n):‖X.r i‖=1:=by
    have h:=X.exact_radius i (Nat.lt_succ_of_le hi)
    rw [Nat.zero_add,unit _ hi,real_inner_self_eq_norm_sq] at h
    nlinarith only [h,norm_nonneg (X.r i)]
  have bounded (i:ℕ) (hi:i≤n):‖X.pos i‖≤∑t∈Finset.range i,p t:=by
    induction i with
    | zero=>simp [X.origin]
    | succ i ih=>
      rw [X.evolves i (by omega),Nat.zero_add,Finset.sum_range_succ]
      apply (norm_add_le ..).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pp i),norm1 i (by omega),mul_one]
      linarith only [ih (by omega)]
  have energy: ‖X.pos (n+1)‖^2=‖X.pos n‖^2+(p n)^2:=by
    rw [X.evolves n (by omega),Nat.zero_add,norm_add_sq_real,real_inner_smul_right,
      X.contact n (by omega),norm_smul,Real.norm_eq_abs,abs_of_pos (pp _),norm1 n le_rfl];ring
  have small: p n ≤ ‖X.pos (n+1)‖:=by nlinarith only [energy,sq_nonneg ‖X.pos n‖, norm_nonneg (X.pos (n+1)),pp n]
  have kth:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun i _ _=>(pp i).le)
  rw [inner_sub_left,real_inner_self_eq_norm_sq]
  nlinarith only [real_inner_le_norm (X.pos k) (X.pos (n+1)),mul_le_mul_of_nonneg_right
    (show 2*‖X.pos k‖≤‖X.pos (n+1)‖ by linarith only [bounded k hk, kth, large,small])
    (norm_nonneg (X.pos (n+1))),energy,sq_nonneg ‖X.pos n‖]

lemma terminal (pp:∀i,0<p i) (unit:∀i≤n,d i=1)
    (large:2*(∑i∈Finset.range n,p i)≤p n) {k:ℕ} (hk:k≤n) :
    α^2*(p n)^2/2 ≤ ⟪pos X α δ G (n+1)-pos X α δ G k,pos X α δ G (n+1)⟫:=by
  have h:=terminal_original X pp unit large hk
  have priv:=private_terminal P δ k
  have flagpos:=flag_nonneg P G (atTime n k) (some 0)
  rw [inner_sub_left] at h ⊢
  simp only [pos,dot_chart,time_end,show f none=0 from rfl,zero_sub,inner_neg_left,
    inner_neg_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg α),priv,flagpos]

def event (n k:ℕ) : Label n := ⟨min k n,by omega⟩

def leaf (an:α≠0) (dn:0≤δ) (gn:0≤G) (pp:∀i,0<p i) (unit:∀i≤n,d i=1)
    (large:2*(∑i∈Finset.range n,p i)≤p n) : CalendarTrace.Trace (Label n) (Ambient X.E n) where
  length:=n+1
  event:=event n
  row:=row X α δ G
  dose:=P
  threshold j:=⟪pos X α δ G j,row X α δ G j⟫
  pos:=pos X α δ G
  axis:=axis X α
  last:=Fin.last n
  gap:=G
  slack:=α^2*(p n)^2/2
  nonempty:=Nat.zero_lt_succ n
  origin:=origin X α δ G
  positive j:=pp j
  sep:=separates X α δ G an
  endEvent k hk:=by simp only [event,Fin.ext_iff,Fin.val_last,min_eq_left (Nat.le_of_lt_succ hk)];omega
  move k hk:=by
    simpa only [event,min_eq_left (Nat.le_of_lt_succ hk)] using (moves X α δ G (⟨k,hk⟩:Label n) (pp _))
  active k hk:=by simp only [event,min_eq_left (Nat.le_of_lt_succ hk)]
  inactive k hk i other:=gap X α δ G i hk.le (by
    intro eq
    apply other
    exact Fin.ext (eq.symm.trans (min_eq_left (Nat.le_of_lt_succ hk)).symm)) pp gn dn
  post i:=gap X α δ G i le_rfl (Nat.ne_of_gt i.isLt) pp gn dn
  terminal k hk:=terminal X α δ G pp unit large (Nat.le_of_lt_succ hk)

lemma cost : ‖axis X α‖^2=C/α^2:=by
  rw [←real_inner_self_eq_norm_sq,axis,dot_chart,real_inner_smul_left,real_inner_smul_right,X.cost]
  simp [div_eq_inv_mul,pow_two,mul_assoc]

lemma radius (j:Label n) (pp:∀i,0<p i) (gn:0≤G):
    ‖row X α δ G j‖^2=α^2*(d j)^2+δ^2+G*(p j+(next j).elim 0 P)/(p j)^2:=by
  have tag:=tag_cost P gn (fun i=>pp i) j (next j) (next_diff _)
  rw [←real_inner_self_eq_norm_sq,row,dot_chart,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right,X.exact_radius j j.isLt,Nat.zero_add,
    real_inner_self_eq_norm_sq (flag _ _ _-flag _ _ _),tag,EuclideanSpace.inner_single_left]
  simp only [PiLp.single_eq_same,starRingEnd_apply,star_trivial]
  ring

lemma interpolate (an:α≠0) (dp:0<δ) (gn:0≤G) (pp:∀i,0<p i) (unit:∀i≤n,d i=1)
    (large:2*(∑i∈Finset.range n,p i)≤p n) :
    Calibration (leaf X α δ G an dp.le gn pp unit large) (Real.sqrt (n+1)/δ):=by
  constructor
  intro x K kn xb
  let y:=tab (fun i=>x i/δ)
  refine ⟨chart X 0 y 0,?_,?_,?_⟩
  · intro i
    change ⟪chart X 0 y 0,row X α δ G i⟫=x i
    rw [row,dot_chart,inner_zero_left,inner_zero_left,zero_add,add_zero,single_read,div_mul_cancel₀ _ dp.ne']
  · change ⟪chart X 0 y 0,axis X α⟫=0
    simp only [axis,dot_chart,inner_zero_left,inner_zero_right,add_zero]
  · have bound i: (x i/δ)*(x i/δ)≤K^2/δ^2:=by
      rw [←pow_two,div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x i)) (xb i) 2
    have sq:‖chart X 0 y 0‖^2≤(n+1)*K^2/δ^2:=by
      rw [←real_inner_self_eq_norm_sq,dot_chart,inner_zero_left,inner_zero_left,zero_add,add_zero,tab_dot]
      apply (Finset.sum_le_sum (fun i _=>bound i)).trans_eq
      simp [mul_div_assoc]
    have sn:0≤(n:ℝ)+1:=by positivity
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,div_pow,Real.sq_sqrt sn];convert sq using 1; ring

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarLeaf

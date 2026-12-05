import LongTails.Proofs.SeparableLogisticShiftedBurn
import LongTails.Proofs.SeparableLogisticNestedPair.FiveBurn
import LongTails.Proofs.SeparableLogisticNestedPair.FiveCalibration
namespace LongTails.Proofs.SeparableLogisticNestedPair.Startup
open LongTails.Proofs.SeparableLogisticMixedBurn LongTails.Proofs.SeparableLogisticShiftedBurn
def tight (N:ℤ) (x:State):Prop:=x.u=x.v ∨ x.u-x.v≤113*x.v-107*N+1
def value (N e:ℤ) (x:State):ℤ:=e*(95*N-8)+17*x.v-16*x.u-8*x.t
def next (N e:ℤ) (x:State):ℤ:=e+(if value N e x<0 then 1 else 0)-(if x.t=1 then 1 else 0)
def prepared (N e:ℤ) (x:State):Prop:=-1≤e ∧ e≤1 ∧
  (x.v=N→7*N-2≤x.u→0≤e) ∧ (x.v=N→7*N≤x.u→e=1)
lemma tightNext {N:ℤ} {x:State} (h:tight N x):tight N (advance N x):=by
  dsimp only [tight] at h
  by_cases t:x.t=1 <;> by_cases d:x.t= -3 <;> by_cases i:index N x<0 <;>
    simp only [advance,tight,t,d,i,ite_true,ite_false,show ¬(-3:ℤ)=1 by decide] <;> dsimp only [index] at i <;> omega
lemma sign {N e:ℤ} {x:State} (hn:100≤N) (h:Good N x) (ti:tight N x) (odd:Odd N) (ev:-1≤e ∧ e≤1)
    (live:¬terminal N x):
    value N e x≠0 ∧ (e= -1→value N e x<0) ∧ (e=1→0<value N e x):=by
  obtain ⟨rs,v1,vN,uv,cap,⟨k,hk⟩,_,endv⟩:=h
  obtain ⟨j,hj⟩:=odd
  unfold terminal at live
  dsimp only [tight] at ti
  have ea:e= -1 ∨ e=0 ∨ e=1:=by omega
  rcases ea with rfl|rfl|rfl <;> dsimp only [value] <;> simp only [neg_one_mul,one_mul,zero_mul] <;> omega
lemma preparedNext {N e:ℤ} {x:State} (hn:100≤N) (h:Good N x) (ti:tight N x) (odd:Odd N)
    (p:prepared N e x) (live:¬terminal N x):
    prepared N (next N e x) (advance N x):=by
  have sg:=sign hn h ti odd ⟨p.1,p.2.1⟩ live
  have at0:e=0→x.v=N→7*N-2≤x.u→value N e x<0:=by
    intro he hv hu;rw [he];dsimp only [value];simp only [zero_mul]
    have rs:=h.1;omega
  obtain ⟨lo,up,end1,end2⟩:=p
  obtain ⟨rs,v1,vN,uv,cap,_,_,endv⟩:=h
  dsimp only [tight] at ti
  by_cases t:x.t=1 <;> by_cases d:x.t= -3 <;> by_cases i:index N x<0 <;> by_cases sg':value N e x<0 <;>
    simp only [prepared,advance,next,t,d,i,sg',ite_true,ite_false,show ¬(-3:ℤ)=1 by decide] <;> dsimp only [index] at i <;> omega
noncomputable section
def bias (N:ℤ) (K r s:ℝ):=(32*K-8*(r+s))/(95*(N:ℝ)-8)
def read (N e:ℤ) (K r s:ℝ) (x:State):=
  2*K*(e:ℝ)+(bias N K r s)/16*(17*(x.v:ℝ)-16*(x.u:ℝ)-8*(x.t:ℝ))+
    ((r-s)/2)*((x.v:ℝ)/(N:ℝ))
lemma splitRead {N e:ℤ} (hn:100≤N) (K r s:ℝ) (x:State):
    read N e K r s x=(bias N K r s)/16*(value N e x:ℝ)+(e:ℝ)*(r+s)/2+
      ((r-s)/2)*((x.v:ℝ)/(N:ℝ)):=by
  have n:(100:ℝ)≤(N:ℝ):=by exact_mod_cast hn
  have nz:95*(N:ℝ)-8≠0:=by linarith only [n]
  dsimp only [read,bias,value];push_cast;field_simp [nz];ring
lemma terminalRead {N:ℤ} (hn:100≤N) (K r s:ℝ) (i:State) (stop:terminal N i):
    read N 1 K r s i=r:=by
  obtain ⟨t,u,v⟩:=stop
  have n:(100:ℝ)≤(N:ℝ):=by exact_mod_cast hn
  have nz:(N:ℝ)≠0:=by linarith only [n]
  rw [splitRead hn];simp [value,t,u,v,div_self nz];ring
lemma safeRead {N e:ℤ} {K r s:ℝ} {x:State} (hn:100≤N) (good:Good N x) (_ti:tight N x) (_odd:Odd N) (ev:-1≤e ∧ e≤1)
    (_live:¬terminal N x) (rn:0≤r) (sn:0≤s) (bp:0<bias N K r s)
    (rp:64*r≤bias N K r s) (sp:64*s≤bias N K r s):
    (value N e x<0 → read N e K r s x≤ -(bias N K r s)/32) ∧
    (0<value N e x → (bias N K r s)/32≤read N e K r s x):=by
  have n:(100:ℝ)≤(N:ℝ):=by exact_mod_cast hn
  have np:0<(N:ℝ):=by linarith only [n]
  have nn:0≤(x.v:ℝ):=by exact_mod_cast (show 0≤x.v by linarith only [good.2.1])
  have vn:(x.v:ℝ)≤(N:ℝ):=by exact_mod_cast good.2.2.1
  have d:(x.v:ℝ)/(N:ℝ)∈Set.Icc (0:ℝ) 1:=⟨div_nonneg nn np.le,(div_le_one np).mpr vn⟩
  have ec:(e:ℝ)∈Set.Icc (-1:ℝ) 1:=by constructor <;> exact_mod_cast (by omega: _)
  have em:|(e:ℝ)*(r+s)/2|≤(r+s)/2:=by
    rw [abs_div,abs_mul,abs_of_nonneg (add_nonneg rn sn),abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (add_nonneg rn sn) (abs_le.mpr ec)) (by norm_num)
  have dm:|((r-s)/2)*((x.v:ℝ)/(N:ℝ))|≤(max r s)/2:=by
    rw [abs_mul,abs_of_nonneg d.1];apply (mul_le_of_le_one_right (abs_nonneg _) d.2).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];gcongr;apply abs_le.mpr;constructor <;> linarith only [le_max_left r s,le_max_right r s,rn,sn]
  have ms:max r s≤bias N K r s/64:=max_le (by linarith only [rp]) (by linarith only [sp])
  rw [splitRead hn];constructor
  · intro h
    have he:(value N e x:ℝ)≤ -1:=by exact_mod_cast (show value N e x≤ -1 by omega)
    have ha:=mul_le_mul_of_nonneg_left he (div_nonneg bp.le (by norm_num : (0:ℝ)≤16))
    apply (add_le_add (add_le_add ha (abs_le.mp em).2) (abs_le.mp dm).2).trans
    linarith only [rp,sp,ms,bp]
  · intro h
    have he:(1:ℝ)≤(value N e x:ℝ):=by exact_mod_cast (show 1≤value N e x by omega)
    have ha:=mul_le_mul_of_nonneg_left he (div_nonneg bp.le (by norm_num : (0:ℝ)≤16))
    apply le_trans _ (add_le_add (add_le_add ha (abs_le.mp em).1) (abs_le.mp dm).1)
    linarith only [rp,sp,ms,bp]

def integerState (N : ℤ) (j : ℕ) := (advance N)^[j] ⟨-1,1,1⟩
def excess (N : ℤ) : ℕ→ℤ
  | 0 => 0
  | j+1 => next N (excess N j) (integerState N j)

lemma integer_succ (N : ℤ) (j : ℕ) : integerState N (j+1)=advance N (integerState N j) :=
  Function.iterate_succ_apply' ..

lemma chart {N : ℤ} (hn : 100≤N) (odd : Odd N) {b : ℕ}
    (live : ∀i<b,Good N (integerState N i) ∧ ¬terminal N (integerState N i)) :
    ∀ i≤b,tight N (integerState N i) ∧ prepared N (excess N i) (integerState N i) := by
  intro i
  induction i with
  | zero =>
    intro _
    change tight N ⟨-1,1,1⟩ ∧ prepared N 0 ⟨-1,1,1⟩
    simp [tight,prepared];omega
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    have v := live i (by omega)
    rw [integer_succ,excess]
    exact ⟨tightNext h.1,preparedNext hn v.1 h.1 odd h.2 v.2⟩

lemma end_excess {N : ℤ} (hn : 100≤N) (odd : Odd N) {b : ℕ}
    (live : ∀i<b,Good N (integerState N i) ∧ ¬terminal N (integerState N i))
    (term : terminal N (integerState N b)) : excess N b=1 :=
  (chart hn odd live b le_rfl).2.2.2.2 term.2.2 (le_of_eq term.2.1.symm)

def stepWeights (N e : ℤ) (x : State) : Fin 5→ℝ :=
  ![if x.t=1 then 0 else 1,
    if x.t=1 ∨ x.t= -1 ∧ index N x<0 then 1 else 0,
    if x.t=1 then 1 else 0,
    if value N e x<0 then 1 else 0,if value N e x<0 then 1 else 0]

lemma actualCounts {N : ℤ} {x : State} (e : ℤ) (ok : Good N x) (i : Fin 5) :
    FiveGram.burnWeights (advance N x) (next N e x) i =
    FiveGram.burnWeights x e i+stepWeights N e x i := by
  rcases ok.1 with ht|ht|ht <;> by_cases sg : value N e x<0 <;> by_cases idx : index N x<0 <;>
    fin_cases i <;> simp [FiveGram.burnWeights,advance,next,stepWeights,ht,sg,idx] <;> ring

lemma calibratedBias {N : ℤ} (hn : 100≤N) {y z : ℝ} (yn : 0≤y) (zn : 0≤z) (K : ℝ) :
    let v := FiveGram.ratio N y z
    let b := K*v
    bias N K (b*y) (b*z)=b := by
  have n : (100:ℝ)≤N := by exact_mod_cast hn
  have nz : 95*(N:ℝ)-8 ≠ 0 := by linarith
  have pos : 95*(N:ℝ)-8+8*(y+z) ≠ 0 := by linarith
  dsimp [bias,FiveGram.ratio]
  field_simp
  ring

lemma rowPair {N : ℤ} (hn : 100≤N) {y z K : ℝ} (yn : 0≤y) (zn : 0≤z)
    (x : State) (e : ℤ) :
    let v := FiveGram.ratio N y z
    let b := K*v
    let coeff := FiveGram.burnWeights x e
    let Y := FiveGram.meanRaw K v (-2+25*v/8) coeff
    let F := FiveGram.fastRaw K (b*(y-z)/N) coeff
    Y+F=read N e K (b*y) (b*z) x ∧ Y-F=read N e K (b*z) (b*y) x := by
  intro v b coeff Y F
  have h := calibratedBias hn yn zn K
  change bias N K (b*y) (b*z)=b at h
  have h' : bias N K (b*z) (b*y)=b := by simpa only [bias,add_comm (b*z) (b*y)] using h
  dsimp only [Y,F,coeff]
  rw [FiveGram.burnMean,FiveGram.burnFast,read,read,h,h']
  dsimp only [b]
  constructor <;> ring

end
end LongTails.Proofs.SeparableLogisticNestedPair.Startup

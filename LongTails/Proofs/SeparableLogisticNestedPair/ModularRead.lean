import LongTails.Proofs.SeparableLogisticNestedPair.ModularBurn
import LongTails.Proofs.SeparableLogisticNestedPair.BurnScale

namespace LongTails.Proofs.SeparableLogisticNestedPair.ModularRead
open SeparableLogisticMixedBurn (Good State terminal)
open ModularBurn (period phase residue tracked)
noncomputable section

def M (N:ℤ) : ℤ := BurnScale.factor (N:ℝ)
def value (N e:ℤ) (x:State):=residue N (M N) e x
def excess (N:ℤ) (j:ℕ):=ModularBurn.counter N (M N) j
def stepWeights (N e:ℤ) (x:State):Fin 5→ℝ :=
  ![if x.t=1 then 0 else 1,if x.t=1 ∨ x.t= -1 ∧ SeparableLogisticShiftedBurn.index N x<0 then 1 else 0,
    if x.t=1 then 1 else 0,if value N e x<0 then 1 else 0,if value N e x<0 then 1 else 0]

lemma factorBounds {N:ℤ} (hn:100≤N) : 0<M N ∧ 100*M N<period N := by
  have h:=BurnScale.bounds (N:=(N:ℝ)) (by exact_mod_cast hn)
  have v:(M N:ℝ)=(BurnScale.factor (N:ℝ):ℝ):=by dsimp only [M];push_cast;rfl
  have m:0<M N:=by dsimp only [M];exact_mod_cast BurnScale.positive (N:ℝ)
  have q:(100:ℝ)*(M N:ℝ)≤N:=by rw [v];linarith only [h.2.2.2]
  have q':100*M N≤N:=by exact_mod_cast q
  exact ⟨m,by dsimp [period];omega⟩

lemma actualCounts {N:ℤ} {x:State} (e:ℤ) (ok:Good N x) (i:Fin 5) :
    FiveGram.burnWeights (SeparableLogisticShiftedBurn.advance N x) (ModularBurn.next N (M N) e x) i =
    FiveGram.burnWeights x e i+stepWeights N e x i := by
  rcases ok.1 with ht|ht|ht <;> by_cases sg:value N e x<0 <;> by_cases idx:SeparableLogisticShiftedBurn.index N x<0 <;>
    fin_cases i <;> simp [FiveGram.burnWeights,SeparableLogisticShiftedBurn.advance,ModularBurn.next,
      ←show value N e x=residue N (M N) e x from rfl,stepWeights,ht,sg,idx] <;> ring

lemma chart {N:ℤ} (large:100≤N) (odd:Odd N) {b j:ℕ}
    (live:∀i<b,Good N (Startup.integerState N i) ∧ ¬terminal N (Startup.integerState N i)) (hj:j<b) :
    let X:=Startup.integerState N j
    let e:=excess N j
    value N e X≠0 ∧ |value N e X|≤period N ∧ |e|≤3*M N := by
  intro X e
  obtain ⟨mp,room⟩:=factorBounds large
  have h:=ModularBurn.horizon mp room (fun i hi=>(live i hi).1) j hj.le
  change tracked (period N) (M N) (value N e X) X.t at h
  have v:|value N e X|≤period N:=by
    dsimp only [tracked] at h
    split at h <;> rw [abs_le] <;> omega
  have t:=Startup.chart large odd live j hj.le
  obtain ⟨G,L⟩:=live j hj
  have lim:|phase X|≤2*period N:=by
    rcases G with ⟨ht,l,u,v,v',_⟩
    dsimp only [phase,period,X];rw [abs_le];rcases ht with ht|ht|ht <;> omega
  have est:|e|≤3*M N:=by
    have pp:0<period N:=by omega
    apply le_of_mul_le_mul_right (a:=period N) _ pp
    have a:=abs_sub (value N e X) (M N*phase X)
    have id:value N e X-M N*phase X=e*period N:=by unfold value residue;ring
    rw [id,abs_mul,abs_of_pos pp,abs_mul,abs_of_pos mp] at a
    nlinarith only [a,v,mul_le_mul_of_nonneg_left lim mp.le,mul_le_mul_of_nonneg_right (show 1≤M N by omega) pp.le]
  exact ⟨ModularBurn.no_early_zero large odd (BurnScale.coprime odd) G t.1 L,v,est⟩

def bias (N:ℤ) (K r s:ℝ):=(32*K*(M N:ℝ)-8*(r+s))/(95*(N:ℝ)-8)
def read (N e:ℤ) (K r s:ℝ) (x:State):=
  2*K*(e:ℝ)+(bias N K r s)/16*(phase x:ℝ)+((r-s)/2)*((x.v:ℝ)/(N:ℝ))

lemma split {N e:ℤ} (hn:100≤N) (K r s:ℝ) (x:State) :
    read N e K r s x=(bias N K r s)/(16*(M N:ℝ))*(value N e x:ℝ)+
      ((e:ℝ)/(M N:ℝ))*(r+s)/2+((r-s)/2)*((x.v:ℝ)/(N:ℝ)) := by
  have mp:(M N:ℝ)≠0:=by exact_mod_cast (factorBounds hn).1.ne'
  have nr:(100:ℝ)≤N:=by exact_mod_cast hn
  have nz:95*(N:ℝ)-8≠0:=by linarith only [nr]
  dsimp only [read,bias,value,residue,period]
  push_cast
  field_simp
  ring

lemma terminalRead {N:ℤ} (hn:100≤N) (K r s:ℝ) (x:State) (stop:terminal N x):
    read N (M N) K r s x=r:=by
  rw [split hn]
  obtain ⟨t,u,v⟩:=stop
  have a:value N (M N) x=0:=by unfold value residue phase period;rw [t,u,v];ring
  have p:(M N:ℝ)≠0:=by exact_mod_cast (factorBounds hn).1.ne'
  have n:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by omega)
  rw [a,v,div_self p,div_self n];push_cast;ring

lemma end_excess {N:ℤ} (hn:100≤N) {b:ℕ}
    (live:∀i<b,Good N (Startup.integerState N i) ∧ ¬terminal N (Startup.integerState N i))
    (stop:terminal N (Startup.integerState N b)) : excess N b=M N :=
  ModularBurn.attained (factorBounds hn).1 (factorBounds hn).2 stop
    (ModularBurn.horizon (factorBounds hn).1 (factorBounds hn).2 (fun i hi=>(live i hi).1) b le_rfl)
lemma calibratedBias {N:ℤ} (hn:100≤N) {y z:ℝ} (yn:0≤y) (zn:0≤z) (K:ℝ) :
    let v:=BurnScale.slope N y z
    let b:=K*v
    bias N K (b*y) (b*z)=b := by
  have n:(100:ℝ)≤N:=by exact_mod_cast hn
  have d:95*(N:ℝ)-8≠0:=by linarith only [n]
  have p:95*(N:ℝ)-8+8*(y+z)≠0:=by linarith only [n,yn,zn]
  dsimp only [bias,M,BurnScale.slope];push_cast;field_simp;ring

lemma rowPair {N:ℤ} (hn:100≤N) {y z K:ℝ} (yn:0≤y) (zn:0≤z) (x:State) (e:ℤ) :
    let v:=BurnScale.slope N y z
    let b:=K*v
    let counts:=FiveGram.burnWeights x e
    let Y:=FiveGram.meanRaw K v (-2+25*v/8) counts
    let F:=FiveGram.fastRaw K (b*(y-z)/(N:ℝ)) counts
    Y+F=read N e K (b*y) (b*z) x ∧ Y-F=read N e K (b*z) (b*y) x := by
  intro v b coeff Y F
  have h:=calibratedBias hn yn zn K
  change bias N K (b*y) (b*z)=b at h
  have h':bias N K (b*z) (b*y)=b:=by simpa only [bias,add_comm (b*z) (b*y)] using h
  dsimp only [Y,F,coeff]
  rw [FiveGram.burnMean,FiveGram.burnFast,read,read,h,h']
  unfold phase;push_cast;dsimp only [b];constructor <;> ring

lemma estimates {N e:ℤ} {x:State} (hn:100≤N) (good:Good N x)
    (ev:|e|≤3*M N) {r s K:ℝ} (rn:0≤r) (sn:0≤s) (bp:0<bias N K r s)
    (rp:r≤bias N K r s/(256*(M N:ℝ))) (sp:s≤bias N K r s/(256*(M N:ℝ))) :
    let b:=bias N K r s
    |read N e K r s x-b/(16*(M N:ℝ))*(value N e x:ℝ)|≤ b/(32*(M N:ℝ)) := by
  intro b
  have mp:0<(M N:ℝ):=by exact_mod_cast (factorBounds hn).1
  have np:0<(N:ℝ):=by exact_mod_cast (show (0:ℤ)<N by omega)
  have er:|(e:ℝ)/(M N:ℝ)|≤3:=by
    rw [abs_div,abs_of_pos mp,div_le_iff₀ mp]
    exact_mod_cast ev
  have xv:=good.2.1
  have xp:0≤(x.v:ℝ)/(N:ℝ):=div_nonneg (by exact_mod_cast (by omega : (0:ℤ)≤x.v) : 0≤(x.v:ℝ)) np.le
  have xu:(x.v:ℝ)/(N:ℝ)≤1:=(div_le_one np).mpr (by exact_mod_cast good.2.2.1)
  let d:=b/(256*(M N:ℝ))
  have dp:0≤d:=div_nonneg bp.le (by positivity)
  change r≤d at rp
  change s≤d at sp
  let A:=((e:ℝ)/(M N:ℝ))*(r+s)/2
  let C:=((r-s)/2)*((x.v:ℝ)/(N:ℝ))
  have ea:|A|≤3*d:=by
    dsimp only [A];rw [abs_div,abs_mul,abs_of_nonneg (add_nonneg rn sn),abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul_of_nonneg_right er (add_nonneg rn sn),rp,sp]
  have ec:|C|≤d:=by
    dsimp only [C];rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg xp]
    have v:=mul_le_of_le_one_right (div_nonneg (abs_nonneg (r-s)) (by norm_num : (0:ℝ)≤2)) xu
    have bound:|r-s|≤d:=abs_le.mpr ⟨by linarith only [rn,sp],by linarith only [sn,rp]⟩
    linarith only [v,bound,dp]
  rw [split hn]
  change |b/(16*(M N:ℝ))*(value N e x:ℝ)+A+C-b/(16*(M N:ℝ))*(value N e x:ℝ)|≤_
  rw [show b/(16*(M N:ℝ))*(value N e x:ℝ)+A+C-b/(16*(M N:ℝ))*(value N e x:ℝ)=A+C by ring]
  calc _≤|A|+|C|:=abs_add_le ..
       _≤4*d:=by linarith only [ea,ec]
       _≤b/(32*(M N:ℝ)):=by dsimp only [d];field_simp;linarith only [bp]

lemma safe {N e:ℤ} {x:State} (hn:100≤N) (good:Good N x)
    (ev:|e|≤3*M N) {r s K:ℝ} (rn:0≤r) (sn:0≤s) (bp:0<bias N K r s)
    (rp:r≤bias N K r s/(256*(M N:ℝ))) (sp:s≤bias N K r s/(256*(M N:ℝ))) :
    let b:=bias N K r s
    (value N e x<0 → read N e K r s x≤ -(b/(32*(M N:ℝ)))) ∧
      (0<value N e x → b/(32*(M N:ℝ))≤read N e K r s x) := by
  intro b
  have mp:0<(M N:ℝ):=by exact_mod_cast (factorBounds hn).1
  have E:=abs_le.mp (estimates hn good ev rn sn bp rp sp)
  let h:=b/(16*(M N:ℝ))
  have h0:0≤h:=div_nonneg bp.le (by positivity)
  have hh:h=2*(b/(32*(M N:ℝ))):=by dsimp only [h];ring
  change -(b/(32*(M N:ℝ)))≤read N e K r s x-h*(value N e x:ℝ) ∧ _≤b/(32*(M N:ℝ)) at E
  constructor
  · intro n
    have v:(value N e x:ℝ)≤ -1:=by exact_mod_cast (show value N e x≤ -1 by omega)
    linarith only [mul_le_mul_of_nonneg_left v h0,E.2,hh]
  · intro n
    have v:1≤(value N e x:ℝ):=by exact_mod_cast (show 1≤value N e x by omega)
    linarith only [mul_le_mul_of_nonneg_left v h0,E.1,hh]

lemma burnRange {N e:ℤ} {x:State} (hn:100≤N) (good:Good N x)
    (rs:|value N e x|≤period N) (ev:|e|≤3*M N) {y z K:ℝ}
    (ys:y∈Set.Icc (0:ℝ) (1/64)) (zs:z∈Set.Icc (0:ℝ) (1/64)) (kp:0<K) (ku:K≤1/10) :
    let v:=BurnScale.slope N y z
    let b:=K*v
    let n:=FiveGram.burnWeights x e
    |FiveGram.meanRaw K v (-2+25*v/8) n|≤16*K ∧ |FiveGram.fastRaw K (b*(y-z)/(N:ℝ)) n|≤1 := by
  intro v b n
  have nr:(100:ℝ)≤N:=by exact_mod_cast hn
  have mp:0<(M N:ℝ):=by exact_mod_cast (factorBounds hn).1
  have vr:=BurnScale.parameters nr ys zs
  have bp:0<b:=mul_pos kp vr.2.2.1
  have bk:b≤K:=(mul_le_of_le_one_right kp.le (vr.2.2.2.1.trans (by norm_num)))
  have er:|(e:ℝ)/(M N:ℝ)|≤3:=by rw [abs_div,abs_of_pos mp,div_le_iff₀ mp];exact_mod_cast ev
  have br:=calibratedBias hn ys.1 zs.1 K
  change bias N K (b*y) (b*z)=b at br
  have pair:=rowPair (K:=K) hn ys.1 zs.1 x e
  let Y:=FiveGram.meanRaw K v (-2+25*v/8) n
  let F:=FiveGram.fastRaw K (b*(y-z)/(N:ℝ)) n
  have fp:F=((b*y-b*z)/2)*((x.v:ℝ)/(N:ℝ)):=by dsimp only [F,n];rw [FiveGram.burnFast];ring
  have eq:Y=b/(16*(M N:ℝ))*(value N e x:ℝ)+((e:ℝ)/(M N:ℝ))*(b*y+b*z)/2:=by
    change Y+F=read N e K (b*y) (b*z) x ∧ _ at pair
    rw [split hn,br,fp] at pair
    linarith only [pair.1]
  have den:0<95*(N:ℝ)-8:=by linarith only [nr]
  have bound:(b/(16*(M N:ℝ)))*(period N:ℝ)≤2*K:=by
    have cal:32*K*(M N:ℝ)-8*(b*y+b*z)=b*(95*(N:ℝ)-8):=(div_eq_iff den.ne').mp br
    dsimp only [period];push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [cal,mul_nonneg bp.le ys.1,mul_nonneg bp.le zs.1]
  have ab:|((b/(16*(M N:ℝ)))*(value N e x:ℝ))|≤2*K:=by
    rw [abs_mul,abs_of_nonneg (div_nonneg bp.le (by positivity))]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast rs : |(value N e x:ℝ)|≤(period N:ℝ)) (by positivity)).trans bound
  have sum:0≤b*y+b*z:=add_nonneg (mul_nonneg bp.le ys.1) (mul_nonneg bp.le zs.1)
  have cap:b*y+b*z≤K:=by
    nlinarith only [mul_le_mul_of_nonneg_left ys.2 bp.le,mul_le_mul_of_nonneg_left zs.2 bp.le,bk,kp]
  have extra:|((e:ℝ)/(M N:ℝ))*(b*y+b*z)/2|≤2*K:=by
    rw [abs_div,abs_mul,abs_of_nonneg sum,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul_of_nonneg_right er sum,cap,kp]
  have m:|Y|≤16*K:=by rw [eq];exact (abs_add_le ..).trans (by linarith only [ab,extra,kp])
  have xr:(x.v:ℝ)/(N:ℝ)∈Set.Icc (0:ℝ) 1:=by
    have lo:=good.2.1
    exact ⟨div_nonneg (by exact_mod_cast (show 0≤x.v by omega)) (by linarith only [nr]),
      (div_le_one (by linarith only [nr])).mpr (by exact_mod_cast good.2.2.1)⟩
  refine ⟨m,?_⟩
  change |F|≤1
  rw [fp,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg xr.1]
  have d:|b*y-b*z|≤K:=abs_le.mpr ⟨by linarith only [cap,mul_nonneg bp.le ys.1],by linarith only [cap,mul_nonneg bp.le zs.1]⟩
  exact (mul_le_of_le_one_right (by positivity) xr.2).trans (by linarith only [d,ku])

end
end LongTails.Proofs.SeparableLogisticNestedPair.ModularRead

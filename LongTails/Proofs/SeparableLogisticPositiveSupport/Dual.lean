import Mathlib
import LongTails.Proofs.SeparableLogisticObtuseRates.Weights

open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport.Simplex
noncomputable section
variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

def mix (x:I→E) (v:I→ℝ):E:=∑i,v i • x i

lemma rowread (x:I→E) (v:I→ℝ) (u:E):
    ⟪u,mix x v⟫=∑i,v i*⟪u,x i⟫:=by simp [mix,inner_sum,real_inner_smul_right]

lemma closest [Nonempty I] (x:I→E): ∃(p:E) (a:I→ℝ), p=mix x a ∧ (∀i,0≤a i) ∧
    (∑i,a i)=1 ∧ (∀i,‖p‖^2≤⟪p,x i⟫) ∧ (∀i,0<a i→⟪p,x i⟫=‖p‖^2) ∧
    ∀z∈convexHull ℝ (Set.range x),‖p‖≤‖z‖:=by
  classical
  let K:=convexHull ℝ (Set.range x)
  have all(i:I):x i∈K:=subset_convexHull ℝ _ (Set.mem_range_self i)
  have cv:Convex ℝ K:=convex_convexHull ..
  obtain ⟨p,pk,best⟩:=exists_norm_eq_iInf_of_complete_convex ⟨_,all (Classical.arbitrary I)⟩
    ((Set.finite_range x).isCompact_convexHull ℝ).isComplete cv 0
  have grad:= (norm_eq_iInf_iff_real_inner_le_zero cv pk).mp best
  have supporting(i:I):‖p‖^2≤⟪p,x i⟫:=by
    have h:=grad _ (all i);rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at h;linarith
  change p ∈ convexHull ℝ (Set.range x) at pk
  rw [convexHull_range_eq_exists_affineCombination] at pk
  obtain ⟨S,a,an,sum,eq⟩:=pk
  rw [Finset.affineCombination_eq_linear_combination _ _ _ sum] at eq
  let w:=fun i=>if i∈S then a i else 0
  have align:p=mix x w:=by rw [←eq];simp [mix,w,ite_smul]
  have wp(i:I):0≤w i:=by dsimp [w];split_ifs with h;exact an i h;exact le_rfl
  have normed:(∑i,w i)=1:=by simpa [w] using sum
  have weighted:(∑i,w i*(⟪p,x i⟫-‖p‖^2))=0:=by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,normed,one_mul,←rowread,←align,real_inner_self_eq_norm_sq,sub_self]
  refine ⟨p,w,align,wp,normed,supporting,?_,?_⟩
  · intro i hi
    have h: w i*(⟪p,x i⟫-‖p‖^2)≤0:=weighted ▸ Finset.single_le_sum (f:=fun j=>w j*(⟪p,x j⟫-‖p‖^2))
      (fun j _=>mul_nonneg (wp j) (sub_nonneg.mpr (supporting j))) (Finset.mem_univ i)
    exact le_antisymm (by nlinarith only [nonpos_of_mul_nonpos_right h hi]) (supporting i)
  · intro z zk
    have v:=grad z zk
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at v
    have ip:=real_inner_le_norm p z
    by_contra! bad
    nlinarith only [v,ip,mul_pos (sub_pos.mpr bad) ((norm_nonneg z).trans_lt bad)]


end
end LongTails.Proofs.SeparableLogisticPositiveSupport.Simplex

open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [DecidableEq I]
structure Dual (x:I→E) (C:ℝ) (F:Finset I) (a:I→ℝ) : Prop where
  nn: ∀i,0≤a i
  zero: ∀ i ∉ F,a i=0
  cap: ∑i,a i≤C
  support: ∀ j ∈ F, 1≤∑i,a i*⟪x j,x i⟫
  paid: ∀ j, 0<a j→∑i,a i*⟪x j,x i⟫=1

lemma dual (x:I→E)(u:E)(un:‖u‖≤1){g:ℝ}(gp:0<g)(mar:∀i,g≤⟪u,x i⟫)(F:Finset I):
    ∃a, Dual x (1/g^2) F a := by
  classical
  rcases F.eq_empty_or_nonempty with rfl|ne
  · exact ⟨0,fun _=>by simp,fun _ _=>rfl,by simp;positivity,by simp,by simp⟩
  let : Nonempty F:=Finset.nonempty_coe_sort.mpr ne
  let rows:=fun i:F=>x i.val
  obtain ⟨p,w,mix,wn,total,each,tight,_⟩:=Simplex.closest rows
  have lower:g≤‖p‖:=calc
    g = ∑i,w i*g := by rw [←Finset.sum_mul,total,one_mul]
    _ ≤ ∑i,w i*⟪u,rows i⟫ := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (mar i) (wn i)
    _ = ⟪u,p⟫ := by rw [mix,Simplex.rowread]
    _ ≤ ‖u‖*‖p‖ := real_inner_le_norm ..
    _ ≤ ‖p‖ := mul_le_of_le_one_left (norm_nonneg _) un
  have pp:=gp.trans_le lower
  let a:=fun i:I=> if hi:i∈F then w ⟨i,hi⟩/‖p‖^2 else 0
  have re (f:I→ℝ): (∑i,a i*f i)=(∑i:F,w i*f i)/‖p‖^2:=by
    calc
      _ = ∑i∈F,a i*f i := (Finset.sum_subset (Finset.subset_univ F) (fun i _ no=>by simp [a,no])).symm
      _ = ∑i:F,a i*f i := (Finset.sum_coe_sort ..).symm
      _ = _ := by simp [a,←Finset.sum_div,div_mul_eq_mul_div]
  have eq (j:I): (∑i,a i*⟪x j,x i⟫)=⟪p,x j⟫/‖p‖^2:=by rw [re,real_inner_comm (x j) p,mix,Simplex.rowread]
  refine ⟨a,fun i=>by dsimp [a];split_ifs with h;exact div_nonneg (wn _) (sq_nonneg _);rfl,fun i no=>by simp [a,no],?_,?_,?_⟩
  · have mass:=re (fun _=>1)
    simpa only [mul_one,total] using mass.le.trans (by rw [show (∑i,w i*(1:ℝ))=1 by simpa using total];exact one_div_le_one_div_of_le (sq_pos_of_pos gp) (pow_le_pow_left₀ gp.le lower 2))
  · intro j mem;rw [eq,le_div_iff₀ (sq_pos_of_pos pp),one_mul];exact each ⟨j,mem⟩
  · intro j hot
    by_cases mem:j∈F
    · have pos:w ⟨j,mem⟩>0:=by simpa [a,mem,div_pos_iff_of_pos_right (sq_pos_of_pos pp)] using hot
      rw [eq,tight ⟨j,mem⟩ pos,div_self (sq_pos_of_pos pp).ne']
    · simp [a,mem] at hot
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticObtuseRates
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {I E:Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k:ℕ}
lemma forcing (x:I→E) {C:ℝ} {F:Finset I}{a:I→ℝ}(D:Dual x C F a){i:I}(mem:i∈F)
    (quiet:∀j,j≠i→⟪x i,x j⟫≤0):1≤a i*‖x i‖^2 ∧ 0<a i:=by
  have rest: (∑j∈Finset.univ.erase i,a j*⟪x i,x j⟫)≤0:=Finset.sum_nonpos fun j jj=>mul_nonpos_of_nonneg_of_nonpos (D.nn j) (quiet j (Finset.mem_erase.mp jj).1)
  have decomp:=Finset.sum_erase_add (s:=Finset.univ) (f:=fun j=>a j*⟪x i,x j⟫) (Finset.mem_univ i)
  have ok:=D.support i mem
  rw [real_inner_self_eq_norm_sq] at decomp
  have self:1≤a i*‖x i‖^2:=by linarith only [rest,decomp,ok]
  exact ⟨self,pos_of_mul_pos_left (zero_lt_one.trans_le self) (sq_nonneg _)⟩

end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticObtuseRates.AdaptiveData
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {I E:Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure RawDual (x:I→E) (C:ℝ) (F:Finset I) (a:I→ℝ) : Prop where
  nn : ∀i,0≤a i
  zero : ∀ i ∉ F,a i=0
  cap : ∑i,a i≤C
  support : ∀ j ∈ F, 1≤∑i,a i*⟪x j,x i⟫

def supportFee (x:I→E)(P:Finset I)(a:Finset I→I→ℝ)(F:Finset I)(i:I):ℝ:=
  max 1 (if i∈P then ((P.card:ℝ)+1)*a F i else a F i*‖x i‖^2)
lemma sectorFamily (x:I→E) (rad:∀i,‖x i‖≤1) (P:Finset I)(off:∀j i,i≠j→i∉P→⟪x j,x i⟫≤0)
    {C:ℝ} (C1:1≤C) (a:Finset I→I→ℝ) (cert:∀F,RawDual x C F (a F)) :
    ∃(z:Finset I→I→Fin (levels (((P.card:ℝ)+1)*C)))(cap δ:Fin (levels (((P.card:ℝ)+1)*C))→ℝ),
      (∀F,Nonempty (At x C (z F) cap F)) ∧ (∀k,0<δ k) ∧ (∀k,δ k≤1/4) ∧
      (∀k,0≤cap k) ∧ (∑k,cap k*δ k)≤1/4 ∧
      ∀F i,2≤δ (z F i)*(32*(levels (((P.card:ℝ)+1)*C):ℝ)*supportFee x P a F i) := by
  classical
  let fee := supportFee x P a
  have fe1 F i : 1≤fee F i := le_max_left ..
  have P1:1≤(P.card:ℝ)+1:=by linarith only [Nat.cast_nonneg (α:=ℝ) P.card]
  have pp:0<(P.card:ℝ)+1:=zero_lt_one.trans_le P1
  have Ck:C≤((P.card:ℝ)+1)*C:=le_mul_of_one_le_left (zero_le_one.trans C1) P1
  have fit F i : fee F i≤((P.card:ℝ)+1)*C:=by
    apply max_le (C1.trans Ck)
    have en:= mul_le_of_le_one_right ((cert F).nn i) (pow_le_one₀ (n:=2) (norm_nonneg _) (rad i))
    have direct: a F i≤C:=(Finset.single_le_sum (fun k _=>(cert F).nn k) (Finset.mem_univ i)).trans (cert F).cap
    dsimp only [fee,supportFee] at *
    split <;>first | exact mul_le_mul_of_nonneg_left direct pp.le | exact en.trans (direct.trans Ck)
  let z (F:Finset I) (i:I) : Fin (levels (((P.card:ℝ)+1)*C)) := ⟨⌊fee F i⌋₊.log2, Nat.lt_succ_of_le (by simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (Nat.floor_le_floor (fit F i)))⟩
  let raw (k:Fin (levels (((P.card:ℝ)+1)*C))):ℝ := 2^(k.val+1)
  let cap (k:Fin (levels (((P.card:ℝ)+1)*C))):ℝ:=2*raw k
  let δ (k:Fin (levels (((P.card:ℝ)+1)*C))):ℝ := 1/(4*(levels (((P.card:ℝ)+1)*C):ℝ)*cap k)
  have J:1≤(levels (((P.card:ℝ)+1)*C):ℝ):=by exact_mod_cast (by unfold levels;omega : 1≤levels (((P.card:ℝ)+1)*C))
  have cr k:1≤raw k:=one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have cp k : 1≤cap k:=one_le_mul_of_one_le_of_one_le (by norm_num) (cr k)
  have capP k : 0<cap k:=zero_lt_one.trans_le (cp k)
  have jp:0<(levels (((P.card:ℝ)+1)*C):ℝ):=zero_lt_one.trans_le J
  have bound F i : fee F i≤raw (z F i) ∧ raw (z F i)≤2*fee F i:=by
    let v:=⌊fee F i⌋₊
    have v1:1≤v:=(Nat.one_le_floor_iff _).mpr (fe1 F i)
    have vlo:2^v.log2≤v:=(Nat.le_log2 (by omega :v≠0)).mp le_rfl
    have vhi:v<2^(v.log2+1):=(Nat.log2_lt (by omega:v≠0)).mp (Nat.lt_succ_self _)
    have lo:(2:ℝ)^v.log2≤v:=by exact_mod_cast vlo
    have hi:(v:ℝ)+1≤(2:ℝ)^(v.log2+1):=by exact_mod_cast vhi
    have fl:(v:ℝ)≤fee F i:=Nat.floor_le ((fe1 F i).trans' zero_le_one)
    change fee F i≤(2:ℝ)^(v.log2+1) ∧ _≤2*fee F i
    exact ⟨(Nat.lt_floor_add_one _).le.trans hi,by change (2:ℝ)^(v.log2+1)≤_;rw [pow_succ];linarith only [lo,fl]⟩
  refine ⟨z,cap,δ,?_,(fun k=>by dsimp [δ];positivity),?_,(fun k=>(cp k).trans' zero_le_one),?_,?_⟩
  · intro F
    constructor
    let part:=fun k i=>if z F i=k then a F i else 0
    have sumP (f:I→ℝ) : (∑k,∑i,part k i*f i)=∑i,a F i*f i:=by
      rw [Finset.sum_comm];simp [part,ite_mul]
    refine ⟨part,fun j=>if j∈F then 0 else 1+C,fun k i=>by dsimp [part];split<;>simp [(cert F).nn],?_,?_,?_,?_,?_,?_⟩
    · intro k i hi
      by_cases m:i∈F
      · refine ⟨m,?_⟩;by_contra no;simp [part,no] at hi
      · simp [part,(cert F).zero i m] at hi
    · simpa only [mul_one] using (sumP (fun _=>1)).le.trans (by simpa only [mul_one] using (cert F).cap)
    · intro j;rw [sumP];by_cases m:j∈F
      · simpa only [m,ite_true,zero_add] using (cert F).support j m
      · simp only [m,ite_false]
        have lb i : -(a F i)≤a F i*⟪x j,x i⟫:=by
          have t:|⟪x j,x i⟫|≤1 := (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (rad i)).trans (rad j))
          linarith only [mul_le_mul_of_nonneg_left (abs_le.mp t).1 ((cert F).nn i)]
        have sm:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>lb i)
        rw [Finset.sum_neg_distrib] at sm;linarith only [sm,(cert F).cap]
    · intro j mem;simp [mem]
    · intro j;split <;>linarith only [C1]
    · intro k j
      let gain:=fun i=>part k i*max 0 ⟪x j,x i⟫
      have each (i:I) : gain i ≤ (if i=j then raw k else 0)+(if i∈P then raw k/((P.card:ℝ)+1) else 0):=by
        have yes:0≤(if i=j then raw k else 0):=by split_ifs;exact (cr k).trans' zero_le_one;exact le_rfl
        have yes':0≤(if i∈P then raw k/((P.card:ℝ)+1) else 0):=by split_ifs;exact div_nonneg ((cr k).trans' zero_le_one) pp.le;exact le_rfl
        by_cases mem:z F i=k
        · have ff:fee F i≤raw k:=mem ▸ (bound F i).1
          change (if z F i=k then a F i else 0)*max 0 ⟪x j,x i⟫≤_
          rw [ite_eq_left mem]
          by_cases bad:i∈P
          · have lim:⟪x j,x i⟫≤1:=(real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (rad i)).trans (rad j))
            have α:((P.card:ℝ)+1)*a F i≤fee F i:=by simp [fee,supportFee,bad]
            rw [ite_eq_left bad]
            apply (mul_le_of_le_one_right ((cert F).nn i) (max_le zero_le_one lim)).trans
            exact (le_div_iff₀ pp |>.mpr (by simpa only [mul_comm] using α.trans ff)).trans (le_add_of_nonneg_left yes)
          · rw [ite_eq_right bad,add_zero];by_cases same:i=j
            · subst j;rw [real_inner_self_eq_norm_sq,max_eq_right (sq_nonneg _),ite_eq_left rfl]
              exact (show a F i*‖x i‖^2≤fee F i by simp [fee,supportFee,bad]).trans ff
            · rw [max_eq_left (off j i same bad),mul_zero,ite_eq_right same]
        · change (if z F i=k then a F i else 0)*_≤_;rw [ite_eq_right mem,zero_mul];exact add_nonneg yes yes'
      have est:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
      have stat:(∑i:I,if i∈P then raw k/((P.card:ℝ)+1) else 0)=P.card*(raw k/((P.card:ℝ)+1)):=by simp
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,stat] at est
      change ∑i,gain i≤2*raw k
      have small:(P.card:ℝ)*(raw k/((P.card:ℝ)+1))≤raw k:=by
        rw [←mul_div_assoc,div_le_iff₀ pp]
        nlinarith only [(cr k).trans' zero_le_one]
      linarith only [est,small]
  · intro k;dsimp only [δ];apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith only [mul_le_mul J (cp k) zero_le_one jp.le]
  · have eq k : cap k*δ k=1/(4*(levels (((P.card:ℝ)+1)*C):ℝ)) := by dsimp [δ];field_simp [(capP k).ne']
    simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [jp.ne'];linarith only [jp]
  · intro F i;dsimp only [δ];rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)]
    change 2*(4*(levels (((P.card:ℝ)+1)*C):ℝ)*(2*raw (z F i)))≤32*(levels (((P.card:ℝ)+1)*C):ℝ)*fee F i
    nlinarith only [mul_le_mul_of_nonneg_left (bound F i).2 jp.le]
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

open Real InnerProductSpace
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][DecidableEq I][Fintype I]
def tagged (x:I→E) (P:Finset I)(t:ℝ)(i:I):WithLp 2 (E×EuclideanSpace ℝ I):=
  WithLp.toLp 2 (x i,if i∈P then EuclideanSpace.single i t else 0)
lemma tagged_read (x:I→E)(P:Finset I)(t:ℝ)(i j:I):
    ⟪tagged x P t i,tagged x P t j⟫=⟪x i,x j⟫+(if i=j ∧ i∈P then t^2 else 0):=by
  let y:=fun i=>if i∈P then EuclideanSpace.single i t else 0
  change ⟪x i,x j⟫+⟪y i,y j⟫=_
  congr 1
  by_cases eq:i=j
  · subst j;by_cases p:i∈P <;> simp [y,p]
  · by_cases p:i∈P <;> by_cases q:j∈P <;> simp [y,p,q,eq,EuclideanSpace.inner_single_left]
lemma taggedRaw {t C:ℝ} (x:I→E) (P:Finset I) (a:I→ℝ) (F:Finset I)
    (cert:Dual (tagged x P t) C F a) (fee:t^2*C ≤ 1/2):
    RawDual x (2*C) F (fun i=>2*a i):=by
  classical
  refine ⟨fun i=>mul_nonneg (by norm_num) (cert.nn i),fun i ni=>by rw [cert.zero i ni,mul_zero],?_,?_⟩
  · rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left cert.cap (by norm_num)
  · intro j hj
    have base:=cert.support j hj
    simp_rw [tagged_read, mul_add] at base
    rw [Finset.sum_add_distrib] at base
    have extra:(∑i,a i*(if j=i ∧ j∈P then t^2 else 0)) ≤ 1/2:=by
      by_cases mem:j∈P
      · simp only [mem,and_true,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
        have one:a j≤C:=(Finset.single_le_sum (fun i _=>cert.nn i) (Finset.mem_univ j)).trans cert.cap
        linarith only [fee,mul_le_mul_of_nonneg_right one (sq_nonneg t)]
      · simp [mem]
    simp_rw [mul_assoc,←Finset.mul_sum];linarith only [base,extra]

lemma allFaces (x:I→E)(P:Finset I)(u:E)(un:‖u‖≤1){g:ℝ}(gp:0<g)
    (mar:∀i,g≤⟪u,x i⟫)(F:Finset I):
    ∃a, Dual (tagged x P (g/2)) (1/g^2) F a ∧ RawDual x (2/g^2) F (fun i=>2*a i):=by
  let U:WithLp 2 (E×EuclideanSpace ℝ I):=WithLp.toLp 2 (u,0)
  have norm:‖U‖=‖u‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq];simp [U]
  obtain ⟨a,cert⟩:=dual (tagged x P (g/2)) U (norm.trans_le un) gp
    (fun i=>by simpa [tagged,U] using mar i) F
  have eq:2*(1/g^2)=2/g^2:=by ring
  refine ⟨a,cert,eq ▸ taggedRaw x P a F cert ?_⟩
  field_simp [gp.ne'];nlinarith only [sq_nonneg g]
end
end LongTails.Proofs.SeparableLogisticPositiveSupport

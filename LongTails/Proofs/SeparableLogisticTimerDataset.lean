import LongTails.Proofs.SeparableLogisticTimerGeometry
import LongTails.Proofs.SeparableLogisticClockConstruction
import LongTails.Proofs.SeparableLogisticEmpiricalEmbedding

namespace LongTails.Proofs.SeparableLogisticTimerGroups

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticSampleCounts
open LongTails.Proofs.SeparableLogisticLevelWeights

abbrev Fixed (k : ℕ) := (Site k × Bool) ⊕ (Bool × Bool)
abbrev Group (k : ℕ) := Fixed k ⊕ Unit

noncomputable def totalCore (k n : ℕ) := 4*sumCount k (n/128)
noncomputable def fixedCount (k n : ℕ) : Fixed k → ℕ :=
  Sum.elim (fun j => copies k (n/128) j.1.1) (fun j => if j.2 then n/8 else n/64)
noncomputable def helpers (k n : ℕ) := n-(totalCore k n+2*(n/8+n/64))
noncomputable def count (k n : ℕ) : Group k → ℕ := Sum.elim (fixedCount k n) (fun _ => helpers k n)

noncomputable def μ (k n : ℕ) : ℝ := (totalCore k n : ℝ)/n
noncomputable def ν (k n : ℕ) : ℝ := (helpers k n : ℝ)/n
noncomputable def p (n : ℕ) : ℝ := ((n/8:ℕ):ℝ)/n
noncomputable def q (n : ℕ) : ℝ := ((n/64:ℕ):ℝ)/n
noncomputable def amp (k n : ℕ) : ℝ := 1/(256*μ k n)
noncomputable def scale (k n : ℕ) := Real.sqrt (1-2*amp k n^2)

variable {k n : ℕ}

lemma totalFixed : (∑ i,fixedCount k n i)=totalCore k n+2*(n/8+n/64) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [fixedCount,Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,
    Finset.sum_add_distrib,Fintype.sum_prod_type]
  simp only [totalCore,sumCount]; omega

lemma statistics (hN : k+1 ≤ n/128) (hn : 256 ≤ n) :
    (∑ i,count k n i)=n ∧ (∀ i,0 < count k n i) ∧ μ k n ∈ Set.Icc (1/64:ℝ) (5/16) ∧
      ν k n ∈ Set.Icc (13/32:ℝ) 1 ∧ p n ∈ Set.Icc (1/16:ℝ) (1/8) ∧
      q n ∈ Set.Icc (0:ℝ) (1/64) ∧ μ k n+2*(p n+q n)+ν k n=1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨h₁,h₂⟩ := total hN
  have hlow : n/128 ≤ sumCount k (n/128) := by exact_mod_cast h₁
  have hhigh : sumCount k (n/128) ≤ 10*(n/128) := by exact_mod_cast h₂
  let S := totalCore k n
  let V := helpers k n
  have hμ₁ : n ≤ 64*S := by dsimp [S,totalCore]; omega
  have hμ₂ : 16*S ≤ 5*n := by dsimp [S,totalCore]; omega
  have hV : S+2*(n/8+n/64)+V=n := by dsimp only [S,V,helpers,totalCore]; omega
  have hv : 13*n ≤ 32*V := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Fintype.sum_sum_type]; simp only [count,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,totalFixed]; exact hV
  · intro i; rcases i with (i|⟨⟩)
    · rcases i with (⟨i,b⟩|⟨j,b⟩)
      · have h := positive hN i.1
        have hh : 0 < (copies k (n/128) i.1 : ℝ) := (div_pos_iff_of_pos_right
          (by have hs : 0 < (sumCount k (n/128):ℝ) := by exact_mod_cast (show 0 < sumCount k (n/128) by omega)
              positivity)).mp h
        exact_mod_cast hh
      · cases b <;> simp [count,fixedCount] <;> omega
    · change 0 < V; omega
  · change 1/64 ≤ (S:ℝ)/n ∧ (S:ℝ)/n ≤ 5/16
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    constructor
    · linarith only [show (n:ℝ) ≤ 64*S by exact_mod_cast hμ₁]
    · linarith only [show 16*(S:ℝ) ≤ 5*n by exact_mod_cast hμ₂]
  · change 13/32 ≤ (V:ℝ)/n ∧ (V:ℝ)/n ≤ 1
    rw [le_div_iff₀ hp,div_le_iff₀ hp,one_mul]
    exact ⟨by linarith only [show 13*(n:ℝ) ≤ 32*V by exact_mod_cast hv],by exact_mod_cast (show V ≤ n by omega)⟩
  · change 1/16 ≤ ((n/8:ℕ):ℝ)/n ∧ ((n/8:ℕ):ℝ)/n ≤ 1/8
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    exact ⟨by linarith only [show (n:ℝ) ≤ 16*((n/8:ℕ):ℝ) by exact_mod_cast (show n ≤ 16*(n/8) by omega)],
      by linarith only [show 8*((n/8:ℕ):ℝ) ≤ n by exact_mod_cast (show 8*(n/8) ≤ n by omega)]⟩
  · change 0 ≤ ((n/64:ℕ):ℝ)/n ∧ ((n/64:ℕ):ℝ)/n ≤ 1/64
    exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith only [show 64*((n/64:ℕ):ℝ) ≤ n by exact_mod_cast (show 64*(n/64) ≤ n by omega)])⟩
  · change (S:ℝ)/n+2*(((n/8:ℕ):ℝ)/n+((n/64:ℕ):ℝ)/n)+(V:ℝ)/n=1
    field_simp; exact_mod_cast (show S+2*(n/8+n/64)+V=n from hV)

lemma amplitude (hN : k+1 ≤ n/128) (hn : 256 ≤ n) :
    amp k n ∈ Set.Icc (1/80:ℝ) (1/4) ∧ μ k n*amp k n/4=1/1024 ∧
      scale k n^2=1-2*amp k n^2 ∧ scale k n ∈ Set.Icc (7/8:ℝ) 1 := by
  obtain ⟨_,_,hμ,_⟩ := statistics hN hn
  have hp : 0 < 256*μ k n := by linarith only [hμ.1]
  have hμp : μ k n ≠ 0 := by linarith only [hμ.1]
  have ha : amp k n ∈ Set.Icc (1/80:ℝ) (1/4) := by
    exact ⟨(le_div_iff₀ hp).mpr (by linarith only [hμ.2]),(div_le_iff₀ hp).mpr (by linarith only [hμ.1])⟩
  have hs := pow_le_pow_left₀ (show 0 ≤ amp k n by linarith only [ha.1]) ha.2 2
  have he : scale k n^2=1-2*amp k n^2 := Real.sq_sqrt (by nlinarith only [hs])
  refine ⟨ha,by dsimp only [amp]; field_simp; ring,he,?_,?_⟩
  · nlinarith only [he,hs,Real.sqrt_nonneg (1-2*amp k n^2),show 0 ≤ scale k n from Real.sqrt_nonneg _]
  · nlinarith only [he,sq_nonneg (amp k n),show 0 ≤ scale k n from Real.sqrt_nonneg _]

end LongTails.Proofs.SeparableLogisticTimerGroups

namespace LongTails.Proofs.SeparableLogisticTimerSpace

open scoped RealInnerProductSpace

variable {J : Type*}

abbrev Space (J : Type*) := EuclideanSpace ℝ (J ⊕ Fin 3)

noncomputable def join (u : EuclideanSpace ℝ J) (x y z : ℝ) : Space J :=
  WithLp.toLp 2 (Sum.elim (fun j => u j) ![x,y,z])

noncomputable def core (w : Space J) : EuclideanSpace ℝ J := WithLp.toLp 2 (fun j => w (.inl j))
noncomputable def coord (w : Space J) (i : Fin 3) := w (.inr i)

@[simp] lemma decompose (w : Space J) : join (core w) (coord w 0) (coord w 1) (coord w 2)=w := by
  ext j; rcases j with i|i
  · rfl
  · fin_cases i <;> rfl

@[simp] lemma core_join (u : EuclideanSpace ℝ J) (x y z : ℝ) : core (join u x y z)=u := rfl
@[simp] lemma coord_join (u : EuclideanSpace ℝ J) (x y z : ℝ) (i : Fin 3) :
    coord (join u x y z) i=![x,y,z] i := rfl

@[simp] lemma core_add (u v : Space J) : core (u+v)=core u+core v := rfl
@[simp] lemma core_sub (u v : Space J) : core (u-v)=core u-core v := rfl
@[simp] lemma core_smul (c : ℝ) (u : Space J) : core (c • u)=c • core u := rfl
@[simp] lemma coord_add (u v : Space J) (i : Fin 3) : coord (u+v) i=coord u i+coord v i := rfl
@[simp] lemma coord_sub (u v : Space J) (i : Fin 3) : coord (u-v) i=coord u i-coord v i := rfl
@[simp] lemma coord_smul (c : ℝ) (u : Space J) (i : Fin 3) : coord (c • u) i=c*coord u i := rfl

lemma eq {u v : Space J} (h : core u=core v) (h₀ : coord u 0=coord v 0)
    (h₁ : coord u 1=coord v 1) (h₂ : coord u 2=coord v 2) : u=v := by
  rw [← decompose u,← decompose v,h,h₀,h₁,h₂]

variable [Fintype J]

lemma dot (u v : Space J) : ⟪u,v⟫=⟪core u,core v⟫+coord u 0*coord v 0+coord u 1*coord v 1+coord u 2*coord v 2 := by
  change (∑ i,v i*u i)=(∑ i,(core v i)*(core u i))+_+_+_
  rw [Fintype.sum_sum_type,Fin.sum_univ_three]
  dsimp only [core,coord,PiLp.toLp_apply]; ring

lemma dot_join (u v : EuclideanSpace ℝ J) (a b c x y z : ℝ) :
    ⟪join u a b c,join v x y z⟫=⟪u,v⟫+a*x+b*y+c*z := by simp [dot]

lemma norm_sq (w : Space J) : ‖w‖^2=‖core w‖^2+(coord w 0)^2+(coord w 1)^2+(coord w 2)^2 := by
  simpa [real_inner_self_eq_norm_sq,pow_two] using dot w w

lemma estimates (w : Space J) : ‖core w‖ ≤ ‖w‖ ∧ (∀ j,|coord w j| ≤ ‖w‖) ∧
    ‖w‖ ≤ ‖core w‖+|coord w 0|+|coord w 1|+|coord w 2| := by
  have h := norm_sq w
  have h₀ := sq_nonneg (coord w 0)
  have h₁ := sq_nonneg (coord w 1)
  have h₂ := sq_nonneg (coord w 2)
  have hc := sq_nonneg ‖core w‖
  refine ⟨by nlinarith only [h,h₀,h₁,h₂,norm_nonneg w,norm_nonneg (core w)],?_,?_⟩
  · intro i; apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp; rw [sq_abs]; fin_cases i
    · change (coord w 0)^2 ≤ _; linarith only [h,h₁,h₂,hc]
    · change (coord w 1)^2 ≤ _; linarith only [h,h₀,h₂,hc]
    · change (coord w 2)^2 ≤ _; linarith only [h,h₀,h₁,hc]
  · have hn₀ := abs_nonneg (coord w 0)
    have hn₁ := abs_nonneg (coord w 1)
    have hn₂ := abs_nonneg (coord w 2)
    nlinarith only [h,sq_abs (coord w 0),sq_abs (coord w 1),sq_abs (coord w 2),norm_nonneg w,norm_nonneg (core w),hn₀,hn₁,hn₂,
      mul_nonneg (norm_nonneg (core w)) hn₀,mul_nonneg (norm_nonneg (core w)) hn₁,mul_nonneg (norm_nonneg (core w)) hn₂,
      mul_nonneg hn₀ hn₁,mul_nonneg hn₀ hn₂,mul_nonneg hn₁ hn₂]

noncomputable def visible (w : Space J) := join (core w) (coord w 0) (coord w 1) 0

lemma visible_norm (w : Space J) : ‖visible w‖ ≤ ‖w‖ := by
  have h := norm_sq (visible w)
  simp [visible] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖join (core w) (coord w 0) (coord w 1) 0‖^2 ≤ ‖w‖^2; linarith only [h,norm_sq w,sq_nonneg (coord w 2)]

omit [Fintype J] in
lemma visible_sub (w v : Space J) : visible w-visible v=visible (w-v) := by
  apply eq <;> simp [visible]

end LongTails.Proofs.SeparableLogisticTimerSpace

namespace LongTails.Proofs.SeparableLogisticTimerFrame

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticTimerSpace

abbrev Index (k : ℕ) := Site k ⊕ (Site k × Site k) ⊕ Unit
abbrev Base (k : ℕ) := EuclideanSpace ℝ (Index k)
abbrev E (k : ℕ) := Space (Index k)

structure Frame (k : ℕ) where
  F : Model k
  clock : SeparableLogisticClockSlice.Model
  g : ℝ
  m : ℝ
  ratio : ℝ
  μ : ℝ
  ν : ℝ
  a : ℝ
  ρ : ℝ
  hg : 0 < g
  hm : 0 < m
  hratio : 1 ≤ ratio
  pitch : g=ratio*m
  hμ : μ ∈ Set.Icc (1/64:ℝ) (5/16)
  hν : ν ∈ Set.Icc (13/32:ℝ) 1
  ha : a ∈ Set.Icc (1/80:ℝ) (1/4)
  hρ : ρ ∈ Set.Icc (7/8:ℝ) 1
  unit : ρ^2+2*a^2=1
  cap : μ+8*(clock.P+clock.N)+ν=1
  recoil : μ*a/4=clock.B
  drift : μ/(2*ratio)+4*clock.N=clock.J
  s : clock.s=g^2
  axial : ρ*Real.sqrt F.s=m
  prob : (∑ i : Site k,F.π i.1)=1
  eff : ∀ i : Site k,F.m i=clock.h*μ*F.π i.1*ρ^2

variable {k : ℕ}

lemma Frame.margin_le (G : Frame k) : G.m ≤ G.g := by
  rw [G.pitch]; exact le_mul_of_one_le_left G.hm.le G.hratio

noncomputable def Frame.axialMass (G : Frame k) := G.μ*G.m+8*(G.clock.P+G.clock.N)*G.g

lemma Frame.axialMass_range (G : Frame k) : G.axialMass ∈ Set.Icc 0 G.g := by
  have hm : 0 ≤ G.μ := by linarith only [G.hμ.1]
  have hf : 0 ≤ G.clock.P+G.clock.N := by linarith only [G.clock.positive.1,G.clock.negative.1]
  dsimp only [Frame.axialMass]
  refine ⟨by positivity [G.hg,G.hm],?_⟩
  have h := mul_le_mul_of_nonneg_left G.margin_le hm
  nlinarith only [h,congrArg (fun x : ℝ => x*G.g) G.cap,
    mul_nonneg (show 0 ≤ G.ν by linarith only [G.hν.1]) G.hg.le]

def sign (b : Bool) : ℝ := if b then 1 else -1
def key (b : Bool) : Fin 3 := if b then 0 else 1
noncomputable def clockPos (w : E k) (b : Bool) := coord w (key b)/2
noncomputable def put (v : Base k) (x : Bool → ℝ) (z : ℝ) : E k := join v (2*x true) (2*x false) z

noncomputable def row (G : Frame k) : Fixed k → E k :=
  Sum.elim (fun (j : Site k × Bool) => join (G.ρ • rowVec G.F j.1) (sign j.2*G.a) (sign j.2*G.a) 0)
    (fun (j : Bool × Bool) => join (G.g • axis G.F) (if j.1 then sign j.2/2 else 0)
      (if j.1 then 0 else sign j.2/2) 0)

noncomputable def freq (G : Frame k) : Fixed k → ℝ :=
  Sum.elim (fun j => G.μ*G.F.π j.1.1/2) (fun j => if j.2 then 4*G.clock.P else 4*G.clock.N)

noncomputable def charge (G : Frame k) (f : Fixed k → ℝ) :=
  ∑ i : Fixed k,(G.clock.h*freq G i*f i) • row G i

lemma read_rep (G : Frame k) (w : E k) (i : Site k) (b : Bool) :
    ⟪w,row G (.inl (i,b))⟫=G.ρ*⟪core w,rowVec G.F i⟫+sign b*G.a*2*(clockPos w true+clockPos w false) := by
  rw [dot]; simp [row,real_inner_smul_right,clockPos,key]; ring

lemma read_move (G : Frame k) (w : E k) (j b : Bool) :
    ⟪w,row G (.inr (j,b))⟫=G.g*⟪core w,axis G.F⟫+sign b*clockPos w j := by
  rw [dot]; cases j <;> simp [row,clockPos,key,real_inner_smul_right] <;> ring

lemma freq_nonneg (G : Frame k) (i : Fixed k) : 0 ≤ freq G i := by
  rcases i with ⟨j,b⟩|⟨j,b⟩
  · exact div_nonneg (mul_nonneg (by linarith only [G.hμ.1]) (G.F.hp _).le) (by norm_num)
  · cases b <;> simp only [freq,Sum.elim_inr,Bool.false_eq_true,ite_true,ite_false]
    · exact mul_nonneg (by norm_num) G.clock.negative.1
    · linarith only [G.clock.positive.1]

lemma freq_sum (G : Frame k) : (∑ i,freq G i)=1-G.ν := by
  rw [Fintype.sum_sum_type]
  have hc : (∑ j : Site k × Bool,freq G (.inl j))=G.μ := by
    rw [Fintype.sum_prod_type]
    simp only [freq,Sum.elim_inl,Fintype.sum_bool,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,G.prob]; ring
  rw [hc,Fintype.sum_prod_type]
  simp only [freq,Sum.elim_inr,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,
    Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [G.cap]

lemma row_norm (G : Frame k) (i : Site k) (b : Bool) : ‖row G (.inl (i,b))‖=1 := by
  have h := norm_sq (row G (.inl (i,b)))
  have he : ‖row G (.inl (i,b))‖^2=1 := by
    rw [h]; cases b <;> simp [row,sign,norm_smul,Real.norm_eq_abs,unit_length] <;> linarith only [G.unit]
  nlinarith only [he,norm_nonneg (row G (.inl (i,b)))]


lemma mover_norm (G : Frame k) (hg : G.g ≤ 1/2) (j b : Bool) : ‖row G (.inr (j,b))‖ ≤ 1 := by
  have h := norm_sq (row G (.inr (j,b)))
  have hsq := pow_le_pow_left₀ G.hg.le hg 2
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [h]; cases j <;> cases b <;> simp [row,sign,norm_smul,Real.norm_eq_abs,(projected G.F G.prob).1] <;> linarith only [hsq]

lemma put_read (v : Base k) (x : Bool → ℝ) (c : ℝ) (j : Bool) : clockPos (put v x c) j=x j := by
  cases j <;> simp [clockPos,put,key]

end LongTails.Proofs.SeparableLogisticTimerFrame

namespace LongTails.Proofs.SeparableLogisticTimerCharges

open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPriority
open scoped RealInnerProductSpace

variable {k : ℕ}

noncomputable def block : E k →ₗ[ℝ] Base k where
  toFun := core
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def clockL (j : Bool) : E k →ₗ[ℝ] ℝ where
  toFun w := clockPos w j
  map_add' u v := by simp [clockPos,add_div]
  map_smul' r v := by simp [clockPos]; ring

noncomputable def privateL : E k →ₗ[ℝ] ℝ where
  toFun w := coord w 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma block_apply (w : E k) : block w=core w := rfl
@[simp] lemma clock_apply (w : E k) (j : Bool) : clockL j w=clockPos w j := rfl
@[simp] lemma private_apply (w : E k) : privateL w=coord w 2 := rfl

lemma sum_groups {V : Type*} [AddCommMonoid V] (f : Fixed k → V) :
    (∑ j,f j)=(∑ i : Site k,(f (.inl (i,true))+f (.inl (i,false))))+
      ((f (.inr (true,true))+f (.inr (true,false)))+(f (.inr (false,true))+f (.inr (false,false)))) := by
  rw [Fintype.sum_sum_type]
  congr 1 <;> rw [Fintype.sum_prod_type] <;> simp only [Fintype.sum_bool]

noncomputable def pos (f : Fixed k → ℝ) (j : Bool) := f (.inr (j,true))
noncomputable def neg (f : Fixed k → ℝ) (j : Bool) := f (.inr (j,false))
noncomputable def replica (f : Fixed k → ℝ) (i : Site k) (b : Bool) := f (.inl (i,b))
noncomputable def movers (G : Frame k) (f : Fixed k → ℝ) := 4*G.clock.P*(pos f true+pos f false)+4*G.clock.N*(neg f true+neg f false)
noncomputable def recoil (G : Frame k) (f : Fixed k → ℝ) := ∑ i : Site k,G.F.π i.1*(replica f i true-replica f i false)

lemma cores (G : Frame k) (f : Fixed k → ℝ) :
    core (charge G f)=(∑ i : Site k,(G.clock.h*G.μ*G.F.π i.1*G.ρ*(replica f i true+replica f i false)/2) • rowVec G.F i)+
      (G.clock.h*G.g*movers G f) • axis G.F := by
  change block (charge G f)=_
  rw [charge,map_sum,sum_groups]
  simp only [map_smul]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    simp only [block_apply,row,Sum.elim_inl,core_join,freq,smul_smul,← add_smul,replica]
    congr 1; ring
  · simp only [block_apply,row,Sum.elim_inr,core_join,freq,ite_true,Bool.false_eq_true,ite_false,
      smul_smul,← add_smul,movers,pos,neg]; congr 1; ring

lemma clocks (G : Frame k) (f : Fixed k → ℝ) (j : Bool) :
    clockPos (charge G f) j=G.clock.h*(G.clock.B*recoil G f+G.clock.P*pos f j-G.clock.N*neg f j) := by
  change clockL j (charge G f)=_
  rw [charge,map_sum,sum_groups]
  simp only [map_smul,smul_eq_mul]
  have hc : (∑ i : Site k,(G.clock.h*freq G (.inl (i,true))*f (.inl (i,true))*clockL j (row G (.inl (i,true)))+
      G.clock.h*freq G (.inl (i,false))*f (.inl (i,false))*clockL j (row G (.inl (i,false)))))=
      G.clock.h*G.clock.B*recoil G f := by
    rw [← G.recoil,recoil,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    cases j <;> simp [clockPos,key,row,sign,freq,replica] <;> ring
  rw [hc]
  cases j <;> simp [clockPos,key,row,sign,freq,pos,neg] <;> ring

lemma private_zero (G : Frame k) (f : Fixed k → ℝ) : coord (charge G f) 2=0 := by
  change privateL (charge G f)=_
  rw [charge,map_sum]
  apply Finset.sum_eq_zero; intro j _
  rw [map_smul]; rcases j with j|j <;> simp [row]

end LongTails.Proofs.SeparableLogisticTimerCharges

namespace LongTails.Proofs.SeparableLogisticTimerEmpirical

open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticSampleCounts
open LongTails.Proofs.SeparableLogisticLevelWeights

variable {k n : ℕ}

lemma fractions (hN : k+1 ≤ n/128) (i : Site k) :
    μ k n*prob k (n/128) i.1/2=(copies k (n/128) i.1:ℝ)/n := by
  obtain ⟨h,_⟩ := total hN
  have hc : 0 < (sumCount k (n/128):ℝ) := by
    exact (show (0:ℝ)< (n/128:ℕ) by exact_mod_cast (show 0<n/128 by omega)).trans_le h
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp [μ,totalCore,prob]; push_cast; field_simp [hc.ne',hn]; ring

noncomputable def make (F : Model k) (h g r : ℝ) (hr : 1 ≤ r) (hN : k+1 ≤ n/128) (hn : 256 ≤ n)
    (hh : 2^50 ≤ h) (hg : 0 < g) (hs : F.s=(g/scale k n)^2)
    (hπ : F.π=prob k (n/128))
    (hm : ∀ i : Site k,F.m i=(2*h*scale k n^2)*(copies k (n/128) i.1:ℝ)/n) : Frame k where
  F := F
  clock := {
    h := h
    P := p n/4
    N := q n/4
    B := μ k n*amp k n/4
    J := μ k n/(2*r)+q n
    s := (r*g)^2
    huge := hh
    positive := by obtain ⟨_,_,_,_,t,_⟩ := statistics hN hn; constructor <;> linarith only [t.1,t.2]
    negative := by obtain ⟨_,_,_,_,_,t,_⟩ := statistics hN hn; constructor <;> linarith only [t.1,t.2]
    active := by rw [(amplitude hN hn).2.1]; constructor <;> norm_num
    drift := by
      obtain ⟨_,_,m,_,_,t,_⟩ := statistics hN hn
      have hrp : 0 < r := by linarith
      have hm : 0 ≤ μ k n := by linarith only [m.1]
      have hq : 1/128 ≤ q n := by
        dsimp only [q]; rw [le_div_iff₀ (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ))]
        have hf : (n:ℝ) ≤ 128*((n/64:ℕ):ℝ) := by exact_mod_cast (show n ≤ 128*(n/64) by omega)
        linarith
      have hu := div_le_div_of_nonneg_left hm (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ 2*r)
      exact ⟨by linarith only [hq,div_nonneg hm (show 0 ≤ 2*r by positivity)],
        by linarith only [m.2,hu,t.2]⟩
    sep := by positivity [show 0 < r by linarith]
  }
  g := r*g
  m := g
  ratio := r
  μ := μ k n
  ν := ν k n
  a := amp k n
  ρ := scale k n
  hg := by positivity [show 0 < r by linarith]
  hm := hg
  hratio := hr
  pitch := rfl
  hμ := (statistics hN hn).2.2.1
  hν := (statistics hN hn).2.2.2.1
  ha := (amplitude hN hn).1
  hρ := (amplitude hN hn).2.2.2
  unit := by linarith only [(amplitude hN hn).2.2.1]
  cap := by linarith only [(statistics hN hn).2.2.2.2.2.2]
  recoil := rfl
  drift := by dsimp; ring
  s := rfl
  axial := by
    rw [hs,Real.sqrt_sq (div_nonneg hg.le (by linarith only [(amplitude hN hn).2.2.2.1]))]
    field_simp [show scale k n ≠ 0 by linarith only [(amplitude hN hn).2.2.2.1]]
  prob := by rw [hπ]; exact probability hN
  eff := by
    intro i; rw [hm,hπ]
    have hh := fractions hN i
    nlinarith only [congrArg (fun x : ℝ => 2*h*scale k n^2*x) hh,show (2*h*scale k n^2)*(copies k (n/128) i.1:ℝ)/n=
      (2*h*scale k n^2)*((copies k (n/128) i.1:ℝ)/n) by ring]

lemma representation (G : Frame k) (hN : k+1 ≤ n/128) (hμ : G.μ=μ k n) (hπ : G.F.π=prob k (n/128))
    (hp : G.clock.P=p n/4) (hq : G.clock.N=q n/4) (i : Fixed k) :
    freq G i=(fixedCount k n i:ℝ)/n := by
  rcases i with ⟨i,b⟩|⟨j,b⟩
  · change G.μ*G.F.π i.1/2=_; rw [hμ,hπ]; exact fractions hN i
  · cases b <;> simp [freq,fixedCount,hp,hq,p,q] <;> ring

end LongTails.Proofs.SeparableLogisticTimerEmpirical

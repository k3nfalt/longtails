import LongTails.Proofs.SeparableLogisticIsotonic.PeriodCoordinates
namespace LogisticRenewal.Period
noncomputable section
open LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m:ℕ}

structure Table (E F:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (n m:ℕ) where
  first : Fin n
  f : Fin n→ℝ
  a : Fin m→ℝ
  select : Fin m→Bool
  outerPos : ℕ→E
  out : Fin m→E
  innerPos : ℕ→F
  ins : Fin n→F
  δ : ℝ
  κ : ℝ
  U : ℝ

namespace Table
variable (A:Table E F n m)
def start (j:Option (Fin m)):Option (Fin n):=j.bind fun t=>if A.select t then some A.first else none
def depth (j:Fin m) (s:Option (Fin n)):ℕ:=s.elim (if A.select j then n else 0) Fin.val
def heater (j:Fin m) (s:Option (Fin n)):ℝ:=if A.select j && s.isNone then 0 else A.U
def site (j:Fin m) (s:Option (Fin n)):Spatial E F n m:=
  embed (A.outerPos j) (A.innerPos (A.depth j s)) (full A.f A.δ (A.depth j s)) (full A.a A.δ j)
    (flag A.f A.κ s) (flag A.a A.κ (some j)) (A.heater j s)
def finHeat (i:Fin n):ℝ:=if next i=none then -A.U else 0
def finVec (i:Fin n):Spatial E F n m:=embed 0 (A.ins i) (EuclideanSpace.single i A.δ) 0
  ((A.f i)⁻¹ • (flag A.f A.κ (next i)-flag A.f A.κ (some i))) 0 (A.finHeat i/A.f i)
def coreRefund (j:Fin m):ℝ:=if A.select j then
  ⟪A.innerPos n,A.innerPos n⟫+⟪full A.f A.δ n,full A.f A.δ n⟫ else 0
def wipe (j:Fin m):F:=if A.select j then -A.innerPos n else 0
def wipeP (j:Fin m):Space n:=if A.select j then -full A.f A.δ n else 0
def hot (j:Fin m):ℝ:=if A.select j then A.U else 0
def outVec (j:Fin m):Spatial E F n m:=embed ((A.a j)⁻¹ • A.out j) ((A.a j)⁻¹ • A.wipe j)
  ((A.a j)⁻¹ • A.wipeP j) (EuclideanSpace.single j A.δ)
  ((A.a j)⁻¹ • flag A.f A.κ (A.start (next j)))
  ((A.a j)⁻¹ • (flag A.a A.κ (next j)-flag A.a A.κ (some j))) (A.hot j/A.a j)
def finBase (i:Fin n):ℝ:=A.κ-A.U*A.finHeat i/A.f i
def outBase (j:Fin m):ℝ:=A.κ+A.coreRefund j/A.a j

lemma read_fine (j:Fin m) (s:Option (Fin n)) (i:Fin n):
    A.finBase i+⟪A.site j s,A.finVec i⟫ = A.κ+
      (⟪A.innerPos (A.depth j s),A.ins i⟫+⟪full A.f A.δ (A.depth j s),EuclideanSpace.single i A.δ⟫)+
      (⟪flag A.f A.κ s,flag A.f A.κ (next i)-flag A.f A.κ (some i)⟫+
       (A.heater j s-A.U)*A.finHeat i)/A.f i:=by
  simp only [site,finVec,finBase,read,inner_zero_right,real_inner_smul_right,zero_add,add_zero]
  ring

lemma fine_on (fp:∀i,0<A.f i) (kn:0≤A.κ) (j:Fin m) (i:Fin n)
    (contact:⟪A.innerPos i,A.ins i⟫=0):
    A.finBase i+⟪A.site j (some i),A.finVec i⟫=0:=by
  rw [A.read_fine,flag_spend A.f kn fp i _ (next_diff i)]
  simp only [depth,Option.elim_some,heater,Option.isNone_some,Bool.and_false,Bool.false_eq_true,ite_false,
    sub_self,zero_mul,add_zero,contact,private_own]
  field_simp [(fp i).ne'];ring

lemma fine_off (fp:∀i,0<A.f i) (dp:0≤A.δ) (_up:0≤A.U) (j:Fin m) (s:Option (Fin n)) (i:Fin n)
    (diff:s≠some i) (support:0≤⟪A.innerPos (A.depth j s),A.ins i⟫):
    A.κ≤A.finBase i+⟪A.site j s,A.finVec i⟫:=by
  rw [A.read_fine]
  have g : (A.heater j s-A.U)*A.finHeat i≥0:=by
    unfold finHeat heater;split_ifs <;> nlinarith only [sq_nonneg A.U]
  have tag:=flag_away A.f A.κ i s (next i) diff
  linarith only [div_nonneg (add_nonneg tag g) (fp i).le,
    private_nonneg A.f fp dp (A.depth j s) i,support]

lemma read_outer (j t:Fin m) (s:Option (Fin n)):
 A.outBase j+⟪A.site t s,A.outVec j⟫=A.κ+⟪full A.a A.δ t,EuclideanSpace.single j A.δ⟫+
    (⟪A.outerPos t,A.out j⟫+A.coreRefund j+
     ⟪A.innerPos (A.depth t s),A.wipe j⟫+⟪full A.f A.δ (A.depth t s),A.wipeP j⟫+
     ⟪flag A.f A.κ s,flag A.f A.κ (A.start (next j))⟫+
     ⟪flag A.a A.κ (some t),flag A.a A.κ (next j)-flag A.a A.κ (some j)⟫+
     A.heater t s*A.hot j)/A.a j:=by
  simp only [outBase,site,outVec,read,real_inner_smul_right];ring

lemma outer_on (ap:∀i,0<A.a i) (kn:0≤A.κ) (j:Fin m)
   (touch:⟪A.outerPos j,A.out j⟫=0):
    A.outBase j+⟪A.site j none,A.outVec j⟫=0:=by
  rw [A.read_outer,private_own,touch,flag_spend A.a kn ap j _ (next_diff j)]
  cases sel:A.select j <;>
    simp only [depth,Option.elim_none,coreRefund,wipe,wipeP,heater,hot,sel,ite_true,ite_false,
      Bool.false_eq_true,Bool.false_and,Bool.true_and,Option.isNone_none,
      flag,inner_zero_left,inner_zero_right,inner_neg_right,add_zero,zero_add,mul_zero,zero_mul] <;>
    field_simp [(ap j).ne'] <;> ring

lemma outer_off (ap:∀i,0<A.a i) (dp:0≤A.δ) (kn:0≤A.κ) (up:0≤A.U) (j t:Fin m) (s:Option (Fin n))
    (diff:t≠j ∨ s≠none) (valid:s≠none→A.select t=true)
    (gate:A.select j=true→A.κ*A.a j≤A.U^2)
    (support:0≤⟪A.outerPos t,A.out j⟫)
    (bound:⟪A.innerPos (A.depth t s),A.innerPos n⟫≤⟪A.innerPos n,A.innerPos n⟫):
    A.κ≤A.outBase j+⟪A.site t s,A.outVec j⟫:=by
  rw [A.read_outer]
  have one:0≤A.coreRefund j+⟪A.innerPos (A.depth t s),A.wipe j⟫+⟪full A.f A.δ (A.depth t s),A.wipeP j⟫:=by
    cases h:A.select j <;> simp only [coreRefund,wipe,wipeP,h,Bool.false_eq_true,ite_false,ite_true,inner_zero_right,inner_neg_right,add_zero,le_refl]
    linarith only [bound,private_terminal A.f A.δ (A.depth t s)]
  have two:0≤⟪flag A.a A.κ (some t),flag A.a A.κ (next j)-flag A.a A.κ (some j)⟫+A.heater t s*A.hot j:=by
    by_cases tst:t=j
    · subst t;obtain d|sn:=diff;exact False.elim (d rfl)
      rw [flag_spend A.a kn ap j _ (next_diff j)]
      have sel:=valid sn
      cases s with
      | none=>exact False.elim (sn rfl)
      | some i=>simp [heater,hot,sel];nlinarith only [gate sel]
    · have ht:=flag_away A.a A.κ j (some t) (next j) (fun h=>tst (Option.some.inj h))
      have ht2 : 0≤A.heater t s*A.hot j:=by unfold heater hot;split_ifs <;> positivity
      linarith
  have nonneg:=flag_nonneg A.f A.κ s (A.start (next j))
  calc
    _ ≤ A.κ+⟪full A.a A.δ t,EuclideanSpace.single j A.δ⟫ := le_add_of_nonneg_right (private_nonneg A.a ap dp t j)
    _ ≤ _ := le_add_of_nonneg_right (div_nonneg (by linarith only [support,one,two,nonneg]) (ap j).le)
end Table
end
end LogisticRenewal.Period

import LongTails.Proofs.SeparableLogisticIsotonic.PoolRealization
namespace LogisticRenewal.Motif
noncomputable section
open LogisticRenewal.Weighted
open scoped RealInnerProductSpace
variable {E I T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma coordinates (A:Trace E I T) (r0:I) {x y:E} {w:List (ℝ×ℝ)} (path:A.Walk x w y)
    (start : ∃t,A.pos t=x):
    ∃r:ℕ→I,∃P:ℕ→E,P 0=x ∧ P w.length=y ∧
      (∀t≤w.length,∃z,A.pos z=P t) ∧
      ∀i (hi:i<w.length),w[i]=(A.pulse (r i),A.radius (r i)) ∧ P i=A.pos (A.pre (r i)) ∧ P (i+1)=A.pos (A.post (r i)):=by
  induction path with
  | nil x=>
    exact ⟨fun _=>r0,fun _=>x,rfl,rfl,fun _ _=>start,fun i hi=>by simp at hi⟩
  | @cons a b c d w edge _ ih=>
    obtain ⟨j,rfl,rfl,rfl⟩:=edge
    obtain ⟨r,P,first,last,used,go⟩:=ih ⟨_,rfl⟩
    let row : ℕ→I:=fun t=>Nat.casesOn (motive:=fun _=>I) t j r
    let state : ℕ→E:=fun t=>Nat.casesOn (motive:=fun _=>E) t (A.pos (A.pre j)) P
    refine ⟨row,state,rfl,last,?_,?_⟩
    · intro t ht;cases t with
      | zero=>exact ⟨_,rfl⟩
      | succ t=>exact used t (by simpa using ht)
    · intro i hi;cases i with
      | zero=>exact ⟨rfl,rfl,first⟩
      | succ i=>exact go i (by simpa using hi)

structure FiniteBank (p d:ℕ→ℝ) (s n:ℕ) (C:ℝ) where
  E : Type
  [ng : NormedAddCommGroup E]
  [ip : InnerProductSpace ℝ E]
  r : ℕ→E
  pos : ℕ→E
  u : E
  origin : pos 0=0
  cost : ⟪u,u⟫=C
  separates : ∀i<n,⟪u,r i⟫=1
  exact_radius : ∀i<n,⟪r i,r i⟫=(d (s+i))^2
  contact : ∀i<n,⟪pos i,r i⟫=0
  supports : ∀i<n,∀t≤n,0≤⟪pos t,r i⟫
  evolves : ∀i<n,pos (i+1)=pos i+p (s+i) • r i

theorem bank_of_trace (p d:ℕ→ℝ) (s n:ℕ) (np:0<n) {C:ℝ}
    {S V H:ℝ} {w:List (ℝ×ℝ)} (eq:w=word p d s n) (M:Model w S V H C):Nonempty (FiniteBank p d s n C):=by
  let :=M.ng;let :=M.ip
  have walk:M.A.plays (word p d s n):=eq ▸ M.walk
  have len:(word p d s n).length=n:=by simp [word]
  have any : Nonempty M.I:=by
    cases eq:word p d s n with
    | nil=>rw [eq] at len;simp at len;omega
    | cons x xs=>
      rw [eq] at walk
      cases walk with
      | cons h _=>obtain ⟨i,_⟩:=h;exact ⟨i⟩
  obtain ⟨i⟩:=any
  obtain ⟨r,P,first,last,used,go⟩:=coordinates M.A i walk ⟨_,rfl⟩
  have info j (jm:j<n):(p (s+j),d (s+j))=(M.A.pulse (r j),M.A.radius (r j)) ∧
      P j=M.A.pos (M.A.pre (r j)) ∧ P (j+1)=M.A.pos (M.A.post (r j)):=by
    have edges:=go j (by simpa only [len] using jm);simpa only [word,List.getElem_ofFn] using edges
  refine ⟨⟨M.E,M.A.row ∘ r,P,M.A.u,first.trans M.A.origin,M.price,fun j _=>M.A.sep _,?_,?_,?_,?_⟩⟩
  · intro j jm;have eq:=congrArg Prod.snd (info j jm).1
    exact (M.A.unit _).trans (congrArg (fun u:ℝ=>u^2) eq.symm)
  · intro j jm;rw [(info _ jm).2.1];exact M.A.touches _
  · intro j _ t tm;obtain ⟨z,h⟩:=used t (by simpa only [len] using tm);rw [←h];exact M.A.support _ _
  · intro j jm;obtain ⟨eq,h,g⟩:=info j jm;rw [g,h,M.A.exact];simp only [Function.comp_apply]
    rw [show p (s+j)=M.A.pulse (r j) from congrArg Prod.fst eq]
theorem bank_of_model (p d:ℕ→ℝ) (s n:ℕ) (np:0<n) {C:ℝ}
    (model:∃X:Grain p d s n,Nonempty (Model X.R.word X.R.mass X.R.energy X.R.height C)):
    Nonempty (FiniteBank p d s n C):=by
  obtain ⟨X,⟨M⟩⟩:=model
  exact bank_of_trace p d s n np X.chronological M
lemma bank_of_word (p d:ℕ→ℝ) (s n:ℕ) (np:0<n) {C:ℝ}
    {R:Recipe} (chron:R.word=word p d s n) (ok:R.Valid) (paid:R.fee≤C):
    Nonempty (FiniteBank p d s n C):=by
  obtain ⟨M⟩:=R.realize ok paid
  exact bank_of_trace p d s n np chron M
theorem bank (p d:ℕ→ℝ) (pp:∀i,0<p i) (dp:∀i,1/2≤d i) {C m:ℝ} (cn:0≤C) (mp:0<m)
    (s n q:ℕ) (np:0<n) (src:tests p (pulseEnergy p d) s n C)
    (amp:∀i<n,m≤p (s+i) ∧ p (s+i)≤2^q*m):
    Nonempty (FiniteBank p d s n (C+4*(1+Real.sqrt C)+4*q+4)):=
  bank_of_model p d s n np (arbitrary_geometry p d pp dp cn mp s n q np src amp)

def radixCost (C:ℝ) (J k:ℕ):ℝ :=
  2*(2:ℝ)^(k+1)*(1+Real.sqrt C)+4*(((J+k)/(k+1):ℕ):ℝ)+4

def cheapestRadix (C:ℝ) (J:ℕ) := (Finset.univ:Finset (Fin (J+1))).inf' Finset.univ_nonempty
  (fun k=>radixCost C J k.val)

lemma cheapestRadix_le (C:ℝ) {k J:ℕ} (h:k≤J): cheapestRadix C J≤radixCost C J k :=
  Finset.inf'_le _ (Finset.mem_univ (⟨k,by omega⟩:Fin (J+1)))

lemma cheapestRadix_ge (C:ℝ) (J:ℕ): 0≤cheapestRadix C J := by
  apply Finset.le_inf'; intro i _;unfold radixCost;positivity

lemma cheapestRadix_mono {C D:ℝ} (h:C≤D) (J:ℕ) : cheapestRadix C J≤cheapestRadix D J := by
  apply Finset.le_inf';intro k _
  apply (cheapestRadix_le C (show k.val≤J by omega)).trans
  unfold radixCost
  gcongr

theorem economical_bank (p d:ℕ→ℝ) (pp:∀i,0<p i) (dp:∀i,1/2≤d i) {C m:ℝ} (cn:0≤C) (mp:0<m)
    (s n J:ℕ) (np:0<n) (src:tests p (pulseEnergy p d) s n C)
    (amp:∀i<n,m≤p (s+i) ∧ p (s+i)≤2^J*m):
    Nonempty (FiniteBank p d s n (C+cheapestRadix C J)):=by
  obtain ⟨k,_,eq⟩:=Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α:=Fin (J+1))) (fun k:Fin (J+1)=>radixCost C J k.val)
  let j:=k.val+1
  let q:=(J+k.val)/j
  have jp:0<j:=Nat.succ_pos _
  have jq:J≤j*q:=by
    have bound:=Nat.mod_lt (J+k.val) jp
    have split:=Nat.mod_add_div (J+k.val) j
    change J≤j*((J+k.val)/j)
    have eqj:j=k.val+1:=rfl
    omega
  have powb: (2:ℝ)^J≤((2:ℝ)^j)^q:=by
    rw [←pow_mul];exact pow_le_pow_right₀ (by norm_num) jq
  let r:ℝ:=2^j
  have wide:1<r:=one_lt_pow₀ (by norm_num) jp.ne'
  obtain ⟨X,hX⟩:=radix_geometry_budget p d pp dp cn wide (D:=2*r*(1+Real.sqrt C)) (by nlinarith only [wide]) (by
    have rr:2≤r:=by
      change 2≤(2:ℝ)^j
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤j by omega)
    nlinarith only [rr,mul_nonneg (zero_le_one.trans wide.le) (Real.sqrt_nonneg C),Real.sqrt_nonneg C]) mp n np s q C cn le_rfl src
      (fun i hi=>⟨(amp i hi).1,(amp i hi).2.trans (mul_le_mul_of_nonneg_right powb mp.le)⟩)
  apply bank_of_model p d s n np
  refine ⟨X,Recipe.realize X.R X.valid ?_⟩
  change _ ≤ C+(Finset.univ:Finset (Fin (J+1))).inf' _ _;rw [eq]
  change _≤C+(2*r*(1+Real.sqrt C)+4*q+4)
  linarith only [hX]
end
end LogisticRenewal.Motif

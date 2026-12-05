import LongTails.Proofs.SeparableLogisticIsotonic.SquareLeaf

namespace LogisticRenewal.PilotLedger.LowLocal
open Motif Weighted Seal PilotFrontier Octave
noncomputable section

lemma fromAttained {p e : ℕ → ℝ} (pp : ∀ i,0<p i) (ep : ∀ i,0<e i)
    {K Δ : ℝ} (room : 0≤Δ) {b : Sizes} (jn : 0≤b.jump)
    (link : ∀s k,0<k → p (s+k)≤b.jump*(p (s+(k-1))/b.ratio))
    (solve : ∀s n q,0<n → 0≤q → q≤K → tests p e s n q →
      Ceiling p e s n (height p e s n) → Nonempty (Prepared p e s n (q+Δ) b))
    (n s : ℕ) {q : ℝ} (np : 0<n) (qn : 0≤q) (small : q≤K)
    (src : tests p e s (n+1) q) : Nonempty (Prepared p e s n (q+Δ) b) := by
  induction n using Nat.strong_induction_on generalizing s q with
  | h n ih =>
    obtain ⟨k,kp,kn,hp,peak,tail⟩ := first_pool p e pp ep s np
    have cap : tests p e s (k+1) q := fun l hl => src l (by omega)
    have ceil : Ceiling p e s k (height p e s k) := fun l hl => peak l (hl.trans kn)
    have left := solve s k q kp qn small (fun l hl => cap l (by omega)) ceil
    by_cases eq : k=n
    · simpa [eq] using left
    let j := n-k
    have split : n=k+j := by dsimp [j];omega
    have jp : 0<j := by dsimp [j];omega
    have rem := strict_split p e pp ep s k j kp q (split ▸ src) tail
    have non : 0≤(roll p s k)^2/roll e s k := div_nonneg (sq_nonneg _) (roll_pos e ep s kp).le
    obtain ⟨right⟩ := ih j (by dsimp [j];omega) (s+k) jp rem.2 (by linarith only [small,non]) rem.1
    obtain ⟨L⟩ := left
    have size := (div_le_iff₀ hp).mp (old_room p e s n hp src (peak n le_rfl))
    rw [split] at size ⊢
    apply Prepared.regular pp ep kp jp jn (link s k kp) cap (by linarith only [room]) ceil
      (size.trans (mul_le_mul_of_nonneg_right (by linarith only [room]) hp.le)) L
    convert right using 3; ring

end
end LogisticRenewal.PilotLedger.LowLocal

namespace LogisticRenewal.PilotLedger.LowLocal
open Motif Weighted Seal PilotFrontier Octave
noncomputable section

abbrev eOne (p : ℕ → ℝ) := pulseEnergy p (fun _=>1)

def shell (c : PilotStage.Settings) (K : ℝ) : Sizes where
  steps := c.sizes.steps+1
  base := c.sizes.base/40
  ratio := 2*(K+2)
  jump := max c.sizes.jump (max (20*(K+2)*c.sizes.ratio) (40*c.R*c.sizes.ratio))

lemma pair (c : PilotStage.Settings) {d Q k K : ℝ} (kn : 0≤k) (small : k≤K)
    (a2 : c.α≤1/2) (val : d^2=1-c.α)
    (radius : 1/2≤d ∧ d≤1 ∧ 1/2≤d^2 ∧ c.α+d^2≤1)
    (under : Q≤c.root) (room : k≤(1-c.α)*(Q-c.reserve))
    (solve : Solves c d) (p : ℕ → ℝ) (pp : ∀ i,0<p i) (base : ∀i,1/2≤p i)
    (top : ∀i,2*p i≤c.U) (rise : ∀i,p (i+1)≤c.R*p i) (s m : ℕ)
    (src : tests p (eOne p) s (m+2) k)
    (att : Ceiling p (eOne p) s (m+2) (height p (eOne p) s (m+2))) :
    Nonempty (Prepared p (eOne p) s (m+2) (Q+2) (shell c K)) := by
  let v i := p (s+i)
  let H := height p (eOne p) s (m+2)
  have re (j) : roll (eOne v) 0 j=roll (eOne p) s j := by simp [v,eOne,roll,pulseEnergy]
  have he : height v (eOne v) 0 (m+2)=H := by rw [height,re,reindex];rfl
  have pc : tests v (eOne v) 0 (m+2) k := by
    intro l hl u up um;simpa only [v,eOne,pulseEnergy,Nat.zero_add] using src l hl u up um
  have ceil (j) (hj:j≤m+2) : roll (eOne v) 0 j≤height v (eOne v) 0 (m+2)*roll v 0 j := by
    rw [he,re,reindex];exact att j hj
  have half : 1/2≤H := by
    have h := att 1 (by omega)
    simp only [roll,Finset.sum_range_one,Nat.add_zero,eOne,pulseEnergy,mul_one] at h
    apply le_of_mul_le_mul_right (a:=p s) _ (pp s)
    nlinarith only [h,mul_le_mul_of_nonneg_right (base s) (pp s).le]
  have rp : 0<1-c.α := by linarith only [a2]
  have ru : 1-c.α≤1 := by linarith only [c.alpha_pos]
  have v1 : d^2=(1-c.α)*(1:ℝ)^2 := by simpa only [one_pow,mul_one] using val
  have feed (j) (jp:0<j) (jn:j≤m+2) :
      Nonempty (PrefixSolution j c.sizes.steps (roll v 0 j) (roll (eOne v) 0 j)
        (height v (eOne v) 0 (m+2)) Q (c.sizes.base/2) c.sizes.jump (v 0) (v (j-1)) c.sizes.ratio) := by
    have w := nextPrefix c pp jp rp ru v1 radius (fun i _=>base (s+i)) top rise under
      (fun l hl u up um=>(src l (hl.trans_le jn) u up um).trans room) (fun l hl=>att l (hl.trans jn)) (fun jn I=>solve jn I)
    simpa only [he,re,reindex,v,Nat.add_zero,eOne] using w
  let b := shell c K
  have raw : 0≤b.base := div_nonneg c.base.1 (by norm_num)
  have grain : b.base≤(c.sizes.base/2)/20 := by dsimp [b,shell];ring_nf;exact le_rfl
  have floor : b.base≤H := by dsimp [b,shell];linarith only [half,c.base.2]
  have dose : b.base≤v (m+1) := by dsimp [v,b,shell];linarith only [base (s+(m+1)),c.base.2]
  have old : c.sizes.jump≤b.jump := le_max_left _ _
  have j1 : 20*(k+2)*c.sizes.ratio≤b.jump := by
    exact (mul_le_mul_of_nonneg_right (by linarith only [small]) (by linarith only [c.rails.1])).trans ((le_max_left _ _).trans (le_max_right _ _))
  have j2 : 40*c.R*c.sizes.ratio≤b.jump := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨B⟩ := rebound v (fun _=>1) m c.sizes.steps kn (fun i=>pp _) (fun _=>by norm_num) pc ceil old
    (div_nonneg c.base.1 (by norm_num)) grain (by linarith only [c.rails.1]) (he.symm ▸ floor) dose
    (rise (s+m)) j1 j2 feed
  have out : Restored (m+2) ((m+2)*c.sizes.steps+1) (roll p s (m+2)) (roll (eOne p) s (m+2)) H
      (Q+2) b.base b.jump (p s) (p (s+(m+2-1))) (2*(k+2)) := by
    simpa only [he,re,reindex,v,Nat.add_zero,show m+2-1=m+1 by omega,eOne] using B
  apply outputAt (by omega) pp out att le_rfl le_rfl raw le_rfl (by linarith only [kn])
    (show 2*(k+2)≤2*(K+2) by linarith only [small])
  change _≤(m+2)*(c.sizes.steps+1)
  rw [Nat.mul_add,Nat.mul_one];omega

end
end LogisticRenewal.PilotLedger.LowLocal

namespace LogisticRenewal.PilotLedger.LowLocal
open Motif Weighted Seal PilotFrontier Octave
noncomputable section

lemma singleton (p : ℕ→ℝ) (s:ℕ) {b:Sizes} {M:ℝ} (pp:0<p s)
    (floor:b.base≤p s) (space:1≤b.steps) (ratio:1≤b.ratio) (price:1≤M):
    Nonempty (Prepared p (eOne p) s 1 M b) := by
  let a:=p s
  let T:=Recipe.mark a 1 .empty
  have mass:T.mass=a:=by simp [T,Recipe.mass]
  have energy:T.energy=a^2:=by simp [T,Recipe.energy]
  have height:T.height=a:=by simp [T,Recipe.height,Recipe.mass,Recipe.energy,pow_two,a,pp.ne',pp.le]
  let B:Block:=⟨T,⟨pp,zero_lt_one,trivial⟩,by rwa [mass],by rw [energy];exact sq_pos_of_pos pp,by
    rw [mass,energy,height];field_simp [show a≠0 from pp.ne'],by norm_num [T,Recipe.fee]⟩
  have line : Ceiling p (eOne p) s 1 B.tree.height := by
    change Ceiling p (eOne p) s 1 T.height
    rw [height];intro j hj;interval_cases j <;> simp [roll,pulseEnergy,eOne,a,pow_two]
  apply singletonPrepared B ⟨by decide,by simpa [roll,a] using mass,by simpa [roll,a,eOne,pulseEnergy] using energy,line⟩
  · simpa [B,T,Recipe.fee] using price
  · change Output p s 1 [(a,1)] b
    refine ⟨⟨List.IsChain.singleton _,⟨_,rfl,le_rfl⟩,⟨_,rfl,?_,?_⟩⟩,le_rfl,?_,?_⟩
    · simpa using div_le_self pp.le ratio
    · simpa using le_mul_of_one_le_left pp.le ratio
    · simpa using space
    · intro x hx;simp only [List.mem_singleton] at hx;subst x;exact ⟨floor,zero_lt_one,le_rfl⟩

lemma calibrated (b : Design) {p : ℕ→ℝ} (pp : ∀i,0<p i) (base : ∀i,1/2≤p i)
    (top : ∀i,2*p i≤(b.stage 0 (Nat.zero_le _)).U)
    (rise : ∀i,p (i+1)≤(b.stage 0 (Nat.zero_le _)).R*p i)
    {k:ℝ} (non:0≤k) (cost:k≤b.s^80) (s n:ℕ) (nt:0<n)
    (src:tests p (eOne p) s n k) (att:Ceiling p (eOne p) s n (height p (eOne p) s n)) :
    Nonempty (Prepared p (eOne p) s n (k+(2*(2^82*b.s^40)+2))
      (shell (b.stage 0 (Nat.zero_le _)) (b.s^80))) := by
  let c:=b.stage 0 (Nat.zero_le _)
  let P:=b.s^80
  let D:ℝ:=2^82*b.s^40
  let Q:=k+2*D
  have sa:=b.big
  have sp:0<b.s:=by linarith only [sa]
  have D0:0<D:=by dsimp [D];positivity
  have gross:2*D≤P:=by
    have z := pow_le_pow_left₀ (by norm_num:0≤(512:ℝ)) sa 40
    have f : (2:ℝ)^83≤b.s^40:=by linarith only [z]
    dsimp only [D,P]
    have w:=mul_le_mul_of_nonneg_right f (pow_nonneg sp.le 40)
    nlinarith only [w]
  have nominal:c.root=4*P:=by change price (4*b.s^80) 0=_;simp [price,P]
  have discount:c.D=D:=by change room (2^82*b.s^40) 0=_;simp [room,D]
  have debit:c.reserve=D+D/16:=by change c.D+c.D/16=_;rw [discount]
  have slope:c.α=D/(32*(4*P)):=by change shift c.root c.D=_;rw [nominal,discount];rfl
  have pos:0<P:=pow_pos sp _
  have upper:Q≤c.root:=by rw [nominal];dsimp only [Q];linarith only [cost,gross,pos]
  have paid:k≤(1-c.α)*(Q-c.reserve):=by
    have aa:=c.alpha_pos.le
    have tax:c.α*(4*P)=D/32:=by rw [slope];field_simp [pos.ne']
    have hit:Q*c.α≤D/32:=by rw [←tax,mul_comm c.α];exact mul_le_mul_of_nonneg_right (upper.trans_eq nominal) aa
    rw [debit];dsimp only [Q] at *
    nlinarith only [hit,D0,mul_nonneg D0.le aa]
  have lev:=b.radius 0 (Nat.zero_le _)
  have rad:=normalRadius c.alpha_pos.le lev
  have eq:(normal c.α)^2=1-c.α:=Real.sq_sqrt (by linarith only [lev])
  cases n with
  | zero=>omega
  | succ n=>
    cases n with
    | zero=>
      apply singleton p s (pp s)
      · change c.sizes.base/40≤p s;linarith only [base s,c.base.2]
      · change 1≤c.sizes.steps+1;omega
      · change 1≤2*(P+2);linarith only [pos]
      · change 1≤k+(2*D+2);linarith only [D0,non]
    | succ m=>
      have out:=pair c non cost lev eq rad upper paid (fun jp I=>b.solves jp I) p pp base top rise s m src att
      have price : Q+2=k+(2*D+2) := by dsimp [Q];ring
      rwa [price] at out

end
end LogisticRenewal.PilotLedger.LowLocal

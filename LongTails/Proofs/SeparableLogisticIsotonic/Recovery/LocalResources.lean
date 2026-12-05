import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.LocalFrontier

namespace LogisticRenewal.PilotLedger.LowLocal
open Motif Weighted Seal PilotFrontier Octave
noncomputable section

lemma every (b : Design) (p : ℕ→ℝ) (pp : ∀i,0<p i) (base : ∀i,1/2≤p i)
    (top : ∀i,2*p i≤(b.stage 0 (Nat.zero_le _)).U)
    (rise : ∀i,p (i+1)≤(b.stage 0 (Nat.zero_le _)).R*p i)
    {k:ℝ} (non:0≤k) (cost:k≤b.s^80) (s n:ℕ) (nt:0<n)
    (src:tests p (eOne p) s (n+1) k) :
    Nonempty (Prepared p (eOne p) s n (k+(2*(2^82*b.s^40)+2))
      (shell (b.stage 0 (Nat.zero_le _)) (b.s^80))) := by
  let c:=b.stage 0 (Nat.zero_le _)
  let K:=b.s^80
  have sp:0<b.s:=by linarith only [b.big]
  have pos:0<K:=pow_pos sp _
  have rn:0≤c.R:=b.rate
  have ok:0≤(shell c K).jump:=le_trans (by linarith only [c.rails.2.1] : 0≤c.sizes.jump) (le_max_left _ _)
  have ratio:0<(shell c K).ratio:=by change 0<2*(K+2);linarith only [pos]
  have larg:(shell c K).ratio≤c.sizes.ratio:=by
    change 2*(K+2)≤4*(4*K+4);linarith only [pos]
  have conn : c.R*(shell c K).ratio≤(shell c K).jump:=by
    have hh:0≤c.R*c.sizes.ratio:=mul_nonneg rn (by linarith only [c.rails.1])
    have x:=mul_le_mul_of_nonneg_left larg rn
    exact (show _≤40*c.R*c.sizes.ratio by linarith only [hh,x]).trans ((le_max_right _ _).trans (le_max_right _ _))
  apply fromAttained pp (fun i=>by simp [eOne,pulseEnergy];exact sq_pos_of_pos (pp i)) (K:=K)
    (by positivity) ok _ (fun s n q np qn qk bnd line=>calibrated b pp base top rise qn qk s n np bnd line) n s nt non cost src
  intro s k kp
  rw [show s+k=(s+(k-1))+1 by omega]
  have u:=rise (s+(k-1))
  rw [←mul_div_assoc,le_div_iff₀ ratio]
  exact (mul_le_mul_of_nonneg_right u ratio.le).trans (by
    rw [mul_right_comm];exact mul_le_mul_of_nonneg_right conn (pp _).le)

lemma resources (b : Design) :
    let c := b.stage 0 (Nat.zero_le _)
    let cfg := shell c (b.s^80)
    1/(204800*b.s^6)≤cfg.base ∧ cfg.ratio=2*(b.s^80+2) ∧
      cfg.jump≤2^17*(b.s^80+b.R+1)^2 ∧ cfg.steps=b.J+2*b.N+7 := by
  intro c cfg
  have sp:0<b.s:=by linarith only [b.big]
  let K:=b.s^80
  have sn:0≤K:=pow_nonneg sp.le _
  have p6 : (40:ℝ)^b.N≤((2:ℝ)^b.N)^6 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have su:=pow_le_pow_left₀ (show 0≤(2:ℝ)^b.N by positivity) b.upper 6
  refine ⟨?_,rfl,?_,?_⟩
  · change _≤(1/(80*(40:ℝ)^(b.N-0)))/40
    rw [Nat.sub_zero,div_div,one_div_le_one_div (by positivity) (by positivity)]
    nlinarith only [p6,su]
  · change max (256*(4*K+4)*(4*K+b.R+4)) (max (20*(K+2)*(4*(4*K+4))) (40*b.R*(4*(4*K+4))))≤2^17*(K+b.R+1)^2
    have r:=b.rate
    have kr:=mul_nonneg sn r
    apply max_le <;> try apply max_le
    all_goals nlinarith only [r,sn,kr,sq_nonneg K,sq_nonneg b.R]
  · change (b.J+b.N+4)+(b.N-0)+2+1=_
    omega

end
end LogisticRenewal.PilotLedger.LowLocal

namespace LogisticRenewal.PilotLedger.LowLocal
open Motif Weighted Seal PilotFrontier Octave
noncomputable section

lemma extend {p : ℕ→ℝ} {s n : ℕ} {k : ℝ} (nt : 0<n)
    (b : tests p (eOne p) s n k) : tests p (eOne p) s (n+1) (k+1) := by
  intro l hl u up um
  by_cases x : l<n
  · exact (b l x u up um).trans (by linarith)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero nt.ne'
  have : l=j+1 := by omega
  subst l
  rw [Finset.sum_range_succ]
  apply add_le_add (b j (by omega) u up um)
  simp only [value,eOne,pulseEnergy,mul_one]
  nlinarith only [sq_nonneg (1-p (s+j)*u j)]

structure Engine (p:ℕ→ℝ) (qmax Δ:ℝ) (b:Sizes) : Prop where
  closed : ∀s n k,0<n → 0≤k → k≤qmax → tests p (eOne p) s n k →
    Ceiling p (eOne p) s n (height p (eOne p) s n) →
    ∃B:Block,Segment p (eOne p) s n B ∧ B.tree.fee≤k+Δ ∧ Output p s n B.tree.word b
  precursorRecipe : ∀s n k H,0<n → 0≤k → k≤qmax → tests p (eOne p) s (n+1) k →
    Ceiling p (eOne p) s n H →
    ∃B:Recipe,B.Valid ∧ B.mass=roll p s n ∧ B.energy=roll (eOne p) s n ∧ B.height≤H ∧
      B.fee≤k+Δ ∧ Output p s n B.word b

lemma engine (b:Design) (p : ℕ→ℝ) (pp : ∀i,0<p i) (base : ∀i,1/2≤p i)
    (top : ∀i,2*p i≤(b.stage 0 (Nat.zero_le _)).U)
    (rise : ∀i,p (i+1)≤(b.stage 0 (Nat.zero_le _)).R*p i) :
    Engine p (b.s^80) (2*(2^82*b.s^40)+2) (shell (b.stage 0 (Nat.zero_le _)) (b.s^80)) := by
  constructor
  · intro s n k np kn small src att
    obtain ⟨L⟩:=calibrated b pp base top rise kn small s n np src att
    obtain ⟨B,bw,fee,seg⟩:=sealBlock pp (fun i=>by simp [eOne,pulseEnergy];exact sq_pos_of_pos (pp i))
      L.span np L.decreasing (extend np src) (by linarith only [pow_nonneg (by linarith only [b.big]:0≤b.s) 40]) L.price
      att (div_mul_cancel₀ _ (roll_pos p pp s np).ne')
    exact ⟨B,seg,fee,bw.symm ▸ L.output⟩
  · intro s n k H np kn small src att
    obtain ⟨L⟩:=every b p pp base top rise kn small s n np src
    obtain ⟨B,ok,word,mass,energy,fee,h⟩:=precursor pp np L.span L.decreasing L.price att
    exact ⟨B,ok,mass,energy,h,fee,word.symm ▸ L.output⟩

lemma deploy {A U R:ℝ} {J:ℕ} (big:(2:ℝ)^20≤A) (amp:U≤(2:ℝ)^J)
    (rn:0≤R) (p:ℕ→ℝ) (pp:∀i,0<p i) (raw:∀i,1/2≤p i)
    (maxRaw:∀i,2*p i≤U) (rise:∀i,p (i+1)≤R*p i) :
    ∃b:Sizes, Engine p (A^880) (2^83*A^440+2) b ∧ 1/(204800*A^66)≤b.base ∧
      b.ratio=2*(A^880+2) ∧ b.jump≤2^17*(A^880+R+1)^2 ∧
      (b.steps:ℝ)≤J+4*A^11+7 := by
  let s:=A^11
  have a1:1≤A:=by linarith only [big]
  have sl:512≤s:=by
    have r:=pow_le_pow_right₀ a1 (show 1≤11 by decide)
    dsimp [s];simp only [pow_one] at r;linarith only [r,big]
  obtain ⟨N,down,up,count⟩:=stageDepth sl
  let design:Design:=⟨s,N,U,R,J,sl,down,up,amp,rn⟩
  let cfg:=shell (design.stage 0 (Nat.zero_le _)) (design.s^80)
  have tu : (design.stage 0 (Nat.zero_le _)).U=U := by
    change 2^0*U=U;simp
  have E:=engine design p pp raw (tu ▸ maxRaw) rise
  have G:=resources design
  change _≤cfg.base ∧ cfg.ratio=_ ∧ cfg.jump≤_ ∧ cfg.steps=_ at G
  have h80 : design.s^80=A^880 := by change (A^11)^80=_;rw [←pow_mul]
  have h40 : design.s^40=A^440 := by change (A^11)^40=_;rw [←pow_mul]
  have h6 : design.s^6=A^66 := by change (A^11)^6=_;rw [←pow_mul]
  have tar : 2*(2^82*design.s^40)+2=2^83*A^440+2 := by rw [h40];ring
  have designR : design.R=R:=rfl
  have designJ : design.J=J:=rfl
  have designN : design.N=N:=rfl
  have Ns : (N:ℝ)≤2*s := by
    have lp := Real.log_le_sub_one_of_pos (by linarith only [sl] : 0<s)
    linarith only [count,lp]
  refine ⟨cfg,?_,?_,?_,?_,?_⟩
  · simpa only [h80,tar] using (show Engine p (design.s^80) (2*(2^82*design.s^40)+2) cfg from E)
  · simpa only [h6] using G.1
  · simpa only [h80] using G.2.1
  · simpa only [h80,designR] using G.2.2.1
  · rw [G.2.2.2,designJ,designN]
    push_cast
    change _ ≤ (J:ℝ)+4*s+7
    linarith only [Ns]

end
end LogisticRenewal.PilotLedger.LowLocal

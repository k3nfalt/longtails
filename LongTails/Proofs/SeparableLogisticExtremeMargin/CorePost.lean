import LongTails.Proofs.SeparableLogisticExtremeMargin.ClockBlock
import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdShapeEntry
import LongTails.Proofs.SeparableLogisticExtremeMargin.EntryBlock
import LongTails.Proofs.SeparableLogisticExtremeMargin.PhysicalBoundary

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}

noncomputable def density (p : Shell E) (gate : Bool) := if gate then p.win.νG else p.win.μ
noncomputable def load (p : Shell E) (r : Read) (gate : Bool) := if gate then N p.win.νG r.2 else N p.win.μ r.1
noncomputable def Cloud.avg (C : Cloud I p) (w : Full p) (gate : Bool) := countMass (density p gate)
  (fun t => load p (C.read w t) gate) (load p (C.read w p.win.time) gate) p.win.time/((p.win.time:ℝ)+3/2)

omit [CompleteSpace E] in
lemma load_lip (p : Shell E) {r s : Read} {e : ℝ} (b : LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.close r s e) (gate : Bool) :
    |load p r gate-load p s gate|≤2*e := by
  obtain ⟨a,d,_⟩ := controls b (show p.win.μ∈Set.Icc (0:ℝ) 1 by exact ⟨by linarith only [p.win.μbox.1],by linarith only [p.win.μbox.2]⟩)
    (show p.win.νG∈Set.Icc (0:ℝ) 1 by exact ⟨by linarith only [p.win.νbox.1],by linarith only [p.win.νbox.2]⟩)
  cases gate
  · exact a
  · exact d

omit [CompleteSpace E] in
lemma ideal_load (p : Shell E) (t : ℕ) (b : Bool) : load p (proxy (live p t)) b=if t=p.win.time then (density p b)/2 else density p b := by
  obtain ⟨_,a,g⟩ := rates p.win.μ p.win.νG (live p t)
  cases b
  · change N p.win.μ (proxy (live p t)).1=if t=p.win.time then p.win.μ/2 else p.win.μ
    rw [a]
    by_cases h:t=p.win.time <;> simp [live,h]
    ring
  · change N p.win.νG (proxy (live p t)).2=if t=p.win.time then p.win.νG/2 else p.win.νG
    rw [g]
    by_cases h:t=p.win.time <;> simp [live,h]
    ring

lemma Cloud.avg_near (C : Cloud I p) (w : Full p) (b : Bool) : |C.avg w b-density p b|≤1/65536 := by
  let ε := 1/p.h^2000
  have hh : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have hp : (2:ℝ)^18≤p.h := (pow_le_pow_right₀ (by norm_num) (by norm_num : 18≤16384)).trans p.hlarge
  have raw (t) (ht:t≤p.win.time) := load_lip p (w.ideal C.ρ C.f C.y C.ratio.1 C.size C.fpos C.fn C.unit t ht) b
  have le : 2*ε≤1/65536 := by
    have bs := hp.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hh (show 1≤2000 by norm_num)))
    have e := one_div_le_one_div_of_le (show (0:ℝ)<2^18 by norm_num) bs
    dsimp only [ε];linarith only [e]
  apply count_near _ _ (by norm_num)
  · intro t ht
    have H := raw t ht.le
    rw [ideal_load p t b,ite_eq_right (Nat.ne_of_lt ht)] at H
    exact H.trans le
  · have H := raw p.win.time le_rfl
    rw [ideal_load p p.win.time b,ite_eq_left rfl] at H
    exact H.trans le

lemma Cloud.avg_lip (C : Cloud I p) (w v : Full p) (b : Bool) :
    |C.avg w b-C.avg v b|≤2*(dist w v/p.h^300) := by
  have ph : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have e := div_nonneg (dist_nonneg : 0≤dist w v) (pow_nonneg ph.le 300)
  have r (t) (ht : t≤p.win.time) := load_lip p (w.read_distance v C.ρ C.f C.y C.ratio.1 C.size C.fpos C.fn C.unit t ht) b
  exact count_lip _ _ _ _ _ _ (by linarith only [e]) (fun t ht => r t ht.le) (r _ le_rfl)

lemma seed_distance (w v : Full p) (t : ℕ) (ht : t≤p.win.time+1) :
    p.g*|massSum w.signals t-massSum v.signals t|≤dist w v/p.h^4000 ∧
    |massNow w.signals t-massNow v.signals t|≤dist w v/p.h^3900 := by
  have b (s : ℕ) := coordinates w v s
  have ax (s : ℕ) := mul_le_mul_of_nonneg_right (dist_le_pi_dist w v 2) (p.scale_pos s)
  exact w.signals.compare v.signals t dist_nonneg (p.win.unit_bounds.1 t ht).2
    (fun j _ => (b j).1.trans (ax j)) (fun j _ i => ((b j).2.1 i).trans (ax j))
    (fun j _ i => ((b j).2.2.1 i).trans (dist_le_pi_dist w v 3)) (fun i => ((b t).2.2.2.1 i).trans (dist_le_pi_dist w v 4))

noncomputable def Shell.den (p : Shell E) := p.h*p.g₀^2*((p.win.time:ℝ)+3/2)
noncomputable def Full.goal (w : Full p) := (p.win.target-p.win.seedStart + (sample w.core.1.out 0).1.1 -
  (p.g₀/8)*massSum w.signals (p.win.time+1))/p.den
noncomputable def Cloud.pitch (C : Cloud I p) (w : Full p) := scalar w.goal (C.avg w false) (C.avg w true)

omit [CompleteSpace E] in
lemma Shell.den_floor (p : Shell E) : 1≤p.den := by
  have a := p.win.duration.2.2.1
  have cap := (tiny_env p.toBurnEnv).2.1
  have R := p.win.reserve
  change _≤p.den/2 at a
  linarith only [a,p.win.positive.2.2.2,R,p.win.positive.1,cap]

lemma Full.goal_close (w : Full p) : |w.goal-(p.win.μ+3*p.win.νG)|≤1/65536 := by
  let e := (sample w.core.1.out 0).1.1
  let m := massSum w.signals (p.win.time+1)
  have d := w.signals.absolute (p.win.time+1) (p.win.unit_bounds.1 _ le_rfl).2
  have h := (norm_fst_le (sample w.core.1.out 0).1).trans ((norm_fst_le _).trans (sample_norm w.core.1.out 0))
  have hc : ‖w.core.1.out‖≤1/p.h^100 := by simpa only [Shell.top,disk,Metric.mem_closedBall,dist_zero_right] using w.core.1.spec
  have hp : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have huge : (2:ℝ)^24≤p.h := (pow_le_pow_right₀ (by norm_num) (by norm_num : 24≤16384)).trans p.hlarge
  have tiny (a : ℕ) (ha : 1≤a) : 1/p.h^a≤1/2^24 := one_div_le_one_div_of_le (by norm_num) <| huge.trans (by simpa only [pow_one] using pow_le_pow_right₀ h1 ha)
  have ep : |e|≤1/2^24 := (h.trans hc).trans (tiny 100 (by norm_num))
  have mp : m≥0 := d.1
  have q : |(p.g₀/8)*m|≤1/2^24 := by
    have e := tiny 4096 (by norm_num)
    have z := mul_le_mul_of_nonneg_right p.frame.2 mp
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (p.gp.le.trans p.frame.1) (by norm_num)) mp)]
    have mz : p.g*m≤4/p.h^4096 := d.2.1
    rw [show 4/p.h^4096=4*(1/p.h^4096) by ring] at mz
    nlinarith only [z,mz,e]
  have den := p.den_floor
  have ce := div_le_self (show 0≤|e-(p.g₀/8)*m| by positivity) den
  have dur := p.win.duration.2.2.2
  change 0≤(p.win.target-p.win.seedStart)/p.den-(p.win.μ+3*p.win.νG) ∧ (p.win.target-p.win.seedStart)/p.den-(p.win.μ+3*p.win.νG)≤1/2^18 at dur
  rw [show w.goal-(p.win.μ+3*p.win.νG)=((p.win.target-p.win.seedStart)/p.den-(p.win.μ+3*p.win.νG))+(e-(p.g₀/8)*m)/p.den by unfold Full.goal e m;ring]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_pos (by linarith only [den] : 0<p.den),abs_of_nonneg dur.1]
  linarith only [dur.2,ce,abs_sub e ((p.g₀/8)*m),ep,q]

lemma Cloud.pitch_box (C : Cloud I p) (w : Full p) : C.pitch w∈Set.Icc (2:ℝ) 4 ∧
    1/128≤C.avg w true ∧ w.goal=C.avg w false + C.pitch w*C.avg w true := by
  have H := mean_fraction p.win.νbox.1 w.goal_close (C.avg_near w false) (C.avg_near w true)
  change 1/128≤C.avg w true ∧ |C.pitch w-3|≤1/64 ∧ _ at H
  exact ⟨⟨by linarith only [(abs_le.mp H.2.1).1],by linarith only [(abs_le.mp H.2.1).2]⟩,H.1,H.2.2⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.ClockTrack LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}

lemma Full.terminal_lip (w v : Full p) (j b : Bool) : |w.terminal j b-v.terminal j b|≤32*dist (w 0) (v 0) := by
  have a := sample_gap w.core.1.out v.core.1.out 0
  have y := (norm_le_pi_norm ((sample w.core.1.out 0-sample v.core.1.out 0).2) j).trans ((norm_snd_le _).trans a)
  have cap : dist w.core.1.out v.core.1.out≤dist (w 0) (v 0) := le_max_left ..
  rw [dist_eq_norm] at cap
  unfold Full.terminal
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<32)]
  exact mul_le_mul_of_nonneg_left (y.trans cap) (by norm_num)

lemma Cloud.kick_gain (C : Cloud I p) (w v : Full p) (t : ℕ) (ht : t≤p.win.time) (j b : Bool) :
    |C.kick w t j b-C.kick v t j b|≤dist w v/p.h^290 := by
  obtain ⟨_,q⟩ := seed_distance w v t (by omega)
  exact kick_lip _ _ _ _ _ _ _ _ _ _ _ (w.read_distance v C.ρ C.f C.y C.ratio.1 C.size C.fpos C.fn C.unit t ht)
    (p.win.unit_bounds.1 t (by omega)).2 dist_nonneg q (((coordinates w v t).2.2.2.1 (j,b)).trans (dist_le_pi_dist w v 4))
    ⟨by linarith only [p.win.μbox.1],by linarith only [p.win.μbox.2]⟩ ⟨by linarith only [p.win.νbox.1],by linarith only [p.win.νbox.2]⟩

lemma Cloud.fast_gain (C : Cloud I p) (w v : Full p) {A : ℝ} (ap : 0≤A) (core : dist (w 0) (v 0)≤A) (axes : dist (w 2) (v 2)≤A) :
    dist (C.fastBlock w) (C.fastBlock v)≤p.h^8*A+dist w v/p.h^60 := by
  have hh : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  let δ := dist w v/p.h^290
  have dp : 0≤δ := div_nonneg dist_nonneg (pow_nonneg hh.le _)
  let K := p.h*A+8*δ
  have kp : 0≤K := add_nonneg (mul_nonneg hh.le ap) (by positivity)
  have den : dist w v/p.h^3900≤δ := div_le_div_of_nonneg_left dist_nonneg (pow_pos hh _) (pow_le_pow_right₀ h1 (by norm_num))
  have slo (t : ℕ) (ht : t≤p.win.time) (j) : |trueSlow w.signals j t-trueSlow v.signals j t|≤K := by
    have a := (signal_distance w v t (by omega)).2 j
    have sc := (p.win.unit_bounds.1 t (by omega)).1
    have u := mul_le_mul axes (by linarith only [sc,p.win.cap,hh] : axisScale p.h p.g t≤p.h) (p.scale_pos t) ap
    apply a.trans;dsimp only [K]
    rw [show 8*dist w v/p.h^3900=8*(dist w v/p.h^3900) by ring]
    nlinarith only [u,den]
  have ck (t : ℕ) (ht : t≤p.win.time) (j b) : |C.kick w t j b-C.kick v t j b|≤K := (C.kick_gain w v t ht j b).trans (by
    change δ≤p.h*A+8*δ;linarith only [dp,mul_nonneg hh.le ap])
  have cap : 216*K≤p.h^8*A+dist w v/p.h^60 := by
    have H := pow_le_pow_right₀ h1 (show 1≤7 by norm_num)
    rw [pow_one] at H
    have F := mul_le_mul_of_nonneg_right ((show 216≤p.h by linarith only [p.toBurnEnv.hp]).trans H) (mul_nonneg hh.le ap)
    have U := pow_le_pow_right₀ h1 (show 1≤230 by norm_num)
    rw [pow_one] at U
    have B : (1728:ℝ)≤p.h := (show (1728:ℝ)≤2^11 by norm_num).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by norm_num : 11≤16384)).trans p.hlarge)
    have e : 1728*δ≤dist w v/p.h^60 := by
      dsimp only [δ];rw [show p.h^290=p.h^60*p.h^230 by ring];field_simp
      nlinarith only [mul_le_mul_of_nonneg_right (B.trans U) (dist_nonneg : 0≤dist w v)]
    dsimp only [K];nlinarith only [F,e]
  have pos := kp.trans <| (le_mul_of_one_le_left kp (show (1:ℝ)≤216 by norm_num)).trans cap
  apply (dist_pi_le_iff pos).mpr;intro j
  apply (dist_pi_le_iff pos).mpr;intro t
  change dist (fast C.machine (C.interface w) (C.datum w) p.win.time j t) (fast C.machine (C.interface v) (C.datum v) p.win.time j t)≤_
  apply (dist_pi_le_iff pos).mpr;intro b
  apply (fast_lip C.machine (C.interface w) (C.interface v) (C.datum w) (C.datum v) p.win.time kp rfl ?_ ?_ ?_ ?_ ?_ j t b).trans cap
  · intro j b
    apply (w.terminal_lip v j b).trans
    dsimp only [K];nlinarith only [mul_le_mul_of_nonneg_left core (show (0:ℝ)≤32 by norm_num),mul_le_mul_of_nonneg_right p.toBurnEnv.hp ap,ap,dp]
  · exact ck _ le_rfl false
  · exact slo _ le_rfl false
  · intro j t ht;exact slo (min t p.win.time) (min_le_right ..) j
  · intro j t ht;exact ck (min t p.win.time) (min_le_right ..) j

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}

lemma Cloud.entry_gain (C : Cloud I p) (w v : Full p) {A : ℝ} (ap : 0≤A) (axes : dist (w 2) (v 2)≤A)
    (fast : dist (w 3) (v 3)≤A) : dist (C.entryBlock w) (C.entryBlock v)≤p.h^8*A+dist w v/p.h^60 := by
  let T := p.win.time
  let K := dist w v
  have kp : 0≤K := dist_nonneg
  have hh : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have gcap := (tiny_env p.toBurnEnv).2.2
  have g₀ := p.gp.le
  have ν : 0<p.ν := by linarith only [p.νbox.1]
  have big : (16:ℝ)*p.h≤p.h^8 := by
    have l := pow_le_pow_right₀ h1 (show 1≤7 by norm_num)
    rw [pow_one] at l;nlinarith only [mul_le_mul_of_nonneg_right ((show (16:ℝ)≤p.h by linarith only [p.toBurnEnv.hp]).trans l) hh.le]
  have ad := mul_le_mul_of_nonneg_right big ap
  have sup := p.win.unit_bounds.1
  have sc (t : ℕ) (t₀ : t≤T+1) : axisScale p.h p.g t≤p.h := by linarith only [(sup t t₀).1,p.win.cap,hh]
  have fade := absorb p kp (show 60<200 by norm_num)
  have dn (j : ℕ) (hj : 200≤j) : K/p.h^j≤K/p.h^200 := div_le_div_of_nonneg_left kp (pow_pos hh _) (pow_le_pow_right₀ h1 hj)
  have dpos : 0≤K/p.h^200 := div_nonneg kp (pow_nonneg hh.le _)
  have final : 16*(p.h*A)+16*(K/p.h^200)≤p.h^8*A+K/p.h^60 := by nlinarith only [ad,fade,dpos]
  have u (t : ℕ) (t₀ : t≤T+1) (j) : |w.signals.U t j-v.signals.U t j|≤p.h*A :=
    ((coordinates w v t).2.1 j).trans ((mul_le_mul axes (sc t t₀) (p.scale_pos t) ap).trans_eq (mul_comm ..))
  have slo (j) : |trueSlow w.signals j (T+1)-trueSlow v.signals j (T+1)|≤p.h*A+8*(K/p.h^200) := by
    apply ((signal_distance w v (T+1) le_rfl).2 j).trans
    have ax := mul_le_mul axes (sc (T+1) le_rfl) (p.scale_pos (T+1)) ap
    rw [show 8*dist w v/p.h^3900=8*(K/p.h^3900) by dsimp only [K];ring]
    nlinarith only [ax,dn 3900 (by norm_num)]
  have Z := (seed_distance w v (T+1) le_rfl).1
  have nm := (C.drift_response w v T le_rfl).2
  have gz : p.h*p.g^2≤1 := by nlinarith only [mul_le_mul_of_nonneg_right (tiny_env p.toBurnEnv).2.1 p.gp.le,gcap]
  have pos : 0≤p.h^8*A+K/p.h^60 := add_nonneg (mul_nonneg (pow_nonneg hh.le _) ap) (div_nonneg kp (pow_nonneg hh.le _))
  apply max_le
  · apply (dist_pi_le_iff pos).mpr;intro j
    apply (dist_pi_le_iff pos).mpr;intro b
    change |C.feature w j b-C.feature v j b|≤_
    rw [show C.feature w j b-C.feature v j b=4*(w.sl 0 (j,b)-v.sl 0 (j,b))/(p.h*p.ν) by unfold Cloud.feature;ring,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (mul_pos hh ν)]
    apply le_trans _ final
    have px : 1≤p.h*p.ν := by nlinarith only [mul_le_mul p.toBurnEnv.hp p.νbox.1 (by norm_num) hh.le]
    have s := ((coordinates w v 0).2.2.1 (j,b)).trans fast
    have o := div_le_self (mul_nonneg (by norm_num : (0:ℝ)≤4) (abs_nonneg (w.sl 0 (j,b)-v.sl 0 (j,b)))) px
    calc _ ≤4*|w.sl 0 (j,b)-v.sl 0 (j,b)| := o
         _ ≤_ := by nlinarith only [s,ap,dpos,mul_le_mul_of_nonneg_right h1 ap]
  · apply max_le
    · apply (dist_pi_le_iff pos).mpr;intro j
      change |C.slowFinal w j-C.slowFinal v j|≤_
      let S := fun (x : Full p) => x.S (T+1) j
      have ss : |S w-S v|≤2*A := by
        rw [show S w-S v=(w.sl (T+1) (j,true)-v.sl (T+1) (j,true))+(w.sl (T+1) (j,false)-v.sl (T+1) (j,false)) by unfold S Full.S;ring]
        exact (abs_add_le ..).trans (by linarith only [((coordinates w v (T+1)).2.2.1 (j,true)).trans fast,((coordinates w v (T+1)).2.2.1 (j,false)).trans fast])
      let q := fun (x : Full p) => -(2048:ℝ)*F p.win.μ p.win.νG (C.read x T) j
      let H := fun (x : Full p) => trueSlow x.signals j (T+1)
      let U := fun (x : Full p) t => x.signals.U t j
      have id (x : Full p) : C.slowFinal x j=U x T+H x-U x (T+1)+(p.h*p.g^2)*q x+(4*(16*p.g)^2)*S x := by
        unfold Cloud.slowFinal H U S q trueSlow;dsimp only [T];ring
      let X := U w T-U v T
      let Y := H w-H v
      let Z := U w (T+1)-U v (T+1)
      let Q := (p.h*p.g^2)*(q w-q v)
      let V := (4*(16*p.g)^2)*(S w-S v)
      rw [show C.slowFinal w j-C.slowFinal v j=X+Y-Z+Q+V by rw [id,id];dsimp only [X,Y,Z,Q,V];ring]
      have h := (abs_add_le (X+Y-Z+Q) V).trans (add_le_add (abs_add_le (X+Y-Z) Q) (le_refl _))
      have k := (abs_sub (X+Y) Z).trans (add_le_add (abs_add_le X Y) (le_refl _))
      have c0 : 0≤(p.h*p.g^2) := mul_nonneg hh.le (sq_nonneg _)
      have c1 : 0≤4*(16*p.g)^2 := by positivity
      have c2 : 4*(16*p.g)^2≤1 := by nlinarith only [pow_le_pow_left₀ g₀ gcap 2]
      have qcap : |Q|≤K/p.h^200 := by dsimp only [Q];rw [abs_mul,abs_of_nonneg c0];exact (mul_le_of_le_one_left (abs_nonneg _) gz).trans (nm j)
      have vcap : |V|≤2*A := by dsimp only [V];rw [abs_mul,abs_of_nonneg c1];exact (mul_le_of_le_one_left (abs_nonneg _) c2).trans ss
      have xcap : |X|≤p.h*A := u T (by omega) j
      have ycap : |Y|≤p.h*A+8*(K/p.h^200) := slo j
      have zcap : |Z|≤p.h*A := u _ le_rfl j
      exact le_trans (by linarith only [h,k,qcap,vcap,xcap,ycap,zcap,dpos,ap,mul_le_mul_of_nonneg_right h1 ap]) final
    · change |w.seedFinal-v.seedFinal|≤_
      rw [show w.seedFinal-v.seedFinal=(p.g/4)*(massSum w.signals (T+1)-massSum v.signals (T+1)) by unfold Full.seedFinal;dsimp only [T];ring,abs_mul,abs_of_nonneg (by positivity : 0≤p.g/4)]
      apply le_trans _ final
      nlinarith only [Z,dn 4000 (by norm_num),dpos,mul_nonneg hh.le ap]

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
variable {p : Shell E}

lemma Full.coreDistance (w v : Full p) : ‖w.core.1.out-v.core.1.out‖≤dist (w 0) (v 0) := by
  rw [←dist_eq_norm];exact le_max_left ..

lemma Full.goal_gain (w v : Full p) : |w.goal-v.goal|≤dist (w 0) (v 0)+dist w v/p.h^4000 := by
  let T := p.win.time
  have h := (seed_distance w v (T+1) le_rfl).1
  have u := (norm_fst_le (sample w.core.1.out 0-sample v.core.1.out 0).1).trans ((norm_fst_le _).trans ((sample_gap ..).trans (w.coreDistance v)))
  change |(sample w.core.1.out 0).1.1-(sample v.core.1.out 0).1.1|≤_ at u
  let M := massSum w.signals (T+1)-massSum v.signals (T+1)
  have m : |(p.g₀/8)*M|≤dist w v/p.h^4000 := by
    rw [abs_mul,abs_of_nonneg (div_nonneg (p.gp.le.trans p.frame.1) (by norm_num) : 0≤p.g₀/8)]
    have g : p.g₀/8≤p.g := by linarith only [p.frame.2,p.gp]
    exact (mul_le_mul_of_nonneg_right g (abs_nonneg _)).trans h
  let z := (sample w.core.1.out 0).1.1-(sample v.core.1.out 0).1.1
  rw [show w.goal-v.goal=(z-(p.g₀/8)*M)/p.den by unfold Full.goal M z;dsimp only [T];ring,abs_div,abs_of_pos (by linarith only [p.den_floor] : 0<p.den)]
  exact (div_le_self (abs_nonneg _) p.den_floor).trans ((abs_sub ..).trans (add_le_add u m))

lemma Cloud.pitch_gain (C : Cloud I p) (w v : Full p) : |C.pitch w-C.pitch v|≤p.h^8*dist (w 0) (v 0)+dist w v/p.h^60 := by
  have h0 : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have B := C.pitch_box v
  have u : |C.pitch v|≤4 := abs_le.mpr ⟨by linarith only [B.1.1],B.1.2⟩
  have H := mean_response (t:=w.goal) (c:=C.avg w false) (C.pitch_box w).2.1 (by linarith only [B.2.1]) u
  change |C.pitch w-C.pitch v|≤_ at H
  have d := w.goal_gain v
  have room := absorb p (x:=dist w v) dist_nonneg (show 60<300 by norm_num)
  have shrink := div_le_div_of_nonneg_left (dist_nonneg : 0≤dist w v) (pow_pos h0 300) (pow_le_pow_right₀ h1 (show 300≤4000 by norm_num))
  have s : 0≤dist w v/p.h^300 := div_nonneg dist_nonneg (pow_nonneg h0.le _)
  have c := (show (128:ℝ)≤p.h by linarith only [p.toBurnEnv.hp]).trans (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1≤8 by norm_num))
  nlinarith only [H,d,C.avg_lip w v true,C.avg_lip w v false,shrink,room,s,mul_le_mul_of_nonneg_right c (dist_nonneg : 0≤dist (w 0) (v 0))]

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse
open scoped RealInnerProductSpace
variable {k : ℕ} {F : Model k} {I : Type} [Fintype I]

structure MainData (F : Model k) {p : Shell (centerSpace F)} (B : BulkFrame I p) where
  x : ℕ→Node F
  normalized : (∑ i : Site k,F.π i.1)=1
  kernel : ResponseKernel (T:=p.Tm) F x normalized p.h B.ρ
  mean : ℕ→ℝ
  center : ℕ→centerSpace F
  warm : ∀ t<p.Tm,16*(p.win.Q+64)+2≤mean t
  horizon : (p.Tm:ℝ)*p.g^2≤p.h
  leaves : ∀ t<p.Tm,‖center t‖*p.κ≤mean t/4
  wide : ∀ t<p.Tm,mean t≤p.h^4 ∧ ‖center t‖≤p.h^4

variable {p : Shell (centerSpace F)} {B : BulkFrame I p}
noncomputable def BulkFrame.aux (B : BulkFrame I p) : AuxData :=
  ⟨p.h,p.g,p.g₀,4*B.mover,p.ν,fun _ _ => 0,p.toBurnEnv.hp,p.gp,by linarith only [p.gmax],p.frame,
    ⟨by linarith only [B.mbox.1],by linarith only [B.mbox.2]⟩,⟨by linarith only [p.νbox.1],p.νbox.2⟩,by intro;simp⟩

noncomputable def MainData.G (D : MainData F B) (w : Full p) (s : ℕ) (j _ : Bool) :=
  w.gate.1.out*D.mean s + sign j*⟪w.gate.2.out,D.center s⟫/B.ρ
noncomputable def MainData.input (D : MainData F B) (w : Full p) : ShootData (centerSpace F) p.win.Q p.Tm := by
  have ell : w.gate.1.out∈Set.Icc (2:ℝ) 4 := w.gate.1.spec
  refine ⟨⟨fun j => (w.entry.2.1 j).out,fun _ => 0,w.entry.2.2.out/p.g⟩,
    ⟨fun j b => w.shape (j,b),fun j b => w.signals.vcap (j,b)⟩,w.gate.1.out,w.gate.2.out,D.G w,
    fun j => (w.entry.2.1 j).spec.1,fun _ => rfl,div_nonneg w.entry.2.2.spec.1 p.gp.le,
    abs_le.mpr ⟨by linarith only [ell.1],ell.2⟩,w.gateSize B.size,?_⟩
  intro t ht j b
  have gp : 0<B.ρ := by linarith only [B.ratio.1]
  have m0 : 0≤D.mean t := by linarith only [D.warm t ht,p.win.positive.1]
  have dir : ‖w.gate.2.out‖≤p.κ := by simpa only [Shell.gate,disk,Metric.mem_closedBall,dist_zero_right] using w.gate.2.spec
  have a := (abs_real_inner_le_norm w.gate.2.out (D.center t)).trans (mul_le_mul_of_nonneg_right dir (norm_nonneg _))
  have bnd : |sign j*⟪w.gate.2.out,D.center t⟫/B.ρ|≤D.mean t/2 := by
    rw [abs_div,abs_mul,show |sign j|=1 by cases j <;> norm_num [sign],one_mul,abs_of_pos gp,div_le_iff₀ gp]
    nlinarith only [a,D.leaves t ht,mul_le_mul_of_nonneg_right B.ratio.1 m0]
  unfold MainData.G;nlinarith only [mul_le_mul_of_nonneg_right ell.1 m0,D.warm t ht,p.win.positive.1,(abs_le.mp bnd).1]

noncomputable def MainData.force (D : MainData F B) (w : Full p) :=
  report B.aux (D.input w) B.ρ (p.win.νG/2) D.mean w.core.1.out
noncomputable def MainData.apply (D : MainData F B) (w : Full p) := regenerate D.kernel (D.force w) w.core.1.out

lemma Full.tube (w : Full p) : ‖w.core.1.out‖≤1/p.h^100 ∧ ‖w.core.1.out‖≤1/4 := by
  have c : ‖w.core.1.out‖≤1/p.h^100 := by simpa only [Shell.top,disk,Metric.mem_closedBall,dist_zero_right] using w.core.1.spec
  have hp : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have hh : 4≤p.h^100 := (by linarith only [p.toBurnEnv.hp] : 4≤p.h).trans (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1≤100 by norm_num))
  exact ⟨c,c.trans (one_div_le_one_div_of_le (by norm_num) hh)⟩

lemma MainData.inside (D : MainData F B) (w : Full p) : ‖D.apply w‖≤1/p.h^100 := by
  apply regen_cap _ _ _ w.tube.1
  exact report_zero B.aux (D.input w) D.mean w.core.1.out p.win.cold D.horizon B.ratio
    ⟨by linarith only [p.win.νbox.1],by linarith only [p.win.νbox.2]⟩ (w.tube.2.trans (by norm_num)) (fun t ht => by linarith only [D.warm t ht])

lemma MainData.gate_response (D : MainData F B) (w v : Full p) (s : ℕ) (hs : s<p.Tm) (j b : Bool) :
    |D.G w s j b-D.G v s j b|≤p.h^6*dist w v := by
  have hh : 0<p.h := by linarith only [p.toBurnEnv.hp]
  have h1 : 1≤p.h := by linarith only [p.toBurnEnv.hp]
  have kp := dist_nonneg (x:=w) (y:=v)
  have dl : dist w.gate.1.out v.gate.1.out≤dist w v := (show dist w.gate.1.out v.gate.1.out≤dist (w 1) (v 1) from le_max_left ..).trans (dist_le_pi_dist w v 1)
  have dv : dist w.gate.2.out v.gate.2.out≤dist w v := (show dist w.gate.2.out v.gate.2.out≤dist (w 1) (v 1) from le_max_right ..).trans (dist_le_pi_dist w v 1)
  have m0 : 0≤D.mean s := by linarith only [D.warm s hs,p.win.positive.1]
  have gp : 0<B.ρ := by linarith only [B.ratio.1]
  have dir := (abs_real_inner_le_norm (w.gate.2.out-v.gate.2.out) (D.center s)).trans (mul_le_mul (by rwa [←dist_eq_norm]) (D.wide s hs).2 (norm_nonneg _) kp)
  have base := mul_le_mul dl (D.wide s hs).1 m0 kp
  have T : |sign j*⟪w.gate.2.out-v.gate.2.out,D.center s⟫/B.ρ|≤2*p.h^4*dist w v := by
    rw [abs_div,abs_mul,show |sign j|=1 by cases j <;> norm_num [sign],one_mul,abs_of_pos gp,div_le_iff₀ gp]
    nlinarith only [dir,mul_le_mul_of_nonneg_right B.ratio.1 (mul_nonneg (pow_nonneg hh.le 4) kp)]
  rw [show D.G w s j b-D.G v s j b=(w.gate.1.out-v.gate.1.out)*D.mean s + sign j*⟪w.gate.2.out-v.gate.2.out,D.center s⟫/B.ρ by unfold MainData.G;rw [inner_sub_left];ring]
  apply (abs_add_le ..).trans;rw [abs_mul,abs_of_nonneg m0]
  have sq : 3≤p.h^2 := by nlinarith only [sq_nonneg (p.h-2),p.toBurnEnv.hp]
  change |w.gate.1.out-v.gate.1.out| * D.mean s≤_ at base
  nlinarith only [base,T,mul_le_mul_of_nonneg_right sq (mul_nonneg (pow_nonneg hh.le 4) kp)]

lemma MainData.apply_lip (D : MainData F B) (w v : Full p) : ‖D.apply w-D.apply v‖≤dist w v/p.h^70 := by
  have row : dist w.entry.2 v.entry.2≤dist (w 4) (v 4) := le_max_right ..
  have z : dist w.entry.2.2.out v.entry.2.2.out≤dist w v := (show dist w.entry.2.2.out v.entry.2.2.out≤dist w.entry.2 v.entry.2 from le_max_right ..).trans (row.trans (dist_le_pi_dist w v 4))
  have U (j) : dist (w.entry.2.1 j).out (v.entry.2.1 j).out≤dist w v := (dist_le_pi_dist w.entry.2.1 v.entry.2.1 j).trans <|
    (show dist w.entry.2.1 v.entry.2.1≤dist w.entry.2 v.entry.2 from le_max_left ..).trans (row.trans (dist_le_pi_dist w v 4))
  have core := (w.coreDistance v).trans (dist_le_pi_dist w v 0)
  apply regenerate_lip _ _ _ _ _ w.tube.1 v.tube.1 core
  apply report_stability B.aux (D.input w) (D.input v) D.mean _ _ p.win.cold D.horizon B.ratio
    ⟨by linarith only [p.win.νbox.1],by linarith only [p.win.νbox.2]⟩ w.tube.2 v.tube.2 D.warm dist_nonneg core U _ _ _ _ (D.gate_response w v)
  · change p.g*|w.entry.2.2.out/p.g-v.entry.2.2.out/p.g|≤_
    rw [←sub_div,abs_div,abs_of_pos p.gp,mul_div_cancel₀ _ p.gp.ne']
    exact z
  · exact fun j b => ((coordinates w v 0).2.2.2.1 (j,b)).trans (dist_le_pi_dist w v 4)
  · exact (show dist w.gate.1.out v.gate.1.out≤dist (w 1) (v 1) from le_max_left ..).trans (dist_le_pi_dist w v 1)
  · rw [←dist_eq_norm]
    exact (show dist w.gate.2.out v.gate.2.out≤dist (w 1) (v 1) from le_max_right ..).trans (dist_le_pi_dist w v 1)

end LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox

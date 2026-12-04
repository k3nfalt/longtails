import LongTails.Proofs.SeparableLogisticExtremeMargin.BurnAxes
import LongTails.Proofs.SeparableLogisticExtremeMargin.BurnSeedPhysical

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Seed

structure Window (p : BurnEnv) where
  target : ℝ
  Q : ℝ
  μ : ℝ
  νG : ℝ
  μbox : μ∈Set.Icc (1/128:ℝ) (5/32)
  νbox : νG∈Set.Icc (1/64:ℝ) (1/32)
  cap : target≤p.h/2^44
  reserve : 2^20*(Q+64)≤target
  cold : 2000*Real.log p.h≤Q

noncomputable def Window.seedStart {p : BurnEnv} (_ : Window p) := p.h*p.ν*p.g₀/16
noncomputable def Window.time {p : BurnEnv} (w : Window p) := bulkCount w.target w.seedStart (p.h*p.g₀^2) w.μ w.νG

lemma tiny_env (p : BurnEnv) : p.g≤1/p.h^4096 ∧ p.h*p.g≤1 ∧ p.g≤1/32768 := by
  have hp : 0<p.h := by linarith only [p.hp]
  have h1 : 1≤p.h := by linarith only [p.hp]
  have z := LongTails.Proofs.SeparableLogisticExtremeMargin.SeedAxes.leak_budget 0 p.hlarge p.gp (by linarith only [p.gmax]) p.ultra
    (a:=p.h) ⟨hp.le,le_rfl⟩ (by simp;positivity)
  simp only [Nat.cast_zero,mul_zero,add_zero,Real.log_one,mul_one] at z
  have pow := pow_le_pow_right₀ h1 (show 1≤4096 by norm_num)
  rw [pow_one] at pow
  have cap := z.trans (one_div_le_one_div_of_le hp pow)
  have h32768 : 32768≤p.h := (show (32768:ℝ)=(2:ℝ)^15 by norm_num).le.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by norm_num : 15≤16384)).trans p.hlarge)
  exact ⟨z,by nlinarith only [(le_div_iff₀ hp).mp cap],cap.trans (one_div_le_one_div_of_le (by norm_num) h32768)⟩

lemma Window.positive {p : BurnEnv} (w : Window p) : 0≤w.Q ∧ 1≤w.target ∧
    w.seedStart∈Set.Icc (0:ℝ) (p.h*p.g/8) := by
  have hp : 0≤p.h := by linarith only [p.hp]
  have Q := (mul_nonneg (by norm_num : (0:ℝ)≤2000) (Real.log_nonneg (by linarith only [p.hp] : 1≤p.h))).trans w.cold
  have pν := mul_le_mul_of_nonneg_left p.νbox.2 hp
  have pos := p.gp.trans_le p.frame.1
  have e := mul_le_mul pν p.frame.2 pos.le (mul_nonneg hp (by norm_num))
  exact ⟨Q,by linarith only [w.reserve,Q],⟨by dsimp [Window.seedStart];positivity [p.νbox.1,pos],by dsimp [Window.seedStart];nlinarith only [e]⟩⟩

lemma Window.duration {p : BurnEnv} (w : Window p) :
    let τ := (w.time:ℝ)+3/2
    2^19≤τ ∧ p.h*p.g₀^2*τ/32≤w.target-w.seedStart ∧ w.target-w.seedStart≤p.h*p.g₀^2*τ/2 ∧
    0≤(w.target-w.seedStart)/(p.h*p.g₀^2*τ)-(w.μ+3*w.νG) ∧
    (w.target-w.seedStart)/(p.h*p.g₀^2*τ)-(w.μ+3*w.νG)≤1/2^18 := by
  have hp : 0<p.h := by linarith only [p.hp]
  have gp := p.gp.trans_le p.frame.1
  have cut := tiny_env p
  have hc : p.h*p.g₀^2≤4/32768 := by
    have h₁ := (pow_le_pow_left₀ gp.le p.frame.2 2)
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul cut.2.1 cut.2.2 p.gp.le (by norm_num)]
  have m : w.μ+3*w.νG≤1/4 := by linarith only [w.μbox.2,w.νbox.2]
  have positive : 0<w.μ+3*w.νG := by linarith only [w.μbox.1,w.νbox.1]
  have rr : (2:ℝ)^20≤(w.target-w.seedStart)/(p.h*p.g₀^2*(w.μ+3*w.νG)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [w.positive.2.2.2,cut.2.1,w.reserve,w.positive.1,
      mul_le_mul hc m positive.le (by norm_num)]
  obtain ⟨T,l,h,lo,up⟩ := length_choice (mul_pos hp (sq_pos_of_pos gp)) w.μbox w.νbox rr
  exact ⟨T,lo,up,l,h⟩

lemma Window.unit_bounds {p : BurnEnv} (w : Window p) :
    (∀ i≤w.time+1,axisScale p.h p.g i≤34*w.target ∧ (i:ℝ)*p.g^2≤2*p.h) ∧
    w.target≤4*axisScale p.h p.g w.time := by
  obtain ⟨N,lo,up,_⟩ := w.duration
  have hp : 0<p.h := by linarith only [p.hp]
  have g0 := p.gp.trans_le p.frame.1
  have tpos : 3≤(w.time:ℝ) := by linarith only [N]
  have sq := pow_le_pow_left₀ p.gp.le p.frame.1 2
  have sq' := pow_le_pow_left₀ g0.le p.frame.2 2
  have scalep := mul_nonneg hp.le (sq_nonneg p.g₀)
  have hp2 := mul_le_mul_of_nonneg_left sq hp.le
  have gu : p.h*p.g≤1 := (tiny_env p).2.1
  constructor
  · intro i hi
    have inn : (i:ℝ)≤(w.time:ℝ)+1 := by exact_mod_cast hi
    have a := mul_le_mul hp2 (show (i:ℝ)≤(w.time:ℝ)+3/2 by linarith only [inn]) (Nat.cast_nonneg i) scalep
    have T : p.h*((i:ℝ)*p.g^2)≤32*w.target := by nlinarith only [a,lo,w.positive.2.2.1]
    refine ⟨by unfold axisScale; nlinarith only [T,gu,w.positive.2.1],?_⟩
    have hcap : 32*w.target≤p.h := by linarith only [w.cap,p.hp]
    have h2 : 1≤2*p.h := by linarith only [p.hp]
    nlinarith only [T,hcap,mul_le_mul_of_nonneg_left h2 hp.le,hp]
  · have a := mul_le_mul_of_nonneg_left sq' hp.le
    have t := mul_le_mul a (show ((w.time:ℝ)+3/2)/2≤(w.time:ℝ) by linarith only [tpos]) (by positivity : 0≤((w.time:ℝ)+3/2)/2) (by positivity : 0≤p.h*(2*p.g)^2)
    unfold axisScale
    nlinarith only [t,up,w.positive.2.2.2,mul_nonneg hp.le p.gp.le]

lemma Window.state_strip {p : BurnEnv} (w : Window p) (t : ℕ) (ht : t≤w.time+1) {A U z b : ℝ}
    (a₀ : A∈Set.Icc (axisScale p.h p.g t/256) (3*axisScale p.h p.g t))
    (u₀ : U∈Set.Icc (axisScale p.h p.g t/128) (8*axisScale p.h p.g t))
    (z₀ : z∈Set.Icc (0:ℝ) (4/p.h^4096)) (b₀ : b∈Set.Icc (0:ℝ) 4) :
    0≤A+b*z ∧ A+b*z≤(p.h/2048)/256 ∧
    (p.h*(16*p.g)^2≤U+b*z ∧ U+b*z≤p.h/2^22) ∧
    (w.time≤t → w.Q+35≤min (A+b*z) (U+b*z)) := by
  obtain ⟨bd,te⟩ := w.unit_bounds
  have hsize := (bd t ht).1
  have size := scale_pos (show 0<p.h by linarith only [p.hp]) p.gp t
  have zz := mul_le_mul b₀.2 z₀.2 z₀.1 (by norm_num)
  have zpos := mul_nonneg b₀.1 z₀.1
  have one : 1/p.h^4096≤1 := (div_le_one (by positivity [p.hp] : 0<p.h^4096)).mpr (one_le_pow₀ (by linarith only [p.hp] : 1≤p.h))
  have zcap : b*z≤1 := by
    apply zz.trans
    rw [show (4:ℝ)*(4/p.h^4096)=16/p.h^4096 by ring,div_le_one (by positivity [p.hp])]
    have P := pow_le_pow_right₀ (show 1≤p.h by linarith only [p.hp]) (by norm_num : 1≤4096)
    rw [pow_one] at P;linarith only [P,p.hp]
  have hg := (tiny_env p).2.2
  have tiny := mul_le_mul_of_nonneg_right hg (mul_nonneg (show 0≤p.h by linarith only [p.hp]) p.gp.le)
  have hs : p.h*p.g≤axisScale p.h p.g t := by unfold axisScale; linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg t) (show 0≤p.h by linarith only [p.hp])) (sq_nonneg p.g)]
  have large : (2:ℝ)^44≤p.h := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by norm_num : 44≤16384)).trans p.hlarge
  refine ⟨by linarith only [size,a₀.1,zpos],by linarith only [hsize,a₀.2,zcap,w.cap,large],⟨by nlinarith only [tiny,hs,u₀.1,zpos],by linarith only [hsize,u₀.2,zcap,w.cap,large]⟩,?_⟩
  intro ht'
  have mono := scale_max (show 0≤p.h by linarith only [p.hp]) p.gp.le _ _ ht'
  exact le_min (by linarith only [w.reserve,w.positive.1,te,mono,a₀.1,zpos]) (by linarith only [w.reserve,w.positive.1,te,mono,u₀.1,zpos])

end LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
open LongTails.Proofs.SeparableLogisticExtremeMargin.Seed LongTails.Proofs.SeparableLogisticExtremeMargin.SeedAxes

noncomputable def centerCoeff (p : BurnEnv) := (p.g₀/p.g)/8
noncomputable def slotCoeff (p : BurnEnv) (S : BurnSignal p) (j : Bool) :=
  2-512*p.g*(S.v (j,true)+S.v (j,false))
noncomputable def trueMean {p : BurnEnv} (S : BurnSignal p) (t : ℕ) :=
  S.A t+centerCoeff p*(p.g*massSum S t)
noncomputable def trueSlow {p : BurnEnv} (S : BurnSignal p) (j : Bool) (t : ℕ) :=
  S.U t j+slotCoeff p S j*(p.g*massSum S t)

lemma coefficient {p : BurnEnv} (S : BurnSignal p) (j : Bool) : centerCoeff p∈Set.Icc (0:ℝ) 4 ∧
    slotCoeff p S j∈Set.Icc (0:ℝ) 4 ∧ slotCoeff p S j*p.g=theta (16*p.g) (1/8) (S.v (j,true)) (S.v (j,false)) := by
  have gp := p.gp
  have v := abs_le.mp ((abs_add_le (S.v (j,true)) (S.v (j,false))).trans (add_le_add (S.vcap _) (S.vcap _)))
  have small := (tiny_env p).2.2
  have G : p.g₀/p.g≤2 := (div_le_iff₀ gp).mpr (by linarith only [p.frame.2])
  have g₀ : 0≤p.g₀/p.g := div_nonneg (gp.le.trans p.frame.1) gp.le
  have a := mul_le_mul_of_nonneg_left v.1 gp.le
  have b := mul_le_mul_of_nonneg_left v.2 gp.le
  refine ⟨⟨by unfold centerCoeff;linarith only [g₀],by unfold centerCoeff;linarith only [G]⟩,⟨?_,?_⟩,?_⟩
  · unfold slotCoeff;nlinarith only [small,a,b]
  · unfold slotCoeff;nlinarith only [small,a,b]
  · unfold slotCoeff theta;ring

lemma formula {p : BurnEnv} (S : BurnSignal p) (j : Bool) (t : ℕ) :
    trueMean S t=S.A t+(p.g₀/8)*massSum S t ∧
    trueSlow S j t=S.U t j+theta (16*p.g) (1/8) (S.v (j,true)) (S.v (j,false))*massSum S t := by
  unfold trueMean trueSlow
  constructor
  · unfold centerCoeff;field_simp [p.gp.ne']
  · rw [←(coefficient S j).2.2];ring

lemma BurnSignal.range {p : BurnEnv} (w : Window p) (S : BurnSignal p) (t : ℕ) (ht : t≤w.time+1) {P : ℝ} (pl : p.h/2048≤P)
    (a : S.A t≤3*axisScale p.h p.g t) (u : ∀ j,S.U t j∈Set.Icc (axisScale p.h p.g t/128) (8*axisScale p.h p.g t)) :
    trueMean S t∈Set.Icc (0:ℝ) (P/256) ∧ (∀ j,trueSlow S j t∈Set.Icc (p.h*(16*p.g)^2) (p.h/2^22)) ∧
    (w.time≤t → w.Q+35≤trueMean S t ∧ ∀ j,w.Q+35≤trueSlow S j t) := by
  have mass := S.absolute t tc
  have z : p.g*massSum S t∈Set.Icc (0:ℝ) (4/p.h^4096) := ⟨mul_nonneg p.gp.le mass.1,mass.2.1⟩
  have A (j) := w.state_strip t ht ⟨S.Apos t,a⟩ (u j) z (coefficient S j).1
  have U (j) := w.state_strip t ht ⟨S.Apos t,a⟩ (u j) z (coefficient S j).2.1
  have H := A false
  refine ⟨⟨H.1,by change S.A t+_≤_; linarith only [H.2.1,pl]⟩,fun j => (U j).2.2.1,fun k => ?_⟩
  exact ⟨((H.2.2.2 k).trans (min_le_left ..)),fun j => ((U j).2.2.2 k).trans (min_le_right ..)⟩
where tc := (w.unit_bounds.1 t ht).2

lemma compare_signals {p : BurnEnv} (S V : BurnSignal p) (t : ℕ) {K : ℝ} (kn : 0≤K) (tc : (t:ℝ)*p.g^2≤2*p.h)
    (a : ∀ j≤t,|S.A j-V.A j|≤K*axisScale p.h p.g j)
    (u : ∀ j≤t,∀ i,|S.U j i-V.U j i|≤K*axisScale p.h p.g j)
    (x : ∀ j≤t,∀ i,|S.X j i-V.X j i|≤K) (d : ∀ i,|S.v i-V.v i|≤K) :
    |trueMean S t-trueMean V t|≤|S.A t-V.A t|+8*K/p.h^3900 ∧
    ∀ j,|trueSlow S j t-trueSlow V j t|≤|S.U t j-V.U t j|+8*K/p.h^3900 := by
  obtain ⟨src,_⟩ := S.compare V t kn tc a u x d
  obtain ⟨_,vmax,_⟩ := V.absolute t tc
  have hp : 0<p.h := by linarith only [p.hp]
  have h1 : 1≤p.h := by linarith only [p.hp]
  let Z := p.g*massSum S t
  let W := p.g*massSum V t
  have ds : |Z-W|≤K/p.h^4000 := by dsimp only [Z,W];rw [←mul_sub,abs_mul,abs_of_pos p.gp];exact src
  have q : |W|≤4/p.h^4096 := by rw [abs_of_nonneg (mul_nonneg p.gp.le (V.absolute t tc).1)];exact vmax
  have sh (j) : |slotCoeff p S j-slotCoeff p V j|≤K := by
    rw [show slotCoeff p S j-slotCoeff p V j= -(512*p.g*((S.v (j,true)-V.v (j,true))+(S.v (j,false)-V.v (j,false)))) by unfold slotCoeff;ring,abs_neg,abs_mul,abs_of_nonneg (by positivity [p.gp] : 0≤512*p.g)]
    have hv := (abs_add_le ..).trans (add_le_add (d (j,true)) (d (j,false)))
    nlinarith only [mul_le_mul_of_nonneg_left hv (show 0≤512*p.g by positivity [p.gp]),mul_le_mul_of_nonneg_right (tiny_env p).2.2 kn,kn]
  have small := div_le_div_of_nonneg_left kn (pow_pos hp 3900) (pow_le_pow_right₀ h1 (by norm_num : 3900≤4000))
  have sm := div_le_div_of_nonneg_left (show (0:ℝ)≤4 by norm_num) (pow_pos hp 3900) (pow_le_pow_right₀ h1 (by norm_num : 3900≤4096))
  have one (f g : ℝ) (hf : f∈Set.Icc (0:ℝ) 4) (dif : |f-g|≤K) : |f*Z-g*W|≤8*K/p.h^3900 := by
    rw [show f*Z-g*W=f*(Z-W)+(f-g)*W by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hf.1]
    have aa := mul_le_mul hf.2 (ds.trans small) (abs_nonneg _) (by norm_num)
    have bb := mul_le_mul dif (q.trans sm) (abs_nonneg _) kn
    calc _ ≤ 4*(K/p.h^3900)+K*(4/p.h^3900) := add_le_add aa bb
         _ = _ := by ring
  constructor
  · rw [show trueMean S t-trueMean V t=(S.A t-V.A t)+(centerCoeff p*Z-centerCoeff p*W) by unfold trueMean Z W;ring]
    exact (abs_add_le ..).trans (add_le_add_right (one (centerCoeff p) (centerCoeff p) (coefficient S false).1 (by simpa using kn)) _)
  · intro j
    rw [show trueSlow S j t-trueSlow V j t=(S.U t j-V.U t j)+(slotCoeff p S j*Z-slotCoeff p V j*W) by unfold trueSlow Z W;ring]
    exact (abs_add_le ..).trans (add_le_add_right (one _ _ (coefficient S j).2.1 (sh j)) _)

end LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration

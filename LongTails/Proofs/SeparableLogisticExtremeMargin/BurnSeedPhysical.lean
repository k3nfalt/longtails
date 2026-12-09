import LongTails.Proofs.SeparableLogisticExtremeMargin.BurnSeedForm
import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdOrbit

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration

structure BurnEnv where
  h : ℝ
  g : ℝ
  g₀ : ℝ
  ν : ℝ
  hlarge : (2:ℝ)^16384≤h
  gp : 0<g
  gmax : g≤1/128
  frame : g₀∈Set.Icc g (2*g)
  νbox : ν∈Set.Icc (1/3:ℝ) 1
  ultra : h≤2^130*Real.log (1/g^2)

structure BurnSignal (p : BurnEnv) where
  A : ℕ→ℝ
  U : ℕ→Bool→ℝ
  X : ℕ→Features
  v : Features
  Apos : ∀ t,axisScale p.h p.g t/256≤A t
  Upos : ∀ t j,0≤U t j
  Xcap : ∀ t j,|X t j|≤p.h/256
  vcap : ∀ j,|v j|≤1/6

noncomputable def Bias {p : BurnEnv} (S : BurnSignal p) (t : ℕ) := seedBase p.h p.ν p.g p.g₀ (S.A t) (S.U t) (S.X t) S.v
noncomputable def slopeVal {p : BurnEnv} (S : BurnSignal p) := seedSlope p.g S.v
noncomputable def massSum {p : BurnEnv} (S : BurnSignal p) := collected p.h p.ν (slopeVal S) (Bias S)
noncomputable def massNow {p : BurnEnv} (S : BurnSignal p) := answer p.h p.ν (slopeVal S) (Bias S)

lemma BurnEnv.hp (p : BurnEnv) : 1024≤p.h := (show (1024:ℝ)≤2^16384 by
  rw [show (1024:ℝ)=2^10 by norm_num];exact pow_le_pow_right₀ (by norm_num) (by norm_num)).trans p.hlarge

lemma BurnEnv.thermal (p : BurnEnv) : Real.exp (-(p.h/4096))≤1/p.h^4096 ∧ p.h*Real.exp (-(p.h/4096))≤1/3 := by
  have hp : 0<p.h := by linarith only [p.hp]
  have h1 : 1≤p.h := by linarith only [p.hp]
  have room := LongTails.Proofs.SeparableLogisticExtremeMargin.SeedAxes.log_room p.hlarge
  have H : (4096:ℝ)*Real.log p.h≤p.h/4096 := by linarith only [room,Real.log_nonneg h1]
  have exp := Real.exp_le_exp.mpr H
  rw [show (4096:ℝ)=(4096:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hp] at exp
  have bound : Real.exp (-(p.h/4096))≤1/p.h^4096 := by rw [Real.exp_neg,←one_div];exact one_div_le_one_div_of_le (pow_pos hp _) exp
  refine ⟨bound,(mul_le_mul_of_nonneg_left bound hp.le).trans ?_⟩
  rw [show p.h^4096=p.h*p.h^4095 by ring];field_simp
  have up := pow_le_pow_right₀ h1 (show 1≤4095 by norm_num)
  rw [pow_one] at up
  linarith only [up,p.hp]

lemma BurnSignal.dbox {p : BurnEnv} (S : BurnSignal p) : slopeVal S∈Set.Icc (1/4:ℝ) 1 :=
  slope_box S.v ⟨p.gp.le,p.gmax⟩ S.vcap

lemma BurnSignal.floor {p : BurnEnv} (S : BurnSignal p) (t : ℕ) : slowUnit p.h p.g t/4096≤Bias S t :=
  floor_base t (S.U t) (S.X t) S.v (by linarith only [p.hp]) p.gp p.gmax p.frame p.νbox.1 (S.Apos t) (S.Upos t) (S.Xcap t) S.vcap

lemma BurnSignal.floor' {p : BurnEnv} (S : BurnSignal p) (t : ℕ) : p.h/4096≤Bias S t := by
  linarith only [S.floor t,slowUnit_lower (show 0≤p.h by linarith only [p.hp]) p.gp.le t]

lemma mass_rec {p : BurnEnv} (S : BurnSignal p) (t : ℕ) : massSum S 0=0 ∧
    massSum S (t+1)=massSum S t+p.h*p.ν*massNow S t ∧ massNow S t=Real.sigmoid (-(Bias S t+slopeVal S*massSum S t)) := by
  have d : 0<slopeVal S := by linarith only [S.dbox.1]
  constructor
  · unfold massSum collected state;simp
  constructor
  · unfold massSum collected massNow answer
    rw [show state (p.h*p.ν*slopeVal S) (Bias S) (t+1)=state (p.h*p.ν*slopeVal S) (Bias S) t+(p.h*p.ν*slopeVal S)*Real.sigmoid (-(Bias S t+state (p.h*p.ν*slopeVal S) (Bias S) t)) from rfl]
    field_simp
  · dsimp only [massNow,answer,massSum,collected];congr 3;field_simp

lemma BurnSignal.absolute {p : BurnEnv} (S : BurnSignal p) (t : ℕ) (tc : (t:ℝ)*p.g^2≤2*p.h) :
    0≤massSum S t ∧ p.g*massSum S t≤4/p.h^4096 ∧ massNow S t≤1/p.h^4096 := by
  have hp : 0<p.h := by linarith only [p.hp]
  have h := p.thermal
  obtain ⟨a,_⟩ := gain hp.le ⟨by linarith only [p.νbox.1],p.νbox.2⟩ S.dbox S.dbox (show |slopeVal S-slopeVal S|≤0 by simp)
  let d := slopeVal S
  have dp : 0<d := by dsimp only [d];linarith only [S.dbox.1]
  let gain := p.h*p.ν*d
  have cold : gain*Real.exp (-(p.h/4096))≤1/3 := (mul_le_mul_of_nonneg_right a.2 (Real.exp_pos _).le).trans h.2
  have z := LongTails.Proofs.SeparableLogisticExtremeMargin.SeedEnvelope.bound a.1 (by linarith only [cold]) (state gain (Bias S)) (Bias S) t rfl (fun j _ => S.floor' j) (fun _ _ => rfl) t le_rfl
  have H : 3*gain*Real.exp (-(p.h/4096))≤p.h := by linarith only [cold,p.hp]
  have ln := Real.log_le_log (show 0<1+3*gain*Real.exp (-(p.h/4096))*(t:ℝ) by positivity [a.1]) (show 1+3*gain*Real.exp (-(p.h/4096))*(t:ℝ)≤1+p.h*(t:ℝ) by linarith only [mul_le_mul_of_nonneg_right H (Nat.cast_nonneg t)])
  have leak := LongTails.Proofs.SeparableLogisticExtremeMargin.SeedAxes.leak_budget t p.hlarge p.gp (by linarith only [p.gmax]) p.ultra ⟨hp.le,le_rfl⟩ tc
  have gs : p.g*state gain (Bias S) t≤1/p.h^4096 := by linarith only [mul_le_mul_of_nonneg_left (z.2.trans ln) p.gp.le,leak,p.gp]
  have absz : 0≤massSum S t := div_nonneg z.1 dp.le
  have mx : p.g*massSum S t≤4/p.h^4096 := by
    change p.g*(_/d)≤_
    rw [←mul_div_assoc,div_le_iff₀ dp]
    have pos : 0≤1/p.h^4096 := by positivity
    calc _ ≤ 1/p.h^4096 := gs
         _ ≤ (4/p.h^4096)*d := by
           have lo := mul_le_mul_of_nonneg_right S.dbox.1 pos
           change (1/4:ℝ)*(1/p.h^4096)≤d*(1/p.h^4096) at lo
           rw [show (4/p.h^4096)*d=4*(d*(1/p.h^4096)) by ring];linarith only [lo]
  have q := LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.risk_cap (show -(Bias S t+state gain (Bias S) t)≤ -(p.h/4096) by linarith only [S.floor' t,z.1])
  exact ⟨absz,mx,q.trans h.1⟩

lemma BurnSignal.compare {p : BurnEnv} (S V : BurnSignal p) (t : ℕ) {K : ℝ} (kn : 0≤K) (tc : (t:ℝ)*p.g^2≤2*p.h)
    (a : ∀ j≤t,|S.A j-V.A j|≤K*axisScale p.h p.g j)
    (u : ∀ j≤t,∀ i,|S.U j i-V.U j i|≤K*axisScale p.h p.g j)
    (x : ∀ j≤t,∀ i,|S.X j i-V.X j i|≤K) (d : ∀ i,|S.v i-V.v i|≤K) :
    p.g*|massSum S t-massSum V t|≤K/p.h^4000 ∧ |massNow S t-massNow V t|≤K/p.h^3900 := by
  have hp : 0<p.h := by linarith only [p.hp]
  have hs : 1≤p.h := by linarith only [p.hp]
  have nu : p.ν∈Set.Icc (0:ℝ) 1 := ⟨by linarith only [p.νbox.1],p.νbox.2⟩
  have ds := slope_lip S.v V.v ⟨p.gp.le,p.gmax⟩ kn d
  have dif (j) (hj : j≤t) : |Bias S j-Bias V j|≤slowUnit p.h p.g j*K :=
    bias_lip j (S.U j) (V.U j) (S.X j) (V.X j) S.v V.v p.hp p.gp p.gmax p.frame kn (a j hj) (u j hj) (x j hj) (V.Xcap j) S.vcap d
  have both (j) (hj : j<t) : Bias V j-Bias S j≤4*(4096*K)*(1+Bias S j) ∧ Bias S j-Bias V j≤4*(4096*K)*(1+Bias V j) := by
    have A := mul_le_mul_of_nonneg_right (S.floor j) kn
    have B := mul_le_mul_of_nonneg_right (V.floor j) kn
    have pS := mul_le_mul_of_nonneg_right (S.floor' j) kn
    have pV := mul_le_mul_of_nonneg_right (V.floor' j) kn
    have p0 := mul_nonneg hp.le kn
    constructor <;> nlinarith only [A,B,p0,pS,pV,kn,(abs_le.mp (dif j hj.le)).1,(abs_le.mp (dif j hj.le)).2]
  have cold := p.thermal
  have M := sensitivity (Bias S) (Bias V) t p.hlarge nu p.gp (by linarith only [p.gmax]) S.dbox V.dbox p.ultra tc
    (show |slopeVal S-slopeVal V|≤4096*K by change |seedSlope p.g S.v-seedSlope p.g V.v|≤4096*K;linarith only [ds,kn]) cold.2 (show 0≤p.h/4096 by positivity)
    (fun j _ => ⟨S.floor' j,V.floor' j⟩) both
  let Y := slowUnit p.h p.g t/4096
  have yt : p.h/4096≤Y := by dsimp only [Y]; linarith only [slowUnit_lower hp.le p.gp.le t]
  have B := instantaneous_small (Bias S) (Bias V) t p.hlarge nu S.dbox V.dbox ds yt (fun j _ => ⟨S.floor' j,V.floor' j⟩)
    ⟨S.floor t,V.floor t⟩ (fun j hj => by
      dsimp only [Y]
      have zero := hp.le.trans (slowUnit_lower hp.le p.gp.le t)
      nlinarith only [dif j hj,mul_le_mul_of_nonneg_right (slowUnit_le hp.le p.gp.le hj) kn,mul_nonneg zero kn,kn])
  change |massNow S t-massNow V t|≤K/p.h^4000 at B
  change p.g*|massSum S t-massSum V t|≤80*(4096*K)/p.h^4096 at M
  have c : 80*(4096:ℝ)≤p.h^96 := by
    have e : (2:ℝ)^19≤p.h := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by norm_num : 19≤16384)).trans p.hlarge
    have j := pow_le_pow_right₀ hs (show 1≤96 by norm_num)
    rw [pow_one] at j
    linarith only [e,j]
  constructor
  · apply M.trans
    rw [show p.h^4096=p.h^4000*p.h^96 by ring]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right c kn]
  · exact B.trans (div_le_div_of_nonneg_left kn (pow_pos hp _) (pow_le_pow_right₀ hs (by norm_num)))

end LongTails.Proofs.SeparableLogisticExtremeMargin.Seed

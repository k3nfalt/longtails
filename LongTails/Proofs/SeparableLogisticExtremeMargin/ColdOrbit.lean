import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdDifference
import LongTails.Proofs.SeparableLogisticExtremeMargin.UniformCold
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.Cold

lemma scales {h X g : ℝ} (hh : 1024≤h) (hg : 0<g) (hG : g≤1)
    (hr : 2000*Real.log h ≤ X) :
    Real.exp (-X)≤1/h^2000 ∧ Real.exp (1-X)≤3/h^2000 ∧ Real.exp (-(X/g))≤g^8/h^2000 := by
  have hp : 0<h := by linarith only [hh]
  have logh : 1/2≤Real.log h := by
    apply (le_trans ?_ (Real.log_le_log (by norm_num:0<(2:ℝ)) (by linarith only [hh])))
    have z := Real.one_sub_inv_le_log_of_pos (by norm_num : 0<(2:ℝ))
    norm_num at z
    exact z
  have E : Real.exp (2000*Real.log h)=h^2000 := by
    convert Real.exp_nat_mul (Real.log h) 2000 using 1; rw [Real.exp_log hp]
  have x : Real.exp (-X)≤1/h^2000 := by
    rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (pow_pos hp _)
    exact E ▸ Real.exp_le_exp.mpr hr
  refine ⟨x,?_,?_⟩
  · rw [sub_eq_add_neg,Real.exp_add,div_eq_mul_inv]
    exact mul_le_mul (le_of_lt Real.exp_one_lt_three) (by simpa [one_div] using x) (Real.exp_pos _).le (by norm_num)
  · have room := pitch (A:=X) 8 ((one_le_div hg).mpr hG) (by norm_num;linarith only [hr,logh])
    rw [div_pow,one_pow,show X*(1/g)=X/g by ring] at room
    have s : Real.exp (-(X/g))/g^8≤1/h^2000 := by
      rw [div_eq_inv_mul]
      exact le_trans (by simpa only [one_div] using room) x
    exact (div_le_iff₀ (pow_pos hg _)).mp s |>.trans_eq (by ring)

lemma weighted_room {h g : ℝ} (hh : 1024≤h) (hg : 0<g) (hc : g≤1) :
    (1024:ℝ)*h*(1/h^2000)≤1/h^1980 ∧
    h^2*(g^8/h^2000)≤g^4/h^1980 ∧
    (64:ℝ)*h*(g^8/h^2000)/g≤g^2/h^1980 := by
  have hp : 0<h := by linarith only [hh]
  have h₁ : 1≤h := by linarith only [hh]
  have HH : 1024≤h^19 := calc
    (1024:ℝ) ≤ h := hh
    _ ≤ h^19 := by simpa using (pow_le_pow_right₀ h₁ (by norm_num : 1≤19))
  have H18 : 1≤h^18 := one_le_pow₀ h₁
  have G4 : g^8≤g^4 := pow_le_pow_of_le_one hg.le hc (by norm_num)
  have G3 : g^8≤g^3 := pow_le_pow_of_le_one hg.le hc (by norm_num)
  have fact : h^2000=h^1980*h^20 := by ring
  have fact' : h^20=h*h^19 := by ring
  have fact'' : h^20=h^2*h^18 := by ring
  refine ⟨?_,?_,?_⟩
  · field_simp [fact,fact']
    nlinarith only [HH]
  · rw [mul_div_assoc',div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _),fact]
    have a := mul_le_mul_of_nonneg_right H18 (mul_nonneg (mul_nonneg (pow_nonneg hp.le 2) (pow_nonneg hg.le 4)) (pow_nonneg hp.le 1980))
    have b := mul_le_mul_of_nonneg_right G4 (mul_nonneg (pow_nonneg hp.le 2) (pow_nonneg hp.le 1980))
    nlinarith only [a,b]
  · field_simp [fact,fact']
    have G5 : g^5≤1 := pow_le_one₀ hg.le hc
    linarith only [HH,G5]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

lemma local_rate {h g q p : ℝ} (H : 1024≤h) (G : 0<g) (GC : g≤1)
    (hc : q≤1/h^2000) (hw : p≤g^8/h^2000) :
    (256*h*g^2)*(q*67)+(2*h*g)*(p*64/g)≤g^2/h^1970 ∧
    2*h*(3*q)*g^2*33+h*(p*64/g)≤g^2/h^1970 ∧ h*(p*64/g)≤g^2/h^1970 := by
  have hp : 0<h := by linarith only [H]
  have h1 : 1≤h := by linarith only [H]
  have L : 65536≤h^29 := by
    have w : h^2≤h^29 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith only [w,mul_le_mul H H (by norm_num : (0:ℝ)≤1024) hp.le]
  have small : 65536*h*(g^2/h^2000)≤g^2/h^1970 := by
    rw [show h^2000=h^1970*h^30 by ring,show h^30=h*h^29 by ring]
    field_simp
    nlinarith only [L]
  have G7 : g^8/g≤g^2 := (div_le_iff₀ G).mpr (by
    have := pow_le_pow_of_le_one G.le GC (by norm_num : 3≤8)
    nlinarith only [this])
  have G8 : g^8≤g^2 := pow_le_pow_of_le_one G.le GC (by norm_num)
  have E : p*64/g≤64*g^2/h^2000 := by
    have F := (div_le_div_of_nonneg_right hw G.le)
    have FF := div_le_div_of_nonneg_right G7 (pow_nonneg hp.le 2000)
    calc p*64/g = 64*(p/g) := by ring
         _ ≤ 64*((g^8/h^2000)/g) := by linarith only [F]
         _ = 64*((g^8/g)/h^2000) := by ring
         _ ≤ 64*(g^2/h^2000) := mul_le_mul_of_nonneg_left FF (by norm_num)
         _ = _ := by ring
  have E' := mul_le_mul_of_nonneg_left E hp.le
  have E'' := mul_le_mul_of_nonneg_left E (show 0≤2*h*g by positivity)
  have C := mul_le_mul_of_nonneg_left hc (show 0≤h*g^2 by positivity)
  have GG := mul_le_mul_of_nonneg_right GC (show 0≤h*(g^2/h^2000) by positivity)
  have nn : 0≤h*(g^2/h^2000) := by positivity
  simp only [div_eq_mul_inv] at E' E'' C GG nn small ⊢
  constructor
  · nlinarith only [E'',C,small,GG,nn]
  constructor <;> nlinarith only [E',C,small,nn]

lemma tail_cost {h g : ℝ} (T : ℕ) (H : 1024≤h) (_G : 0<g) (ht : (T:ℝ)*g^2≤h) :
    g^2/h^1970*(T:ℝ)≤1/h^1969 ∧ 2*(g^2/h^1970)*(T:ℝ)≤1 := by
  have hp : 0<h := by linarith only [H]
  have HH : 2≤h^1969 := by
    have := pow_le_pow_right₀ (by linarith only [H] : 1≤h) (by norm_num : 1≤1969)
    rw [pow_one] at this
    linarith
  have X : g^2/h^1970*(T:ℝ)≤1/h^1969 := by
    rw [show h^1970=h*h^1969 by ring]
    field_simp
    nlinarith only [ht]
  have hp2 : 2/h^1969≤1 := (div_le_one (pow_pos hp _)).mpr HH
  simp only [div_eq_mul_inv] at X hp2 ⊢
  exact ⟨X,by nlinarith only [X,hp2]⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.BurnOffsets LongTails.Proofs.SeparableLogisticSecants

lemma risk_cap {X y : ℝ} (hy : y≤ -X) :
    Real.sigmoid y≤Real.exp (-X) := by
  apply (Real.sigmoid_strictMono.monotone hy).trans
  rw [Real.sigmoid_def,neg_neg,Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith)

lemma cold_secant {X a b : ℝ} (ha : a≤ -X) (hb : b≤ -X) :
    |Real.sigmoid a-Real.sigmoid b|≤Real.exp (-X)*|a-b| := by
  obtain ⟨u,_,hu,eq⟩ := secant a b
  rw [eq,abs_mul,abs_of_nonneg (positive u).le]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (mul_le_of_le_one_right (Real.sigmoid_nonneg u)
    (by linarith only [Real.sigmoid_nonneg u])).trans (risk_cap (hu.trans (max_le ha hb)))

noncomputable def mass (L D : ℝ) := Real.sigmoid (L-D/2)+Real.sigmoid (L+D/2)

lemma mass_lip {L L' D D' X : ℝ} (hl : L+1≤ -X) (hl' : L'+1≤ -X)
    (hd : |D|≤1) (hd' : |D'|≤1) :
    |mass L D-mass L' D'|≤Real.exp (-X)*(2*|L-L'|+|D-D'|) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  obtain ⟨h₃,h₄⟩ := abs_le.mp hd'
  have a := cold_secant (a:=L-D/2) (b:=L'-D'/2) (by linarith only [hl,h₁] : L-D/2≤ -X)
    (by linarith only [hl',h₃])
  have b := cold_secant (a:=L+D/2) (b:=L'+D'/2) (by linarith only [hl,h₂] : L+D/2≤ -X)
    (by linarith only [hl',h₄])
  have p : |L-D/2-(L'-D'/2)|≤|L-L'|+|D-D'|/2 := by
    rw [show L-D/2-(L'-D'/2)=(L-L')-(D-D')/2 by ring]
    simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using abs_sub (L-L') ((D-D')/2)
  have q : |L+D/2-(L'+D'/2)|≤|L-L'|+|D-D'|/2 := by
    rw [show L+D/2-(L'+D'/2)=(L-L')+(D-D')/2 by ring]
    simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using abs_add_le (L-L') ((D-D')/2)
  let A := Real.sigmoid (L-D/2)-Real.sigmoid (L'-D'/2)
  let B := Real.sigmoid (L+D/2)-Real.sigmoid (L'+D'/2)
  have e : mass L D-mass L' D'=A+B := by unfold mass A B;ring
  rw [e]
  calc _ ≤ |A|+|B| := abs_add_le _ _
       _ ≤ _ := by
        unfold A B
        linarith only [a,b,mul_le_mul_of_nonneg_left p (Real.exp_pos (-X)).le,
          mul_le_mul_of_nonneg_left q (Real.exp_pos (-X)).le]

lemma diff_coupled {a X L L' D D' S S' : ℝ} (ha : 0≤a) (hc : a*Real.exp (-X)≤1)
    (hl : L+1≤ -X) (hl' : L'+1≤ -X) (hd : |D|≤1) (hd' : |D'|≤1) :
    |(diffStep a L D+S)-(diffStep a L' D'+S')|≤
      |D-D'|+2*a*Real.exp (1-X)*|D'| *|L-L'|+|S-S'| := by
  have A := diff_nonexpansive hl ha hc hd hd'
  have B := diff_base (B:=L) (B':=L') (X:=X) ha hd' (by linarith only [hl]) (by linarith only [hl'])
  rw [show diffStep a L D+S-(diffStep a L' D'+S')=
    (diffStep a L D-diffStep a L D')+(diffStep a L D'-diffStep a L' D')+(S-S') by ring]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add A B)) le_rfl)

lemma envelope {T : ℕ} (z : ℕ→ℝ) {d b z₀ : ℝ} (hd : 0≤d) (hb : 0≤b) (hi : 0≤z₀)
    (h0 : z 0≤z₀) (hsmall : d*(T:ℝ)≤1/2)
    (hstep : ∀ t<T,z (t+1)≤z t+d*(b+z t)) :
    ∀ t≤T,z t≤z₀+2*d*(t:ℝ)*(b+z₀) := by
  intro t ht
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have Tt : t<T := Nat.lt_of_succ_le ht
    have h₁ := ih Tt.le
    have h₂ : d*(t:ℝ)≤1/2 := (mul_le_mul_of_nonneg_left (by exact_mod_cast Tt.le) hd).trans hsmall
    have h₃ := mul_le_mul_of_nonneg_right h₂ (add_nonneg hb hi)
    have h₄ : z t≤b+2*z₀ := by linarith only [h₁,h₃]
    rw [Nat.cast_succ]
    nlinarith only [hstep t Tt,h₁,mul_le_mul_of_nonneg_left h₄ hd]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay
open LongTails.Proofs.SeparableLogisticExtremeMargin.BurnOffsets

noncomputable def slowStep (k j U L D Y : ℝ) := U+k*mass L D+j*Real.sigmoid Y
noncomputable def oddStep (k j L D Y : ℝ) := diffStep k L D+j*Real.sigmoid Y
noncomputable def seedStep (j ξ Y : ℝ) := ξ+j*Real.sigmoid Y

lemma slow_diff {k j U U' L L' D D' Y Y' X P : ℝ} (hk : 0≤k) (hj : 0≤j)
    (hl : L+1≤ -X) (hl' : L'+1≤ -X) (hd : |D|≤1) (hd' : |D'|≤1)
    (hy : Y≤ -P) (hy' : Y'≤ -P) :
    |slowStep k j U L D Y-slowStep k j U' L' D' Y'| ≤
      |U-U'|+k*(Real.exp (-X)*(2*|L-L'|+|D-D'|))+j*(Real.exp (-P)*|Y-Y'|) := by
  have m := mul_le_mul_of_nonneg_left (mass_lip hl hl' hd hd') hk
  have s := mul_le_mul_of_nonneg_left (cold_secant hy hy') hj
  unfold slowStep
  rw [show U+k*mass L D+j*Real.sigmoid Y-(U'+k*mass L' D'+j*Real.sigmoid Y')=
    U-U'+k*(mass L D-mass L' D')+j*(Real.sigmoid Y-Real.sigmoid Y') by ring]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add le_rfl
    (by simpa only [abs_mul,abs_of_nonneg hk] using m)))
    (by simpa only [abs_mul,abs_of_nonneg hj] using s))

lemma odd_diff {k j L L' D D' Y Y' X P : ℝ} (hk : 0≤k) (hc : k*Real.exp (-X)≤1)
    (hl : L+1≤ -X) (hl' : L'+1≤ -X) (hd : |D|≤1) (hd' : |D'|≤1)
    (hy : Y≤ -P) (hy' : Y'≤ -P) :
    |oddStep k j L D Y-oddStep k j L' D' Y'| ≤
      |D-D'|+2*k*Real.exp (1-X)*|D'| *|L-L'|+|j| *(Real.exp (-P)*|Y-Y'|) := by
  have H := diff_coupled (S:=j*Real.sigmoid Y) (S':=j*Real.sigmoid Y') hk hc hl hl' hd hd'
  rw [←mul_sub,abs_mul] at H
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cold_secant hy hy') (abs_nonneg _)))

lemma seed_diff {j ξ ξ' Y Y' P : ℝ} (hy : Y≤ -P) (hy' : Y'≤ -P) :
    |seedStep j ξ Y-seedStep j ξ' Y'|≤|ξ-ξ'|+|j| *(Real.exp (-P)*|Y-Y'|) := by
  unfold seedStep
  rw [show ξ+j*Real.sigmoid Y-(ξ'+j*Real.sigmoid Y')=ξ-ξ'+j*(Real.sigmoid Y-Real.sigmoid Y') by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (cold_secant hy hy') (abs_nonneg _))

lemma odd_cold {k j L D Y X P : ℝ} (hk : 0≤k) (hc : k*Real.exp (-X)≤1)
    (hl : L+1≤ -X) (hd : |D|≤1) (hy : Y≤ -P) :
    |oddStep k j L D Y|≤|D|+|j| *Real.exp (-P) := by
  have d := diff_nonexpansive (D:=D) (E:=0) hl hk hc hd (by norm_num)
  simp [diffStep] at d
  unfold oddStep
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (Real.sigmoid_nonneg _)]
  exact add_le_add d (mul_le_mul_of_nonneg_left (risk_cap hy) (abs_nonneg _))

lemma odd_trace (T : ℕ) (L D Y k j : ℕ→ℝ) {X P z : ℝ} (hz : 0≤z)
    (hinit : D 0=0) (hc : (T:ℝ)*z≤1)
    (hstep : ∀ t<T, D (t+1)=oddStep (k t) (j t) (L t) (D t) (Y t))
    (hcoeff : ∀ t<T, 0≤k t ∧ k t*Real.exp (-X)≤1 ∧ |j t| *Real.exp (-P)≤z)
    (hbase : ∀ t<T,L t+1≤ -X ∧ Y t≤ -P) :
    ∀ t≤T,|D t|≤(t:ℝ)*z := by
  intro t ht
  induction t with
  | zero => simp [hinit]
  | succ t ih =>
    have H := Nat.lt_of_succ_le ht
    obtain ⟨h₁,h₂,h₃⟩ := hcoeff t H
    obtain ⟨h₄,h₅⟩ := hbase t H
    have IH := ih H.le
    have hd : |D t|≤1 := IH.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast H.le) hz).trans hc)
    rw [hstep t H,Nat.cast_succ,add_mul,one_mul]
    exact (odd_cold h₁ h₂ h₄ hd h₅).trans (add_le_add IH h₃)

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

structure AuxData where
  h : ℝ
  g : ℝ
  g₀ : ℝ
  μ : ℝ
  ν : ℝ
  θ : Bool→Bool→ℝ
  hpos : 1024≤h
  gpos : 0<g
  gmax : g≤1
  gframe : g₀∈Set.Icc g (2*g)
  μbox : μ∈Set.Icc 0 1
  νbox : ν∈Set.Icc 0 1
  θbox : ∀ j i,|θ j i|≤1/6

abbrev ColdState := (Bool→ℝ)×(Bool→ℝ)×ℝ
abbrev CoreRead := ℝ×(Bool→ℝ)

noncomputable def seedPair (p : AuxData) (x : CoreRead) (z : ColdState) (j : Bool) :=
  z.1 j/(128*p.g)+64*(p.θ j true+p.θ j false)*x.2 j+(p.θ j true-p.θ j false)*z.2.1 j

noncomputable def scoreSeed (p : AuxData) (x : CoreRead) (z : ColdState) :=
  x.1/(8*p.g₀)+seedPair p x z true+seedPair p x z false+z.2.2

noncomputable def moverBias (x : CoreRead) (z : ColdState) (j : Bool) := -(z.1 j+32*x.2 j)

noncomputable def advance (p : AuxData) (x : CoreRead) (z : ColdState) : ColdState :=
  let Y := -scoreSeed p x z
  let L := moverBias x z
  (fun j => slowStep (256*p.h*p.g^2*p.μ) (2*p.h*p.g*p.ν) (z.1 j) (L j) (z.2.1 j) Y,
   fun j => oddStep (p.h*p.μ/4) (p.h*p.ν*(p.θ j true-p.θ j false)/2) (L j) (z.2.1 j) Y,
   seedStep (p.h*p.ν/4) z.2.2 Y)

lemma θsum (p : AuxData) (j : Bool) : |p.θ j true+p.θ j false|≤1/3 ∧ |p.θ j true-p.θ j false|≤1/3 := by
  have A := add_le_add (p.θbox j true) (p.θbox j false)
  constructor
  · exact (abs_add_le ..).trans (by linarith only [A])
  · exact (abs_sub ..).trans (by linarith only [A])

lemma monotone (p : AuxData) (x : CoreRead) (z : ColdState) :
    (∀ j,z.1 j≤(advance p x z).1 j) ∧ z.2.2≤(advance p x z).2.2 := by
  have h : 0≤p.h := by linarith only [p.hpos]
  dsimp [advance,slowStep,mass,seedStep]
  constructor
  · intro j
    rw [add_assoc]
    apply le_add_of_nonneg_right
    exact add_nonneg (mul_nonneg (by positivity [p.μbox.1]) (add_nonneg (Real.sigmoid_nonneg _) (Real.sigmoid_nonneg _)))
      (mul_nonneg (by positivity [p.νbox.1,p.gpos]) (Real.sigmoid_nonneg _))
  · apply le_add_of_nonneg_right
    exact mul_nonneg (by positivity [p.νbox.1]) (Real.sigmoid_nonneg _)

lemma readout (p : AuxData) (x : CoreRead) (z : ColdState) {Q : ℝ} (hQ : 0≤Q)
    (hA : 16*(Q+64)≤x.1) (hs : ∀ j,Q+33≤z.1 j)
    (hb : ∀ j,|x.2 j|≤1) (hd : ∀ j,|z.2.1 j|≤1) (hξ : 0≤z.2.2) :
    (∀ j,moverBias x z j+1≤ -Q) ∧ Q/p.g≤scoreSeed p x z := by
  constructor
  · intro j; unfold moverBias;linarith only [hs j,(abs_le.mp (hb j)).1]
  · have pair (j) : -22≤seedPair p x z j := by
      have m := mul_le_mul (θsum p j).1 (hb j) (abs_nonneg _) (by norm_num)
      have d := mul_le_mul (θsum p j).2 (hd j) (abs_nonneg _) (by norm_num)
      rw [←abs_mul] at m d
      have u : 0≤ z.1 j/(128*p.g) := div_nonneg (by linarith only [hQ,hs j]) (by positivity [p.gpos])
      dsimp [seedPair]
      linarith only [(abs_le.mp m).1,(abs_le.mp d).1,u]
    have gp := p.gpos
    have g₀ : 0<p.g₀ := gp.trans_le p.gframe.1
    have lower : (Q+64)/p.g≤x.1/(8*p.g₀) := by
      apply (div_le_div_iff₀ gp (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left p.gframe.2 (show 0≤8*(Q+64) by linarith only [hQ]),
        mul_le_mul_of_nonneg_right hA gp.le]
    have big : 64≤64/p.g := (le_div_iff₀ gp).mpr (by linarith only [p.gmax])
    rw [add_div] at lower
    unfold scoreSeed
    linarith only [lower,big,pair true,pair false,hξ]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

noncomputable def trajectory (p : AuxData) (x : ℕ→CoreRead) (z : ColdState) : ℕ→ColdState
  | 0 => z
  | t+1 => advance p (x t) (trajectory p x z t)

lemma orbit_cold (p : AuxData) (x : ℕ→CoreRead) (z : ColdState) (T : ℕ) {Q : ℝ}
    (hr : 2000*Real.log p.h≤Q) (hT : (T:ℝ)*p.g^2≤p.h)
    (zs : ∀ j,Q+33≤z.1 j) (zD : ∀ j,z.2.1 j=0) (zξ : 0≤z.2.2)
    (hA : ∀ t<T,16*(Q+64)≤(x t).1) (hb : ∀ t<T,∀ j,|(x t).2 j|≤1) :
    ∀ t≤T,(∀ j,Q+33≤(trajectory p x z t).1 j) ∧ 0≤(trajectory p x z t).2.2 ∧
      ∀ j,|(trajectory p x z t).2.1 j|≤(t:ℝ)*(p.h*(p.g^8/p.h^2000)) ∧
        |(trajectory p x z t).2.1 j|≤p.g^2 := by
  obtain ⟨e₁,_,e₃⟩ := scales p.hpos p.gpos p.gmax hr
  obtain ⟨w₁,w₂,_⟩ := weighted_room p.hpos p.gpos p.gmax
  have hh : 0<p.h := by linarith only [p.hpos]
  have gp := p.gpos
  have g2 : p.g^2≤1 := pow_le_one₀ gp.le p.gmax
  have h1 : 1≤p.h := by linarith only [p.hpos]
  have h2 : 1≤p.h^1980 := one_le_pow₀ h1
  have qpos : 0≤Q := (mul_nonneg (by norm_num : 0≤(2000:ℝ)) (Real.log_nonneg h1)).trans hr
  let b := p.h*(p.g^8/p.h^2000)
  have bpos : 0≤b := by dsimp only [b];positivity
  have small (t : ℕ) (ht : t≤T) : (t:ℝ)*b≤p.g^2 := by
    have ht' : (t:ℝ)*p.g^2≤p.h := (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg p.g)).trans hT
    have R : p.g^4/p.h^1980≤p.g^4 := div_le_self (pow_nonneg gp.le _) h2
    have Z := mul_le_mul_of_nonneg_right ht' bpos
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos gp)).mp
    dsimp only [b] at Z ⊢
    nlinarith only [Z,w₂,R]
  have mover : p.h*p.μ/4*Real.exp (-Q)≤1 := by
    have I := mul_le_mul (show p.h*p.μ/4≤1024*p.h by nlinarith only [mul_le_mul_of_nonneg_left p.μbox.2 hh.le,hh.le])
      e₁ (Real.exp_pos _).le (by positivity : 0≤1024*p.h)
    have R : 1/p.h^1980≤1 := (div_le_one (pow_pos hh _)).mpr h2
    exact I.trans (w₁.trans R)
  have seed (j) : |p.h*p.ν*(p.θ j true-p.θ j false)/2| *Real.exp (-(Q/p.g))≤b := by
    have v : |p.h*p.ν*(p.θ j true-p.θ j false)/2|≤p.h := by
      rw [abs_div,abs_mul,abs_of_nonneg (mul_nonneg hh.le p.νbox.1),abs_of_pos (by norm_num : (0:ℝ)<2)]
      have H := mul_le_mul_of_nonneg_left (θsum p j).2 (mul_nonneg hh.le p.νbox.1)
      nlinarith only [H,mul_le_mul_of_nonneg_left p.νbox.2 hh.le,hh.le]
    exact mul_le_mul v e₃ (Real.exp_pos _).le hh.le
  intro t ht
  induction t with
  | zero => simpa [trajectory,zD] using And.intro zs (And.intro zξ (sq_nonneg p.g))
  | succ t ih =>
    have H := Nat.lt_of_succ_le ht
    obtain ⟨us,ss,ds⟩ := ih H.le
    let zt := trajectory p x z t
    have rd := readout p (x t) zt qpos (hA t H) us (hb t H) (fun j => (ds j).2.trans g2) ss
    obtain ⟨ms,mξ⟩ := monotone p (x t) zt
    refine ⟨fun j => (us j).trans (ms j),ss.trans mξ,fun j => ?_⟩
    have counter := odd_cold (j:=p.h*p.ν*(p.θ j true-p.θ j false)/2) (by positivity [p.μbox.1] : 0≤p.h*p.μ/4) mover (rd.1 j) ((ds j).2.trans g2)
      (neg_le_neg rd.2)
    have e : |(trajectory p x z (t+1)).2.1 j|≤((t+1:ℕ):ℝ)*b := by
      change |oddStep _ _ _ _ _|≤_
      rw [Nat.cast_succ,add_mul,one_mul]
      exact counter.trans (add_le_add (ds j).1 (seed j))
    exact ⟨e,e.trans (small _ ht)⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay

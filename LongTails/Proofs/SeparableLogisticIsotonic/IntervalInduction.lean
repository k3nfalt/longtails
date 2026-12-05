import LongTails.Proofs.SeparableLogisticIsotonic.PilotStage

namespace LogisticRenewal.PilotLedger
open Motif PilotFrontier
noncomputable section

structure Settings where
  A : ℝ
  root : ℝ
  U : ℝ
  R : ℝ
  J : ℕ
  big : 2^30 ≤ A
  floor : A^9 ≤ root
  ceiling : root ≤ A^11
  rise : 0 ≤ R
  range : U ≤ ((2:ℝ)^(J+1)-1)/4

namespace Settings
variable (c : Settings)
lemma positive : 0<c.A := by linarith only [c.big]
lemma one : 1≤c.A := by linarith only [c.big]
lemma root_pos : 0<c.root := (pow_pos c.positive _).trans_le c.floor
def T := tariff c.A c.positive
def D := 4096*c.A^6
def reserve := 2^51*c.A^6
def α := 1/c.A^5
def sizes : Sizes := ⟨c.J+2,1/80,4*(c.root+4),256*(1+c.root+c.R+c.A^3)*(1+c.root)⟩

lemma budget : c.T.allowance c.root+c.D ≤ c.reserve := by
  have h := (affordable c.big c.floor c.ceiling).1
  dsimp only [T,D,reserve]
  linarith only [h,pow_nonneg c.positive.le 6]
lemma small : 2*c.T.allowance c.root ≤ c.A^9 := (affordable c.big c.floor c.ceiling).2
lemma tariffLarge : 2^40 ≤ c.D := by
  have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)^30) c.big 6
  dsimp [D];norm_num at h ⊢;linarith only [h]
lemma alpha_pos : 0<c.α := one_div_pos.mpr (pow_pos c.positive _)
lemma headroom : 2^30 ≤ c.α*c.D := by
  have h : c.α*c.D = 4096*c.A := by dsimp [α,D];field_simp [c.positive.ne']
  rw [h];linarith only [c.big]
lemma fallRadix : (2:ℝ) ≤ c.A^3 := by nlinarith only [c.big,pow_le_pow_right₀ c.one (by decide : 1≤3)]
lemma fallCost : 1024*(c.A^3)^2 ≤ c.D := by
  dsimp [D]; rw [←pow_mul]; norm_num; nlinarith only [pow_nonneg c.positive.le 6]
lemma fallRange : c.U < (1/2)*(c.A^3)^(c.J+1) := by
  have cap := pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)) c.fallRadix (c.J+1)
  linarith only [c.range,cap,pow_nonneg (by norm_num : 0≤(2:ℝ)) (c.J+1)]
lemma rails : 2 ≤ c.sizes.ratio ∧ 2 ≤ c.sizes.jump ∧ c.root ≤ c.sizes.jump ∧
    2*c.sizes.ratio ≤ c.sizes.jump ∧ c.R*c.sizes.ratio ≤ c.sizes.jump ∧
    2*c.A^3+80*(c.root+2+c.R) ≤ c.sizes.jump := by
  dsimp only [sizes]
  have x := c.root_pos.le
  have r := c.rise
  have a := pow_nonneg c.positive.le 3
  have ar := mul_nonneg a x
  have rr := mul_nonneg r x
  constructor <;> (repeat' constructor) <;> nlinarith only [x,r,a,ar,rr,sq_nonneg c.root]
def stage : PilotStage.Settings := by
  have a3 : (4096:ℝ) ≤ c.A^3 := by
    nlinarith only [c.big,pow_le_pow_right₀ c.one (by decide : 1≤3)]
  have price : c.D ≤ c.A^9 := by
    dsimp only [D];nlinarith only [mul_le_mul_of_nonneg_right a3 (pow_nonneg c.positive.le 6)]
  have wide : 512*c.root≤c.D^2:=by
    dsimp only [D];rw [mul_pow,←pow_mul]
    nlinarith only [c.ceiling,pow_le_pow_right₀ c.one (by decide : 11≤6*2),pow_nonneg c.positive.le (6*2)]
  have slope:256*(524288:ℝ)≤c.D^2*c.α^2:=by
    have h:=pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)^30) c.headroom 2
    rw [mul_pow] at h;nlinarith only [h]
  have cap:2^43*(Real.sqrt c.root+1/(c.α^3*c.A^9))≤2^44*c.A^6:=by
    have h:=invPrice c.positive (le_refl (c.A^9))
    dsimp only [α]
    linarith only [sqrtPrice c.one c.root_pos.le c.ceiling,h]
  exact ⟨c.root,c.D,c.reserve,c.α,c.A^9,2^44*c.A^6,c.U,c.R,c.J,c.sizes,
    c.alpha_pos,pow_pos c.positive _,by positivity [c.positive],c.floor,price,c.tariffLarge,
    c.headroom,wide,slope,cap,c.budget,c.small,c.range,
    ⟨c.rails.1,c.rails.2.1,c.rails.2.2.1,c.rails.2.2.2.1,c.rails.2.2.2.2.1⟩,
    ⟨by norm_num [sizes],by rfl⟩,le_rfl⟩

end Settings

lemma cheap {c : Settings} {p d : ℕ → ℝ} {s n : ℕ} {q Q : ℝ}
    (I : PilotStage.Input c.stage p d s n Q) (np : 0<n) (low : q ≤ c.A^9) (dq : c.D ≤ q) (qQ : q ≤ Q)
    (src : tests p (pulseEnergy p d) s n (q-c.D))
    (att : Ceiling p (pulseEnergy p d) s n (height p (pulseEnergy p d) s n)) :
    Nonempty (Prepared p (pulseEnergy p d) s n Q c.sizes) := by
  have large := c.tariffLarge
  have under : Q≤c.root := I.state.under
  obtain ⟨P⟩ := lowBlock p d (base:=1/2) (b:=c.sizes) (by norm_num) np c.fallRadix c.fallCost dq
    (by rwa [←pow_mul] : q ≤ (c.A^3)^3)
    (fun i hi => ⟨I.rawRange _ (by omega) (by omega),I.max _⟩)
    (fun i hi => ⟨(I.radius _).1,(I.radius _).2.1,(I.radius _).2.2.1⟩) c.rise
    (fun i _ => by rw [←Nat.add_assoc]; exact I.rise (s+i)) c.fallRange src att
    (by rfl) (by norm_num [Settings.sizes])
    (by linarith only [c.rails.2.2.2.2.2,qQ,under,large])
    (by dsimp [Settings.sizes];linarith only [qQ,under,large,c.root_pos])
  exact ⟨⟨P.parts,P.span,P.decreasing,fundedLarger P.price qQ,P.output⟩⟩

lemma construct (c : Settings) (n : ℕ) : ∀ {p d : ℕ → ℝ} {s : ℕ} {Q : ℝ}, 0<n →
    PilotStage.Input c.stage p d s n Q → Nonempty (Prepared p (pulseEnergy p d) s n Q c.sizes) := by
  intro p d s Q np I
  exact PilotStage.construct c.stage d (fun S positive low paid under src att =>
    cheap S positive low paid under src att) n np I

end
end LogisticRenewal.PilotLedger

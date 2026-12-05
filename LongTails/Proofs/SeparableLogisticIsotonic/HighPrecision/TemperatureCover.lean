import LongTails.Proofs.SeparableLogisticIsotonic.CalendarSmall
import LongTails.Proofs.SeparableLogisticShadowScale
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ScoreSchedule

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

namespace RankThermal
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs
open SeparableLogisticExecution

lemma extend {Z B b V t : ℝ} (zb : 0 < Z) (hb : 0 < b) (hot : b ≤ B)
    (tm : 0 ≤ t) (floor : t ≤ b*V) (initial : t*Real.log (Z*b) ≤ b*V) :
    t*Real.log (Z*B) ≤ B*V := by
  let q := B/b
  have q1 : 1 ≤ q := (one_le_div hb).2 hot
  have identity : b*q=B := by dsimp [q];field_simp
  have prod : Z*B=Z*b*q := by rw [mul_assoc,identity]
  rw [prod,Real.log_mul (mul_pos zb hb).ne' (by linarith : q≠0),mul_add]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith : 0<q)) tm
  nlinarith only [h,initial,mul_le_mul_of_nonneg_right floor (sub_nonneg.mpr q1),
    congrArg (fun x:ℝ=>x*V) identity]

lemma hot {t n ε f B b δ V L : ℝ} (n1 : 1≤n) (ep : 0<ε) (tm : 1≤t)
    (fp : 0<f) (f1 : f≤1) (lp : 1≤L) (lg : -Real.log ε=L)
    (budget : b*(n^2*ε*t)=1) (radius : f*δ=32*n^2*ε*t^2*L)
    (v : V=f*δ/4) (large : b≤B) :
    t*Real.log ((8/δ)*B)≤B*V ∧ t*(2*Real.log (2/δ)/B)≤V := by
  have np : 0<n := by linarith
  have tp : 0<t := by linarith
  have dp : 0<δ := by
    have : 0<f*δ := radius.symm ▸ (by positivity)
    exact pos_of_mul_pos_right this fp.le
  have bpos : 0<b := pos_of_mul_pos_left (show 0<b*(n^2*ε*t) by rw [budget];norm_num) (by positivity)
  have bp : 0<B := bpos.trans_le large
  have n2 : 1≤n^2 := one_le_pow₀ n1
  have q0 : 1≤n^2*t := one_le_mul_of_one_le_of_one_le n2 tm
  have q1 : 1≤n^2*t^2*L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le n2 (one_le_pow₀ tm)) lp
  have bε : b*ε≤1 := by
    nlinarith only [budget,mul_le_mul_of_nonneg_right q0 (mul_nonneg bpos.le ep.le)]
  have δε : 8*ε≤δ := by
    nlinarith only [ep,radius,mul_le_mul_of_nonneg_left q1 ep.le,mul_le_mul_of_nonneg_right f1 dp.le]
  have logb : Real.log b ≤ L := by
    have h := Real.log_nonpos (mul_nonneg bpos.le ep.le) bε
    rw [Real.log_mul bpos.ne' ep.ne'] at h
    linarith
  have z : 0<8/δ := by positivity
  have logz : Real.log (8/δ) ≤ L := by
    have hz : (8/δ)*ε≤1 := by rw [div_mul_eq_mul_div,div_le_one dp];exact δε
    have h := Real.log_nonpos (mul_nonneg z.le ep.le) hz
    rw [Real.log_mul z.ne' ep.ne'] at h
    linarith
  have exactV : b*V=8*t*L := by
    rw [v,mul_div_assoc',radius]
    linear_combination 8*t*L*budget
  have base : t*Real.log (8/δ*b)≤b*V := by
    rw [Real.log_mul z.ne' bpos.ne',exactV]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add logz logb) tp.le,mul_pos tp (by linarith : 0<L)]
  have lo : t≤b*V := by rw [exactV];nlinarith [mul_le_mul_of_nonneg_left lp tp.le]
  have out := extend z bpos large tp.le lo base
  refine ⟨out,?_⟩
  rw [mul_div_assoc',div_le_iff₀ bp]
  have logtwo := Real.log_le_log (show 0<2/δ by positivity) (show 2/δ≤8/δ by gcongr; norm_num)
  have vp : 0≤V := by rw [v];positivity
  nlinarith only [mul_le_mul_of_nonneg_right large vp, exactV,
    mul_le_mul_of_nonneg_left (logtwo.trans logz) tp.le,mul_pos tp (by linarith : 0<L)]

end RankThermal

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Proofs.SeparableLogisticIsotonic.CalendarSmall

namespace CliqueHot

lemma full {p : Params} {r N : ℕ} (hn : r+N=(p.n:ℕ)) (hr : 2≤r) (hN : 1≤N)
    (i : Fin r)
    {G : Fin r → Fin r → ℝ} {f s g D a C L δ : ℝ} (hC : Network G f s)
    (ha : 0≤a) (ha1 : a≤1) (hg : 0<g) (he : s≤1) (hρ : 0<s-(r:ℝ)*g^2)
    (hfit : g^2+(r:ℝ)*(g^2+s/(N:ℝ))^2/(s-(r:ℝ)*g^2)≤1)
    (hDs : D≤s/8) (hD' : D≤1/64) (hDpos : 0<D)
    (hcost : f*δ/4+6*D≤(N:ℝ)*g^2/2) (hf : 0<f) (hf1 : f≤1) (hd : 0<δ)
    (hdcard : δ*((r:ℝ)+2)≤8) (hγ : p.R*g=p.γ) (hR : 0<p.R) (hε : 0<p.ε)
    (h0 : p.ε<Real.log 2) (hL : -Real.log p.ε=L) (hL1 : 1≤L)
    (hCeq : C=(p.R/p.γ)^2) (h128 : 128≤C) (hnC : 4096≤(p.n:ℝ)*C)
    (b t : ℕ) (walkBudget : ∀ v : Fin r → ℝ,(∀j,0≤v j) → ∃walk,walk.length=t ∧ pivots G (a^b*v i) walk v) (fire : 4*δ≤a^b*D)
    (delta : f*δ=32*(p.n:ℝ)^2*p.ε*((t:ℝ)+4)^2*L)
    (tiny : (p.n:ℝ)^2*p.ε*((t:ℝ)+4)*C≤1)
    (count : 16*(6+Real.log ((t:ℝ)+1))≤((p.n:ℝ)-1)*C)
    (η : ℝ) (hη : 0<η) :
    ∃I:Instance p,∀j≤t,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  classical
  let n : ℝ := p.n
  have np : 0<n := by dsimp [n]; exact_mod_cast p.n.pos
  have n1 : 1≤n := by dsimp [n]; exact_mod_cast p.n.pos
  let t' : ℝ := (t:ℝ)+4
  have tp : 1≤t' := by dsimp [t']; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have den : 0<n^2*p.ε*t' := by positivity
  let β := 1/(n^2*p.ε*t')
  let B := η*p.R^2/n
  have beta : β*(n^2*p.ε*t')=1 := one_div_mul_cancel den.ne'
  have bC : C≤β := by
    dsimp only [β]; apply (le_div_iff₀ den).2
    linarith only [tiny]
  have gp : 0<p.γ := hγ ▸ mul_pos hR hg
  have n2 : 2≤(p.n:ℕ) := by omega
  have prod : B*n=η*p.R^2 := div_mul_cancel₀ _ np.ne'
  by_cases large : β≤B
  · let V := f*δ/4
    let Z := 8/δ
    have bp : 1≤B := by linarith only [bC,h128,large]
    have posB : 0<B := by linarith only [bp]
    have t0 : 0≤(t:ℝ) := Nat.cast_nonneg _
    have pp : a^b≤1 := pow_le_one₀ ha ha1
    have dD : 4*δ≤D := fire.trans (by simpa using mul_le_mul_of_nonneg_right pp hDpos.le)
    have d1 : δ≤1 := by linarith only [dD,hD']
    have hlog : 0≤2*Real.log (2/δ)/B := by
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ((le_div_iff₀ hd).2 (by linarith only [d1])))) posB.le
    obtain ⟨hhot,hpush⟩ := RankThermal.hot n1 hε tp hf hf1 hL1 hL beta delta (show V=f*δ/4 from rfl) large
    let v := fun j : Fin r => if j=i then D/2 else 0
    have hv : ∀j, 0≤v j := fun j => by dsimp [v]; split <;> positivity
    obtain ⟨walk,hlen,hpaid⟩ := walkBudget v hv
    have hab : pivots G (2*δ) walk v := by
      refine pivots_mono G ?_ _ _ hpaid
      simp only [v,ite_eq_left rfl]
      linarith only [fire]
    have df : f*δ≤δ := by simpa using mul_le_mul_of_nonneg_right hf1 hd.le
    have h1 : max (t:ℝ) 1*(2*Real.log (2/δ)/B)≤V :=
      (mul_le_mul_of_nonneg_right (max_le (by dsimp [t'];linarith) tp) hlog).trans hpush
    have hscl : Real.log (2/δ)/B ≤ δ/2 := by
      have h2 := (mul_le_mul_of_nonneg_right (le_max_right (t:ℝ) 1) hlog).trans h1
      dsimp only [V] at h2
      rw [one_mul,mul_div_assoc] at h2
      linarith only [h2,df,hd]
    have tge : 1≤t'^2*L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ tp) hL1
    have nge : n≤n^2 := by nlinarith only [n1,mul_nonneg np.le (sub_nonneg.mpr n1)]
    have hshape : (p.n:ℝ)*p.ε<δ/4 := by
      nlinarith only [delta,df,mul_le_mul_of_nonneg_right nge hε.le,
        mul_le_mul_of_nonneg_left tge (mul_nonneg (sq_nonneg n) hε.le),mul_pos np hε]
    obtain ⟨I,hI⟩ := horizon hn hr hN i walk hC he hab hg hρ hfit hDs hD' hDpos hγ hR bp hd d1
      hshape h0 ((le_div_iff₀ hd).2 (by linarith only [hdcard]))
      (show 8≤δ*Z by dsimp [Z];field_simp; norm_num)
      (show 4≤D*Z by dsimp [Z];rw [←mul_div_assoc,le_div_iff₀ hd];linarith only [dD,hd])
      hcost le_rfl (show 0<V by dsimp [V];positivity) (by simpa only [hlen] using hhot)
      (by rw [hlen];exact ((mul_le_mul_of_nonneg_right (le_max_left (t:ℝ) 1) hlog).trans h1).trans (show V≤δ by dsimp [V];linarith only [df,hd]))
      hscl
    have hη' : B*(p.n:ℝ)/p.R^2=η := by rw [prod];field_simp
    exact ⟨I,by simpa only [hη',hlen] using hI⟩
  · have boundn : n*C≤n*β := mul_le_mul_of_nonneg_left bC np.le
    have total : n^2*p.ε*β*t'=1 := by linear_combination beta
    have inv : (n*β)*p.ε*n≤1 := by
      nlinarith only [total,mul_le_mul_of_nonneg_left tp
        (mul_nonneg (mul_nonneg (sq_nonneg n) hε.le) (by dsimp [β];positivity : 0≤β))]
    have cost : (t:ℝ)*((n*β)*p.ε)*4096≤C := by
      apply le_of_mul_le_mul_left (a:=n) _ np
      have h := mul_le_mul_of_nonneg_left (show (t:ℝ)≤t' by dsimp [t'];linarith)
        (mul_nonneg (mul_nonneg (sq_nonneg n) hε.le) (by dsimp [β];positivity : 0≤β))
      nlinarith only [h,total,hnC]
    apply LongTails.Proofs.SeparableLogisticIsotonic.CalendarSmall.fromCosts h128 hCeq hη hR gp hε h0 n2 boundn inv
      (by linarith only [boundn,hnC]) _ cost count
    rw [←prod,mul_comm n β]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge large) np.le


end CliqueHot

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision

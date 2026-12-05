import LongTails.Proofs.SeparableLogisticRepeatedScale
import LongTails.Proofs.SeparableLogisticModerateBridge
import LongTails.Proofs.SeparableLogisticFiniteWitness
import LongTails.Proofs.SeparableLogisticRepeatTuning
import Mathlib.Data.List.FinRange

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticFiniteWitness

namespace LongTails.Proofs.SeparableLogisticRepeatedDepth

lemma with_prefix {p : Params} {r k : ℕ} (hk : 0<k) (hn : r+k=(p.n : ℕ)) (hr : 2≤r)
    {g a s Q : ℝ} (hg : 0<g) (ha : 0<a) (ha' : a<1)
    (hs : 0<s) (he : s=1-((r:ℝ)-1)*a) (hgap : 0<s-r*g^2)
    (J : ℕ) (u L D U : ℝ) (hu : u=2*(J:ℝ)+1)
    (hL : L=g^2+r*(g^2+s/(u*k))^2/(s-r*g^2)) (hcap : L≤1)
    (hU : (r:ℝ)≤U) (hUa : 1/a≤U) (hDU : 1≤32*D*U)
    (hDpos : 0<D) (hDs : 2*D≤s) (hD' : D≤1/4) (hD : 2*D≤(p.n:ℝ)*g^2/2)
    (hwarm : 0<J → 4*D≤s ∧ 8*u≤s*(1024*U) ∧ 2*r*D/(u*k)+8/(1024*U)≤r*s/(u*k)-k*(u-2)*L)
    (hnJ : (p.n:ℝ)*J≤1024*U)
    (hγ : p.R*g=p.γ) (hR : 0<p.R) (hε : 0<p.ε) (h0 : p.ε<Real.log 2)
    (m : ℕ) (hm : 0<m) (hQ : 0<Q) (hacc : (p.n:ℝ)*p.ε*Q^100<1)
    (hsteps : let V := Q/(1024*U)
      (m:ℝ)+1≤min (V^(1/((r-1:ℕ):ℝ))/2) (Real.log V/(2*((r-1:ℕ):ℝ)*Real.log (1/a))))
    {d : ℕ} (hd : 2≤d) (hdn : d+1=(p.n:ℕ)) (hneg : 1≤(d:ℝ)*(1-2*g^2)) (B : ℝ) (hB : 0<B) :
    ∃ I : Instance p, ∀ j ≤ m^(r-1),p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  classical
  let V := Q/(1024*U)
  have hr' : 2≤(r:ℝ) := by exact_mod_cast hr
  have hrr : 0<(r:ℝ) := by linarith
  have hU₀ : 0<U := hrr.trans_le hU
  have hV₀ : 0<V := by dsimp [V]; positivity
  obtain ⟨hV,hT,hfire⟩ := SeparableLogisticRepeatTuning.bounds (by omega : 0<r-1) ha ha' hV₀ hsteps
  have hVQ : V*(1024*U)=Q := div_mul_cancel₀ _ (by positivity)
  have hQV : 1024*V≤Q := by nlinarith only [mul_le_mul_of_nonneg_left (show 1≤U by linarith) hV₀.le,hVQ]
  have hQ' : 1024≤Q := by linarith
  have hQr : (r:ℝ)+2≤Q := by nlinarith only [mul_le_mul_of_nonneg_right hV hU₀.le,hVQ,hU,hr']
  have haQ : 4≤a*Q := by
    have hh := (div_le_iff₀ ha).mp hUa
    have hv := mul_le_mul_of_nonneg_left hh hV₀.le
    nlinarith only [congrArg (fun z:ℝ => a*z) hVQ,hv,hV]
  have hQD : 32*V≤D*Q := by
    nlinarith only [mul_le_mul_of_nonneg_left hDU hV₀.le,congrArg (fun z:ℝ => D*z) hVQ]
  have hsize : 1024*U≤Q := by nlinarith only [mul_le_mul_of_nonneg_right hV hU₀.le,hVQ]
  have hwarm' (hj : 0<J) : 4*D≤s ∧ 8*u≤s*Q ∧ 2*r*D/(u*k)+8/Q≤r*s/(u*k)-k*(u-2)*L := by
    obtain ⟨h₁,h₂,h₃⟩ := hwarm hj
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left hsize hs.le),
      (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsize) _).trans h₃⟩
  have hlevel : 2≤((p.n:ℝ)*g^2)*Q := by nlinarith only [hQD,hV,mul_le_mul_of_nonneg_right hD hQ.le]
  cases h : List.finRange r with
  | nil => have hh := congrArg List.length h; simp at hh; omega
  | cons i l =>
    have hnod : (i :: l).Nodup := h ▸ List.nodup_finRange r
    have hlen : r=l.length+1 := by simpa using congrArg List.length h
    have hd' : r-1=l.length := by omega
    rw [hd'] at hT hfire ⊢
    have hδ : 32≤a^((2*m+1)*l.length)*D*Q := by
      nlinarith only [hfire,mul_le_mul_of_nonneg_left hQD (pow_nonneg ha.le ((2*m+1)*l.length))]
    have htime : ((schedule m i l).length:ℝ)+4 ≤ Q := by
      have h₁ : ((schedule m i l).length:ℝ)≤(2*(m:ℝ))^l.length := by exact_mod_cast schedule_upper m hm i l
      linarith only [h₁,hT,hQV,hV]
    exact SeparableLogisticRepeatedScale.combined hk hn hr i l hnod m hm hg ha ha'.le hs he hgap J u L hu hL hcap hwarm' (hnJ.trans hsize) hD
      hDs hD' hDpos hγ hR hε h0 hQ' hQr haQ (by linarith only [hQD,hV]) hlevel hδ htime hacc B hB
      (fun hl T hTQ => SeparableLogisticModerateBridge.scaled hd hdn hg hneg hR hγ hB hQ' hl hε h0 T hTQ hacc)

lemma hard {p : Params} {r k : ℕ} (hk : 0<k) (hn : r+k=(p.n : ℕ)) (hr : 2≤r)
    {g a s c Q : ℝ} (hg : 0<g) (ha : 0<a) (ha' : a<1)
    (hs : 0<s) (he : s=1-((r:ℝ)-1)*a) (hgap : 0<s-r*g^2)
    (hcap : g^2*((r:ℝ)*k^2+s*k^2+2*r*k*s) ≤ s*(k^2-r*s))
    (hcg : c*g^2=1) (hγ : p.R*g=p.γ) (hR : 0<p.R) (hε : 0<p.ε) (h0 : p.ε<Real.log 2)
    (m : ℕ) (hm : 0<m) (hQ : 0<Q) (hacc : (p.n:ℝ)*p.ε*Q^100<1)
    (hsteps : let V := Q/(1024*max (r:ℝ) (max (c/r) (1/a)))
      (m:ℝ)+1≤min (V^(1/((r-1:ℕ):ℝ))/2) (Real.log V/(2*((r-1:ℕ):ℝ)*Real.log (1/a))))
    {d : ℕ} (hd : 2≤d) (hdn : d+1=(p.n:ℕ)) (hneg : 1≤(d:ℝ)*(1-2*g^2)) (B : ℝ) (hB : 0<B) :
    ∃ I : Instance p, ∀ j ≤ m^(r-1),p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  let U := max (r:ℝ) (max (c/r) (1/a))
  let D := (r:ℝ)*g^2/8
  have hr' : 2≤(r:ℝ) := by exact_mod_cast hr
  have hrr : 0<(r:ℝ) := by linarith
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hn' : (r:ℝ)≤p.n := by exact_mod_cast (by omega : r≤(p.n:ℕ))
  have hU : (r:ℝ)≤U := le_max_left _ _
  have hUa : 1/a≤U := (le_max_right _ _).trans (le_max_right _ _)
  have hUc : c/r≤U := (le_max_left _ _).trans (le_max_right _ _)
  have hdU : 1≤32*D*U := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hrr).mp hUc) (sq_nonneg g)
    dsimp only [D]
    nlinarith only [hh,hcg]
  have hp : 0<D := by dsimp only [D]; positivity
  have hs' : s≤1 := by nlinarith only [he,mul_nonneg (show 0≤(r:ℝ)-1 by linarith) ha.le]
  have hDs : 2*D≤s := by dsimp only [D]; nlinarith only [hgap,hp]
  have hD' : D≤1/4 := by dsimp only [D]; linarith only [hs',hgap]
  have hD : 2*D≤(p.n:ℝ)*g^2/2 := by
    dsimp only [D]; nlinarith only [mul_le_mul_of_nonneg_right hn' (sq_nonneg g),hp]
  exact with_prefix hk hn hr hg ha ha' hs he hgap 0 1 _ D U (by norm_num) rfl
    (by simpa using SeparableLogisticHelperMultiplicity.unit_radius hk' hgap hcap)
    hU hUa hdU hp hDs hD' hD (by intro h; omega) (by simpa using (show 0≤1024*U by linarith))
    hγ hR hε h0 m hm hQ hacc hsteps hd hdn hneg B hB

end LongTails.Proofs.SeparableLogisticRepeatedDepth

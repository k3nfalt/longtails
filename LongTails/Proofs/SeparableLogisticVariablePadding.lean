import LongTails.Proofs.SeparableLogisticPaddedBounds

namespace LongTails.Proofs.SeparableLogisticVariablePadding

open LongTails.Proofs.SeparableLogisticSquare
open SeparableLogisticOrthogonalPadding SeparableLogisticSimplexFrame SeparableLogisticReplication
open SeparableLogisticExecution SeparableLogisticPaddedBounds

lemma radius {p q : Params} (D : Instance p) (e : Fin p.n ↪ Fin q.n) (b : Fin q.n) {k r : ℕ}
    (f : Fin p.n × Fin k ⊕ Fin r ≃ Fin q.n) (hk : 0<k) (pos : 0<q.R) (le : q.R≤p.R) :
    LongTails.Proofs.SeparableLogisticSquare.radius (dataset D.val e b f)=p.R := by
  obtain ⟨i,eq⟩ := exists_eq_ciSup_of_finite (f:=fun j => ‖D.val.x j‖)
  change ‖D.val.x i‖=LongTails.Proofs.SeparableLogisticSquare.radius D.val at eq
  have same (j) : ‖signed D.val j‖=‖D.val.x j‖ := by unfold signed;split <;> simp
  refine SeparableLogisticInstances.radius_of_witness _ ?_ (f (.inl (i,⟨0,hk⟩))) ?_
  · intro j
    change ‖rows D.val e b (f.symm j)‖≤p.R
    cases f.symm j with
    | inl z => exact ((embed e).norm_map _).le.trans ((SeparableLogisticComparator.norm_signed_le _ _).trans_eq D.property.2)
    | inr z => simpa [rows,norm_smul,base,abs_of_pos pos] using le
  · simp [dataset,rows,same,eq,D.property.2]

lemma realize {p : Params} (d : ℕ+) (hd : 2≤(d:ℕ)) (hn : (d:ℕ)<p.n) (hs : (d:ℕ)+1<p.n)
    (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε) (u : ℝ) (u1 : 1≤u)
    (room : u+1≤(p.R/p.γ)^2) (η : ℝ) (hp : 0<η) (t : ℕ)
    (hard : let q : Params := ⟨d,2*p.ε,p.R/Real.sqrt u,p.R⟩
      ∀ _I : Instance q,∀ α : ℝ, η/2≤α → α≤η →
        ∃ D : Instance q,q.ε<loss D.val ((stoppedStep D.val α)^[t] 0)) :
    ∃ I : Hard p,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let c:=(p.R/p.γ)^2
  let filler:=p.R/Real.sqrt (c-u)
  let q : Params := ⟨d,2*p.ε,p.R/Real.sqrt u,p.R⟩
  let outer := {p with R:=filler}
  have up := zero_lt_one.trans_le u1
  have diff : 1≤c-u := by linarith only [room]
  have wp := Real.sqrt_pos.mpr (zero_lt_one.trans_le diff)
  have wp' := Real.sqrt_pos.mpr up
  have fp : 0<filler := div_pos rp wp
  have hu : 1≤Real.sqrt u := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt u1
  have hw : 1≤Real.sqrt (c-u) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt diff
  have fr : filler≤p.R := div_le_self rp.le hw
  have qg : 0<q.γ := div_pos rp wp'
  have qr : q.γ≤q.R := div_le_self rp.le hu
  let a:=Real.sqrt u*(p.γ/p.R)
  let g:=Real.sqrt (c-u)*(p.γ/p.R)
  have ap : 0<a := mul_pos wp' (div_pos gp rp)
  have gp' : 0<g := mul_pos wp (div_pos gp rp)
  have sq : a^2+g^2=1 := by
    dsimp only [a,g];rw [mul_pow,mul_pow,Real.sq_sqrt up.le,Real.sq_sqrt (zero_le_one.trans diff),←add_mul,add_sub_cancel]
    dsimp only [c];field_simp
  have aγ : a*q.γ=p.γ := by change (Real.sqrt u*(p.γ/p.R))*(p.R/Real.sqrt u)=p.γ;field_simp
  have gγ : g*outer.R=outer.γ := by change (Real.sqrt (c-u)*(p.γ/p.R))*(p.R/Real.sqrt (c-u))=p.γ;field_simp
  obtain ⟨I⟩ := inhabited q hd qg qr
  obtain ⟨k,r,hk,hr,card,half⟩ := packing d.pos hn
  let f : Fin q.n × Fin k ⊕ Fin r ≃ Fin outer.n := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];exact card)
  let e : Fin q.n ↪ Fin outer.n := Fin.castLEEmb hn.le
  let b : Fin outer.n := ⟨d,hn⟩
  have ne (i : Fin q.n) : e i≠b := fun eq => (Nat.ne_of_lt i.isLt) (congrArg Fin.val eq)
  let μ := ((k:ℝ)*(d:ℝ))/(p.n:ℝ)
  have np : 0<(p.n:ℝ) := by exact_mod_cast p.n.pos
  have mu : 1/2≤μ := by
    apply (le_div_iff₀ np).mpr
    have o : (p.n:ℝ)≤2*((d:ℝ)*k) := by exact_mod_cast half
    linarith only [o]
  have top : μ≤1 := by
    apply (div_le_one np).mpr
    have o : (d:ℝ)*k≤(p.n:ℝ) := by exact_mod_cast (show (d:ℕ)*k≤(p.n:ℕ) by omega)
    linarith only [o]
  obtain ⟨D,bad⟩ := hard I.toInstance (η*μ) (by linarith only [mul_le_mul_of_nonneg_left mu hp.le])
    (mul_le_of_le_one_right hp.le top)
  let raw := dataset D.val e b f
  let data : Data p := ⟨raw.x,raw.positive⟩
  have gm := margin_eq D e b ne f hk hr ap gp' qg fp sq aγ gγ
  have rad := radius D e b f hk fp fr
  have risk := SeparableLogisticPaddedExecution.misses_core D e b ne f hk η t
    (show outer.ε≤μ*q.ε by change p.ε≤μ*(2*p.ε);nlinarith only [mul_le_mul_of_nonneg_right mu ep.le]) bad
  have spare : Spare data := by
    refine SeparableLogisticExecution.spare_of_factor data
      (fun j => (f.symm j).elim (fun v => Sum.inl v.1) (fun _ => Sum.inr ()))
      (Sum.elim (fun i => embed e (signed D.val i)) (fun _ => outer.R • base b))
      (by simpa using hs) (fun j => ?_)
    change (if raw.positive j then raw.x j else -raw.x j) = _
    simp only [raw,dataset,ite_true]
    rcases f.symm j with v | v <;> rfl
  exact ⟨⟨data,gm,rad,spare⟩,risk⟩

end LongTails.Proofs.SeparableLogisticVariablePadding

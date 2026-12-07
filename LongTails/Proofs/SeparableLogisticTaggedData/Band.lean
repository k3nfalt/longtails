import LongTails.Proofs.SeparableLogisticTaggedData.Calendar
import LongTails.Proofs.SeparableLogisticExactCalendar.Band
import LongTails.Proofs.SeparableLogisticExactCalendar.Budget

section
open Real LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticPairedClock
namespace LongTails.Proofs.SeparableLogisticExactCalendar.Paired
noncomputable section
lemma Plan.tagged {p:Params}{r N T:ℕ}(F:Plan p r N T ((p.R/p.γ)^2))
    (rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(eu:p.ε<log 2)(pos:0<T)
    (short:64*((p.n:ℝ)-1)≤(p.R/p.γ)^2)
    (tags:(N:ℝ)*(1+(1+2*(r:ℝ)/(N:ℝ))^2)≤(p.R/p.γ)^2)(η:ℝ)(ηp:0<η):
    ∃D:Instance p,LongTails.Proofs.SeparableLogisticTaggedData.obtuse D.val ∧
      ∀j≤T,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0):=by
  let g:=p.γ/p.R
  let B:=η*p.R^2/(p.n:ℝ)
  have actual:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];field_simp
  rw [←actual,←F.len]
  exact LongTails.Proofs.SeparableLogisticExactCalendar.taggedPaid F.n_eq F.core F.helpers (g:=g) (div_pos gp rp) (by dsimp only [g];field_simp)
    F.price F.space F.fit (by dsimp only [g];field_simp) rp ep eu F.G F.net F.key F.l F.v
    F.nonneg F.mass F.schedule F.positive F.bounded F.accuracy F.cost (F.len.symm ▸ pos) short tags B (by dsimp only [B];positivity)

lemma sectorCount {p : Params} (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε)
    (eu : p.ε<log 2) {m T : ℕ} (mp : 0<m) (room : 2*m<(p.n:ℕ))
    (pos:0<T)(short:64*((p.n:ℝ)-1)≤(p.R/p.γ)^2)
    (tags:let N:ℝ:=((p.n:ℕ)-2*m:ℕ);N*(1+(1+2*(2*m:ℕ)/N)^2)≤(p.R/p.γ)^2)
    (cap : T≤offer p.n m ((p.R/p.γ)^2) p.ε) (η : ℝ) (ηp : 0<η) :
    ∃D:Instance p,LongTails.Proofs.SeparableLogisticTaggedData.obtuse D.val ∧ ∀j≤T,p.ε<loss D.val ((stoppedStep D.val η)^[j] 0):=by
  obtain ⟨F⟩:=fundedPlan ep mp room (by omega : 0<T) cap
  exact F.tagged rp gp ep eu pos short (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using tags) η ηp
end
end LongTails.Proofs.SeparableLogisticExactCalendar.Paired
end

section
open Real LongTails.Setups.SeparableLogisticLossGD
namespace LongTails.Proofs.SeparableLogisticExactCalendar.Paired

lemma taggedBand (p:Params)(large:64≤(p.n:ℕ))(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(eu:p.ε<log 2)
    (cl:(p.n:ℝ)^2≤(p.R/p.γ)^2)(cu:(p.R/p.γ)^2≤2*(p.n:ℝ)^2)
    (acc:(p.n:ℝ)*p.ε≤exp (-(p.n:ℝ)*(5*log (p.n:ℝ)/2+64*sqrt (log (p.n:ℝ))))):
    ∀η>0,∃D:Instance p,LongTails.Proofs.SeparableLogisticTaggedData.obtuse D.val ∧
    ∀t≤(p.n:ℕ)^(((p.n:ℕ)-4)/2-1),∀O:OracleTemplate.Oracle (Point p) (Point p×Bool),
      spec.admissible p D O→∀(seed:(gd p η).Seed)(ξ:(k:ℕ)→O.Seed k),
      p.ε<loss D.val (OracleTemplate.execute O (gd p η) (fun _=>t) seed ξ):=by
  intro η ηp
  suffices raw : ∃D:Instance p,LongTails.Proofs.SeparableLogisticTaggedData.obtuse D.val ∧
      ∀t≤(p.n:ℕ)^(((p.n:ℕ)-4)/2-1),p.ε<loss D.val ((SeparableLogisticExecution.stoppedStep D.val η)^[t] 0) by
    obtain ⟨D,off,miss⟩:=raw
    refine ⟨D,off,fun t ht O ad seed ξ=>?_⟩
    rw [SeparableLogisticExecution.execute_stopped p D η O ad t seed ξ]
    exact miss t ht
  let n:ℕ:=p.n
  let m:=(n-4)/2
  let r:=2*m
  let N:=n-r
  let c:=(p.R/p.γ)^2
  have four:4≤N:=by dsimp only [N,r,m,n];omega
  have fit:r<n:=by dsimp only [r,m,n];omega
  have mp:0<m:=by dsimp only [m,n];omega
  have x64:64≤(n:ℝ):=by exact_mod_cast large
  have rx:(r:ℝ)≤n:=by exact_mod_cast fit.le
  have N4:(4:ℝ)≤N:=by exact_mod_cast four
  have Np:0<(N:ℝ):=by linarith only [N4]
  have hr:((n:ℝ)+r)/(N:ℝ)≤(n:ℝ)/2:=by
    rw [div_le_iff₀ Np];nlinarith only [rx,mul_le_mul_of_nonneg_left N4 (Nat.cast_nonneg n (α:=ℝ))]
  have hn:0≤((n:ℝ)+r)/(N:ℝ):=by positivity
  change (n:ℝ)^2≤c at cl
  have lim:=mul_le_mul_of_nonneg_right x64 (Nat.cast_nonneg n (α:=ℝ))
  have geo:max 64 (3*(r:ℝ)-1)≤c ∧ 1+(((n:ℝ)+r)/(N:ℝ))^2≤c:=by
    refine ⟨max_le (by nlinarith only [lim,cl,x64]) (by nlinarith only [rx,lim,cl,x64]),?_⟩
    nlinarith only [mul_self_le_mul_self hn hr,cl,lim,x64]
  have five:N≤5:=by dsimp only [N,r,m,n];omega
  have N5:(N:ℝ)≤5:=by exact_mod_cast five
  have sumNR:(r:ℝ)+(N:ℝ)=n:=by exact_mod_cast (show r+N=n by dsimp only [N];omega)
  have sq: (N:ℝ)*(1+(1+2*(r:ℝ)/N)^2)≤c:=by
    have eq:(N:ℝ)*(1+(1+2*(r:ℝ)/N)^2)=(N:ℝ)+((n:ℝ)+r)^2/N:=by rw [←sumNR];field_simp;ring
    have nr:(n:ℝ)+r≤2*n-4:=by linarith only [sumNR,N4]
    have pos:0≤(n:ℝ)^2-5:=by nlinarith only [x64,lim]
    have comp:((n:ℝ)+r)^2 ≤ ((n:ℝ)^2-5)*N:=by
      nlinarith only [pow_le_pow_left₀ (show 0≤(n:ℝ)+r by positivity) nr 2,
        mul_le_mul_of_nonneg_left N4 pos,x64]
    have hr':((n:ℝ)+r)^2/N≤(n:ℝ)^2-5:=(div_le_iff₀ Np).mpr comp
    rw [eq];linarith only [cl,N5,hr']
  apply sectorCount rp gp ep eu mp fit (pow_pos (show 0<n by omega) _) (by
    change (64:ℝ)*((n:ℝ)-1)≤c;nlinarith only [lim,cl]) sq _ η ηp
  change _≤(if max 64 (3*(r:ℝ)-1)≤c ∧ 1+(((n:ℝ)+r)/(N:ℝ))^2≤c then rate n r m c p.ε else 0)
  rw [ite_eq_left geo]
  exact bandRate (r:=r) rfl mp large fit.le (by dsimp only [r,m,n];omega) cl cu ep acc
end LongTails.Proofs.SeparableLogisticExactCalendar.Paired
end

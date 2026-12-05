import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.WordLength

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PrefixPrice
open LogisticRenewal.Thermal LogisticRenewal.Isotonic
open LongTails.Proofs.SeparableLogisticIsotonic.Balance
open LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate LongTails.Proofs.SeparableLogisticExecution

lemma bookedEnvelope {A C:ℝ} (ap:1≤A) (cp:1≤C) :
    let t:=envelope A C
    ∃ a:ℕ→ℝ, (∀i<t,1≤a i) ∧ 0<A*C ∧ mass a t≤A*C ∧ booked a t (A*C) C := by
  let t:=envelope A C
  obtain ⟨a,fit,all⟩:=extremum (A:=A) (zero_le_one.trans cp)
  have apos:=zero_lt_one.trans_le ap
  have pc : 0<A*C:=mul_pos apos (zero_lt_one.trans_le cp)
  have cap:mass a t≤A*C:=by
    have each i (il:i<t) : a i*(1/A)≤contact (a i*(1/A)):=by
      obtain ⟨lo,hi⟩:=fit i il
      have h:a i/A≤1:=(div_le_one apos).mpr hi
      have h':0≤a i/A:=div_nonneg (zero_le_one.trans lo) apos.le
      unfold contact;rw [←div_eq_mul_one_div]
      nlinarith only [mul_nonneg h' (sub_nonneg.mpr h)]
    have paid:=(Finset.sum_le_sum (s:=Finset.range t) (fun i hi=>each i (Finset.mem_range.mp hi))).trans
      (all t le_rfl (fun _=>1/A) (fun _=>one_div_pos.mpr apos) monotone_const)
    rw [←Finset.sum_mul,←div_eq_mul_one_div,div_le_iff₀ apos,mul_comm C A] at paid
    exact paid
  have book:booked a t (A*C) C:=fun m hm v vm vl=>all m hm v (fun i=>(one_div_pos.mpr pc).trans_le (vl i)) vm
  exact ⟨a,fun i hi=>(fit i hi).1,pc,cap,book⟩

lemma envelopeBound {A C δ R u : ℝ} (ap:1≤A) (cp:1≤C)
    (dp:0<δ) (ds:δ≤1/4) (rp:1≤R) (up:0≤u)
    (flat:(1/2:ℝ)^u*(1+R^(-(1+δ)))≤1) (pivot:δ^u+R^(-(1-4*δ^2))≤1) :
    (envelope A C:ℝ)+1 ≤ (2/δ+1)*(A*C)^u*R^C := by
  let t:=envelope A C
  obtain ⟨a,unit,pc,cap,book⟩:=bookedEnvelope ap cp
  have result:=potential dp ds rp up flat pivot t a (A*C) C unit pc cap book
  have cmp:=Real.rpow_le_rpow (zero_le_one.trans (le_max_left 1 (mass a t)))
    (max_le (one_le_mul_of_one_le_of_one_le ap cp) cap) up
  have zn:0≤2/δ+1:=by positivity
  exact result.trans (by unfold weight;rw [mul_assoc];gcongr)

lemma durationFrom {n C ε R u K:ℝ} (np:1≤n) (cp:1≤C) (ep:0<ε) (rp:1≤R) (up:0≤u) (kp:0≤K)
    (bound:∀A:ℝ,1≤A→(envelope A C:ℝ)+1≤K*(A*C)^u*R^C) :
    C/(scale n C ε*ε)≤K*(131072*max n (2*C/ε)*C)^u*R^C := by
  let H:=scale n C ε
  obtain ⟨ge,matched,split⟩:=crossing np cp ep
  change n≤H at ge
  have Hpos:0<H:=zero_lt_one.trans_le (np.trans ge)
  have hfit:H≤max n (2*C/ε):=by
    rcases split with base|⟨hn,last⟩
    · exact le_trans base.le (le_max_left ..)
    · have half : 1≤H/2:=np.trans hn
      have one:=LongTails.Proofs.SeparableLogisticIsotonic.Balance.one (A:=131072*(H/2)) (by linarith) cp
      have cast:(1:ℝ)≤envelope (131072*(H/2)) C:=by exact_mod_cast one
      apply (le_max_right n (2*C/ε)).trans'
      apply (le_div_iff₀ ep).mpr
      change H/2*ε*(envelope (131072*(H/2)) C:ℝ)<C at last
      nlinarith only [last,mul_le_mul_of_nonneg_left cast (mul_nonneg (zero_le_one.trans half) ep.le)]
  have matched':C/(H*ε)≤envelope (131072*H) C := by
    rw [div_le_iff₀ (mul_pos Hpos ep)]
    exact matched.trans_eq (mul_comm ..)
  have val:=bound (131072*H) (by linarith)
  have rr:=Real.rpow_nonneg (zero_le_one.trans rp) C
  have m0:0≤131072*H*C:=by positivity
  have m:131072*H*C≤131072*max n (2*C/ε)*C:=by gcongr
  apply matched'.trans
  apply (show (envelope (131072*H) C:ℝ) ≤ (envelope (131072*H) C:ℝ)+1 by linarith).trans
  exact val.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow m0 m up) kp) rr)

lemma duration {n C ε δ R u:ℝ} (np:1≤n) (cp:1≤C) (ep:0<ε)
    (dp:0<δ) (ds:δ≤1/4) (rp:1≤R) (up:0≤u)
    (flat:(1/2:ℝ)^u*(1+R^(-(1+δ)))≤1) (pivot:δ^u+R^(-(1-4*δ^2))≤1) :
    C/(scale n C ε*ε)≤(2/δ+1)*(131072*max n (2*C/ε)*C)^u*R^C := by
  exact durationFrom np cp ep rp up (by positivity) (fun _ ap=>envelopeBound ap cp dp ds rp up flat pivot)

lemma run {p:Params} (D:Instance p) (yp:0<p.γ) (ep:0<p.ε) (cp:1≤(p.R/p.γ)^2)
    {δ R u : ℝ} (dp:0<δ) (ds:δ≤1/4) (rp:1≤R) (up:0≤u)
    (flat:(1/2:ℝ)^u*(1+R^(-(1+δ)))≤1) (pivot:δ^u+R^(-(1-4*δ^2))≤1)
    (O:Oracle (Point p) (Point p × Bool)) (law:spec.admissible p D O) :
    let n:=(p.n:ℝ)
    let C:=(p.R/p.γ)^2
    let E:=(2/δ+1)*(131072*max n (2*C/p.ε)*C)^u*R^C
    let η:=choice n C p.ε/p.R^2
    let K:=⌈2^35*(1+n*C+E)⌉₊
    ∀(s:(gd p η).Seed) (ξ:(j:ℕ)→O.Seed j), loss D.val (OracleTemplate.execute O (gd p η) (fun _=>K) s ξ)≤p.ε := by
  intro n C E η K s ξ
  have np:1≤n:=by dsimp only [n];exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have val:=duration np cp ep dp ds rp up flat pivot
  change C/(scale n C p.ε*p.ε)≤E at val
  have fit:⌈34359738368*(1+n*C+C/(scale n C p.ε*p.ε))⌉₊≤K:=by
    apply Nat.ceil_mono
    norm_num
    linarith only [val]
  have earlier:=accurate D yp ep cp O law s ξ
  rw [LongTails.Proofs.SeparableLogisticExecution.execute_stopped] at earlier ⊢ <;> try exact law
  obtain ⟨j,eq⟩:=Nat.exists_eq_add_of_le fit
  change K=_ at eq
  rw [eq,Nat.add_comm,Function.iterate_add_apply]
  rwa [Function.iterate_fixed (show stoppedStep D.val η _=_ from ite_eq_left earlier) j]

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.PrefixPrice

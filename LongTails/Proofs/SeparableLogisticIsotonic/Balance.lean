import LongTails.Proofs.SeparableLogisticIsotonic.ThermalEnvelope
import LongTails.Proofs.SeparableLogisticScalarWord

namespace LongTails.Proofs.SeparableLogisticIsotonic.Balance

open LongTails.Algorithms.SeparableLogisticContactStep


open LogisticRenewal.Thermal LogisticRenewal.Isotonic SeparableLogisticScalarReserve
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution

lemma actual {A C:ℝ} {N:ℕ} (ap:0<A) :
    admissible A C N ↔ ∃a:ℕ→ℝ,ValidWord a N A C := by
  constructor
  · rintro ⟨a,ac,all⟩
    refine ⟨a,ac,fun t ht v vn vm=>?_⟩
    let w i:=max (1/A) (v i)
    have wp i:0<w i:=lt_of_lt_of_le (one_div_pos.mpr ap) (le_max_left ..)
    have wm:Monotone w:=monotone_const.max vm
    apply le_trans _ (all t ht w wp wm)
    apply Finset.sum_le_sum;intro i hi
    obtain ⟨one,top⟩:=ac i ((Finset.mem_range.mp hi).trans_le ht)
    by_cases low:v i≤1/A
    · rw [show w i=1/A from max_eq_left low]
      have az:=zero_le_one.trans one
      have max':a i*(1/A)≤1:=by rw [←div_eq_mul_one_div];exact (div_le_one ap).mpr top
      have ord:=mul_le_mul_of_nonneg_left low az
      dsimp only [contact]
      nlinarith only [mul_self_le_mul_self (sub_nonneg.mpr max') (show 1-a i*(1/A)≤1-a i*v i by linarith)]
    · rw [show w i=v i from max_eq_right (le_of_not_ge low),mul_comm (v i)]
  · rintro ⟨a,ac,all⟩
    refine ⟨a,ac,fun t ht v vp vm=>?_⟩
    simpa only [SeparableLogisticScalarReceipt.fee,mul_comm] using all t ht v (fun i=>(vp i).le) vm

lemma extremum {A C:ℝ} (cn:0≤C) : admissible A C (envelope A C) := by
  classical
  let G:=(Finset.range (⌊A*C⌋₊+1)).filter (admissible A C)
  have zero:0∈G := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),fun _=>1,by simp,?_⟩
    intro l h _ _ _;have eq:l=0:=by omega
    simpa [eq] using cn
  have mem:G.sup id∈G := by
    simpa using Finset.sup_mem_of_nonempty (f:=id) (show G.Nonempty from ⟨0,zero⟩)
  rw [filtered];exact (Finset.mem_filter.mp mem).2

lemma one {A C:ℝ} (size:1≤A) (room:1≤C) : 1≤envelope A C := by
  apply maximum (zero_lt_one.trans_le size)
  refine ⟨fun _=>1,fun _ _=>⟨le_rfl,size⟩,?_⟩
  intro l hl v _ _
  interval_cases l <;> simp [contact] <;> nlinarith only [room,sq_nonneg (v 0-1)]

lemma crossing {n C ε:ℝ} (np:1≤n) (cp:1≤C) (ep:0<ε) :
    n≤scale n C ε ∧ C≤scale n C ε*ε*(envelope (131072*scale n C ε) C:ℝ) ∧
    (scale n C ε=n ∨ n≤scale n C ε/2 ∧ scale n C ε/2*ε*(envelope (131072*(scale n C ε/2)) C:ℝ)<C) := by
  classical
  let good:=fun k:ℕ=>C≤((2:ℝ)^k*n)*ε*(envelope (131072*((2:ℝ)^k*n)) C:ℝ)
  have nz:0<n:=lt_of_lt_of_le zero_lt_one np
  let k:=⌈C/(n*ε)⌉₊
  have hk:C/(n*ε)≤(k:ℝ):=Nat.le_ceil _
  have pk:(k:ℝ)≤(2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  have e:1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
  have range:1≤131072*((2:ℝ)^k*n):=by nlinarith only [mul_le_mul e np (by norm_num) (by positivity : (0:ℝ)≤2^k)]
  have first:1≤(envelope (131072*((2:ℝ)^k*n)) C:ℝ) := Nat.one_le_cast.mpr (one range cp)
  have goodk:good k:=by
    apply le_trans _ (by simpa only [mul_one] using mul_le_mul_of_nonneg_left first (show 0≤(2:ℝ)^k*n*ε by positivity))
    have strict:C≤(2:ℝ)^k*(n*ε):=(div_le_iff₀ (by positivity)).mp (hk.trans pk)
    linarith only [strict,mul_assoc ((2:ℝ)^k) n ε]
  have existsk:∃j,good j:=⟨k,goodk⟩
  let j:=Nat.find existsk
  have idx:cutoff n C ε=j:=by
    have small:j≤k:=Nat.find_min' existsk goodk
    have mem:j∈Finset.range (k+1):=Finset.mem_range.mpr (Nat.lt_succ_of_le small)
    let f:=fun l:ℕ=>if good l then l else k
    change (Finset.range (k+1)).inf' ⟨j,mem⟩ f=j
    refine le_antisymm ((Finset.inf'_le f mem).trans ?_) (Finset.le_inf' _ _ ?_)
    · exact le_of_eq (ite_eq_left (Nat.find_spec existsk))
    · intro l _
      by_cases ok:good l
      · simpa only [f,ite_eq_left ok] using Nat.find_min' existsk ok
      · simpa only [f,ite_eq_right ok] using small
  have ge (k:ℕ): n≤(2:ℝ)^k*n:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=k) (by norm_num : (1:ℝ)≤2)) nz.le
  change _≤(2:ℝ)^(cutoff n C ε)*n ∧ _ ∧ _
  simp only [scale,idx]
  refine ⟨ge j,Nat.find_spec existsk,?_⟩
  cases h:j with
  | zero=>simp
  | succ s=>
    have before:¬good s:=Nat.find_min existsk (m:=s) (by change s<j;omega)
    have half:(2:ℝ)^(s+1)*n/2=(2:ℝ)^s*n:=by rw [pow_succ];ring
    exact Or.inr ⟨half ▸ ge s,half ▸ lt_of_not_ge before⟩

lemma cap {A C:ℝ} (pos:0≤A*C) : (envelope A C:ℝ)≤A*C := by
  classical
  have bound : envelope A C≤⌊A*C⌋₊:=by
    rw [filtered];apply Finset.sup_le;intro b hb
    have lt:=Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    change b≤_;omega
  exact (Nat.cast_le.mpr bound).trans (Nat.floor_le pos)

lemma count {n C ε:ℝ} (np:1≤n) (cp:1≤C) (ep:0<ε) :
    let H:=scale n C ε
    let h:=choice n C ε
    n≤h ∧ ⌈65536*((envelope (131072*h) C:ℝ)+1)+66*n*C⌉₊+⌈32*C/(h*ε)⌉₊≤
      ⌈34359738368*(1+n*C+C/(H*ε))⌉₊ := by
  intro H h
  obtain ⟨ge,_,base|⟨above,prior⟩⟩:=crossing np cp ep
  all_goals
    have hp : 0<H:=lt_of_lt_of_le (by linarith : 0<n) ge
    have F : 0<C/(H*ε):=div_pos (by linarith) (mul_pos hp ep)
    have mul : 0≤n*C:=by positivity
    refine ⟨le_max_left ..,?_⟩
    apply Nat.le_of_lt_succ
    have af:=Nat.ceil_lt_add_one (show 0≤65536*((envelope (131072*h) C:ℝ)+1)+66*n*C by positivity)
    have bf:=Nat.ceil_lt_add_one (show 0≤32*C/(h*ε) by dsimp [h,choice];positivity)
    have cf:=Nat.le_ceil (34359738368*(1+n*C+C/(H*ε)))
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
  · have eq:H=n:=base
    have eh:h=n:=by dsimp only [h,choice];rw [base,max_eq_left (by linarith : n/2≤n)]
    have val:=cap (A:=131072*n) (C:=C) (by positivity)
    rw [eh] at af
    rw [show 32*C/(h*ε)=32*(C/(H*ε)) by rw [eh,eq];ring] at bf ⊢
    rw [eh]
    linarith only [af,bf,cf,val,mul,F]
  · have eh:h=H/2:=max_eq_right above
    have val:(envelope (131072*h) C:ℝ)≤2*(C/(H*ε)):=by
      rw [eh,←mul_div_assoc (2:ℝ) C (H*ε),le_div_iff₀ (mul_pos hp ep)]
      change H/2*ε*(envelope (131072*(H/2)) C:ℝ)<C at prior
      linarith only [prior,show (envelope (131072*(H/2)) C:ℝ)*(H*ε)=2*(H/2*ε*(envelope (131072*(H/2)) C:ℝ)) by ring]
    have id : 32*C/(h*ε)=64*(C/(H*ε)):=by rw [eh];ring
    rw [id] at bf ⊢
    linarith only [af,bf,cf,val,mul,F]

open OracleTemplate

lemma accurate {p:Params} (D:Instance p) (yp:0<p.γ) (ep:0<p.ε) (cp:1≤(p.R/p.γ)^2)
    (O:Oracle (Point p) (Point p × Bool)) (law:spec.admissible p D O) :
    let C:=(p.R/p.γ)^2
    let n:=(p.n:ℝ)
    let H:=scale n C p.ε
    let η:=choice n C p.ε/p.R^2
    let K:=⌈34359738368*(1+n*C+C/(H*p.ε))⌉₊
    ∀(s:(gd p η).Seed) (ξ:(j:ℕ)→O.Seed j), loss D.val (OracleTemplate.execute O (gd p η) (fun _=>K) s ξ)≤p.ε := by
  intro C n H η K s ξ
  have np:1≤n:=by dsimp only [n];exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  obtain ⟨ge,fit⟩:=count np cp ep
  have early:=LogisticRenewal.Thermal.execute D yp ep ge O law s ξ
  rw [execute_stopped] at early ⊢
  any_goals exact law
  obtain ⟨extra,eq⟩:=Nat.exists_eq_add_of_le fit
  change K=_ at eq
  rw [eq,Nat.add_comm,Function.iterate_add_apply]
  rwa [Function.iterate_fixed (show stoppedStep D.val η _=_ from ite_eq_left early) extra]

end LongTails.Proofs.SeparableLogisticIsotonic.Balance

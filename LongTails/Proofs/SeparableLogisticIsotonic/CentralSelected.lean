import LongTails.Proofs.SeparableLogisticIsotonic.ResourceWindow
import LongTails.Proofs.SeparableLogisticIsotonic.VariableReserve
import LongTails.Proofs.SeparableLogisticIsotonic.CentralFactor
import LongTails.Proofs.SeparableLogisticIsotonic.CentralEngineering
import LongTails.Proofs.SeparableLogisticIsotonic.SelectedDuration
import LongTails.Proofs.SeparableLogisticIsotonic.CentralEngineering

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralSelected

open LongTails.Algorithms.SeparableLogisticContactStep


open LogisticRenewal.Thermal LogisticRenewal.Motif.Segments LogisticRenewal.Period.Clock
open CentralDesign CentralUnits CentralFactor

set_option maxHeartbeats 600000 in
lemma choose {n C K ε z y:ℝ} {d:ℕ} (fits:VariableReserve.Fits z C K d) (ck:C≤K) (phys:K≤2*y) (eq:z=Real.log n) (baseSize:10000000000≤z) (floor:2147483648*z≤C) (price:C≤2*y) (yl:z^2≤y) (yu:y≤z^4)
    (big:z^2000000≤Real.exp (z/100)) (np:0<n) (ep:0<ε)
    (win:ResourceWindow.valid n ε z C y) :
    let h:=LongTails.Algorithms.SeparableLogisticContactStep.scale n C ε
    let hot:=h*boost z y
    let J:=levels z
    let q:=Real.sqrt (Real.sqrt (h/donor z y))
    let A:=q^4
    let b:=q^2
    let c:=C-(d:ℝ)*(C/(256*J))
    let Q:=max 16 K
    let P:=(2+hot+n+A+K)^4
    let κ:=20*Real.log P+2
    let L:=16384*(1+K+Q+(J:ℝ)+κ)^2
    let σ:=2048*L^3
    CentralEngineering.Feasible n hot ε K A b κ L σ P ∧
      c+(2*LogisticRenewal.Motif.cheapestRadix (K+5) J+40)≤K ∧
      1≤c ∧ c≤C ∧ 1≤b ∧ 128*(1+c)*A≤(2:ℝ)^J ∧ 0≤κ ∧
      ∃T:ℕ,∃a:ℕ→ℝ,∃B:Choice a T J A b c Q,
        (∀i<T,0≤a i ∧ a i≤A) ∧ (∑i∈Finset.range T,a i)≤c*A ∧
        (envelope (131072*h) C:ℝ)≤(2^(3*d+143)*boost z y)*(Fintype.card (Active B.G.outerPick):ℝ)*(B.fine.N+1) := by
  intro h hot J q A b c Q P κ L σ
  have large:100000000≤z:=by linarith only [baseSize]
  have z1:1≤z:=by linarith only [large]
  have zpos:=zero_lt_one.trans_le z1
  have c1:1≤C:=by linarith only [floor,large]
  have cp:=zero_lt_one.trans_le c1
  have kp':0<K:=cp.trans_le ck
  have cs:C≤z^5:=by nlinarith only [price,yu,mul_nonneg (show 0≤z-2 by linarith only [large]) (pow_nonneg zpos.le 4)]
  have ct:=cs.trans (le_monomial z1 big (by decide))
  obtain ⟨fone,fcap,uone,ucap,fprod⟩:=factors (by linarith only [large]) yl yu
  obtain ⟨nt,nh,hi,hotBound,rp,bound⟩:=ResourceWindow.scales eq baseSize floor yl yu np ep win
  let t:=Real.exp (z/100)
  change n=t^100 at nt
  have lo:t^100≤h:=nt ▸ nh
  have tpos:0<t:=Real.exp_pos _
  have hp:0<h:=np.trans_le nh
  have jt:z≤t:=by simpa using le_monomial z1 big (show 1≤2000000 by decide)
  have t1:=z1.trans jt
  have fpos:=zero_lt_one.trans_le fone
  have raw:q^4=h/donor z y:=by
    dsimp only [q];rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (div_nonneg hp.le fpos.le)]
  have prod:((2:ℝ)^112*y^8)*q^4=hot:=by
    rw [←fprod,raw]
    dsimp only [hot];field_simp
  have raw':donor z y*q^4=h:=by rw [raw];field_simp
  have rowcap:=ResourceWindow.paid_rows zpos (zero_lt_one.trans_le ((one_le_pow₀ z1).trans yl)) (Real.sqrt_nonneg _) raw' win.1
  have tail:hot*ε*n≤1:=by
    have tail:=win.2.1
    change h*ε*n*boost z y≤1 at tail
    dsimp only [hot];linarith only [tail]
  have nnHot:n≤hot:=nh.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left uone hp.le)
  have fea:=CentralEngineering.parameters baseSize big yl yu kp' phys ep (Real.sqrt_nonneg _) prod nt nnHot hotBound rowcap tail
  have tq:=(ResourceWindow.amplitude t1 lo (Real.sqrt_nonneg _) fone
    (fcap.trans (le_monomial z1 big (by decide))) raw').1
  have ah:q^4≤h:=by rw [raw,div_le_iff₀ fpos];simpa only [mul_one] using mul_le_mul_of_nonneg_left fone hp.le
  obtain ⟨dd,room,ds,cone,margin⟩:=fits
  refine ⟨fea,margin,?_⟩
  have cap:Real.log C≤z/100:=by
    simpa only [Real.log_exp] using Real.log_le_log cp ct
  have wide:=range large hp cp dd cap bound
  have fp:=fone
  have height:2*donor z y≤h:=by
    calc
      _ ≤ t*t:=mul_le_mul (by linarith only [jt,large]) (fcap.trans (le_monomial z1 big (by decide))) fpos.le tpos.le
      _ = t^2:=by ring
      _ ≤ t^100:=pow_le_pow_right₀ t1 (by decide)
      _ ≤ h:=lo
  have jp:0<J:=by
    have jl:=(levels_bounds z1).1
    change _≤(J:ℝ) at jl
    exact_mod_cast (show (0:ℝ)<J by linarith only [jl,large])
  have vlim:=(small_loss large cp.le price yl yu dd big).trans tq
  obtain ⟨T,a,B,bd,mass,base⟩:=SelectedDuration.selected jp fp height (t1.trans tq) raw room wide ds rp (le_max_left 16 K) (ck.trans (le_max_right 16 K)) vlim
  have jc:0≤(J:ℝ):=Nat.cast_nonneg _
  have cc:c≤C:=by dsimp only [c];exact sub_le_self _ (by positivity)
  have q1:=t1.trans tq
  have input:0≤A:=pow_nonneg (zero_le_one.trans q1) 4
  have kl:0≤κ:=by
    have b1:1≤2+hot+n+A+K:=by linarith only [mul_pos hp (zero_lt_one.trans_le uone),np,input,kp',show hot=h*boost z y from rfl]
    have one:1≤P:=one_le_pow₀ b1
    dsimp only [κ];linarith only [Real.log_nonneg one]
  have af:128*(1+c)*A≤(2:ℝ)^J:=by
    apply le_trans _ wide.le
    have step1:128*(1+c)*A≤256*C*h:=by
      have pr:128*(1+c)≤256*C:=by linarith only [cc,c1]
      exact mul_le_mul pr ah input (by positivity)
    have s:256*C*h≤131072*h*C:=by nlinarith only [mul_nonneg cp.le hp.le]
    have normal:=mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=d) (by norm_num : (1:ℝ)≤2)) (show 0≤131072*h*C by positivity)
    exact step1.trans (s.trans (by simpa only [one_mul] using normal))
  refine ⟨cone,cc,one_le_pow₀ q1,af,kl,T,a,B,bd,mass,base.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (LogisticRenewal.Simultaneous.total_cost (d:=d) z1 ((one_le_pow₀ z1).trans yl) cp.le price (levels_bounds z1).2) (Nat.cast_nonneg _)) (by positivity)

end LongTails.Proofs.SeparableLogisticIsotonic.CentralSelected

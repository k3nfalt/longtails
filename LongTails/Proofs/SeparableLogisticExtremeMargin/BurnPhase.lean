import LongTails.Proofs.SeparableLogisticExtremeMargin.BurnPopulation
import LongTails.Proofs.SeparableLogisticExtremeMargin.BurnSeedPhysical

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

abbrev Read := (Bool→Bool→ℝ)×(Bool→Bool→ℝ)
noncomputable def reads (p : I→ℝ) (y : I→E) (A : ℝ) (S D : Bool→ℝ) (z : E) : Read :=
  (fun j => occ p y A (S j) z,fun j b => Real.sigmoid (biasTemp (D j) (S j) 4 b))
noncomputable def mode (j b : Bool) := if j then b else true
noncomputable def proxy (j : Bool→Bool) : Read := (fun a b => ideal (mode (j a) b),fun a b => ideal (mode (j a) b))
def close (x y : Read) (e : ℝ) := ∀ j b,|x.1 j b-y.1 j b|≤e ∧ |x.2 j b-y.2 j b|≤e

noncomputable def N (μ : ℝ) (G : Bool→Bool→ℝ) := (μ/2)*(∑ j : Bool,∑ b : Bool,G j b)
noncomputable def F (μ ν : ℝ) (R : Read) (j : Bool) :=
  (μ/512)*(R.1 j true-R.1 j false)+(ν/32)*(R.2 j true-R.2 j false)
noncomputable def B (μ ν : ℝ) := μ/512+ν/32

lemma near_ideal (p : I→ℝ) (y : I→E) (A : ℝ) (S D : Bool→ℝ) (z : E) (j : Bool→Bool) (Q : ℝ)
    (hp : ∀ i,0≤p i) (pn : ∑ i,p i=1)
    (ac : ∀ a b i,orient (mode (j a) b) (biasTemp A (S a) 64 b-⟪z,y i⟫)≤ -Q)
    (gate : ∀ a b,orient (mode (j a) b) (biasTemp (D a) (S a) 4 b)≤ -Q) :
    close (reads p y A S D z) (proxy j) (Real.exp (-Q)) := by
  intro a b
  constructor
  · change |occ p y A (S a) z b-ideal (mode (j a) b)|≤_
    have e : occ p y A (S a) z b-ideal (mode (j a) b)=
        ∑ i,p i*(Real.sigmoid (biasTemp A (S a) 64 b-⟪z,y i⟫)-ideal (mode (j a) b)) := by
      simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,pn,one_mul];rfl
    rw [e]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ i,p i*Real.exp (-Q) := Finset.sum_le_sum fun i _ => by
           rw [abs_mul,abs_of_nonneg (hp i)];exact mul_le_mul_of_nonneg_left (orient_risk _ (ac a b i)) (hp i)
         _ = _ := by rw [←Finset.sum_mul,pn,one_mul]
  · exact orient_risk _ (gate a b)

lemma compare (p : I→ℝ) (y : I→E) (A A' : ℝ) (S S' D D' : Bool→ℝ) (z z' : E) (j : Bool→Bool) (Q K : ℝ)
    (hp : ∀ i,0≤p i) (pn : ∑ i,p i=1) (unit : ∀ i,‖y i‖≤1)
    (ac : ∀ a b i,orient (mode (j a) b) (biasTemp A (S a) 64 b-⟪z,y i⟫)≤ -Q)
    (gate : ∀ a b,orient (mode (j a) b) (biasTemp (D a) (S a) 4 b)≤ -Q)
    (ac' : ∀ a b i,orient (mode (j a) b) (biasTemp A' (S' a) 64 b-⟪z',y i⟫)≤ -Q)
    (gate' : ∀ a b,orient (mode (j a) b) (biasTemp (D' a) (S' a) 4 b)≤ -Q)
    (mean : |A-A'|≤K) (sums : ∀ i,|S i-S' i|≤K) (axes : ∀ i,|D i-D' i|≤K) (cen : ‖z-z'‖≤K) :
    close (reads p y A S D z) (reads p y A' S' D' z') (3*Real.exp (-Q)*K) := by
  intro a b
  have kn := (abs_nonneg (A-A')).trans mean
  have damp := (Real.exp_pos (-Q)).le
  constructor
  · change |occ p y A (S a) z b-occ p y A' (S' a) z' b|≤_
    unfold occ;rw [←Finset.sum_sub_distrib];simp_rw [←mul_sub]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ i,p i*(3*Real.exp (-Q)*K) := Finset.sum_le_sum fun i _ => by
           rw [abs_mul,abs_of_nonneg (hp i)]
           apply mul_le_mul_of_nonneg_left _ (hp i)
           apply (orient_secant _ (ac a b i) (ac' a b i)).trans
           have raw : |(biasTemp A (S a) 64 b-⟪z,y i⟫)-(biasTemp A' (S' a) 64 b-⟪z',y i⟫)|≤3*K := by
             rw [show (biasTemp A (S a) 64 b-⟪z,y i⟫)-(biasTemp A' (S' a) 64 b-⟪z',y i⟫)=
               (biasTemp A (S a) 64 b-biasTemp A' (S' a) 64 b)-⟪z-z',y i⟫ by rw [inner_sub_left];ring]
             have u := (abs_real_inner_le_norm (z-z') (y i)).trans (mul_le_of_le_one_right (norm_nonneg _) (unit i))
             exact (abs_sub ..).trans (by linarith only [bias_lip (show (1:ℝ)≤64 by norm_num) mean (sums a) b,u,cen])
           nlinarith only [mul_le_mul_of_nonneg_left raw damp]
         _ = _ := by rw [←Finset.sum_mul,pn,one_mul]
  · apply (orient_secant _ (gate a b) (gate' a b)).trans
    nlinarith only [mul_le_mul_of_nonneg_left (bias_lip (show (1:ℝ)≤4 by norm_num) (axes a) (sums a) b) damp,mul_nonneg damp kn]

lemma controls {R R' : Read} {μ ν e : ℝ} (cap : close R R' e)
    (hμ : μ∈Set.Icc (0:ℝ) 1) (hν : ν∈Set.Icc (0:ℝ) 1) :
    |N μ R.1-N μ R'.1|≤2*e ∧ |N ν R.2-N ν R'.2|≤2*e ∧ ∀ j,|F μ ν R j-F μ ν R' j|≤e := by
  have en := (abs_nonneg _).trans (cap true true).1
  have pop (a : ℝ) (X Y : Bool→Bool→ℝ) (ha : a∈Set.Icc (0:ℝ) 1) (d : ∀ j b,|X j b-Y j b|≤e) :
      |N a X-N a Y|≤2*e := by
    rw [N,N,←mul_sub,abs_mul,abs_of_nonneg (by linarith only [ha.1] : 0≤a/2)]
    have sij j := sum_pair (d j)
    have total := sum_pair sij
    exact (mul_le_mul (show a/2≤1/2 by linarith only [ha.2]) total (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  refine ⟨pop μ _ _ hμ (fun j b => (cap j b).1),pop ν _ _ hν (fun j b => (cap j b).2),fun j => ?_⟩
  let v := (R.1 j true-R'.1 j true)-(R.1 j false-R'.1 j false)
  let w := (R.2 j true-R'.2 j true)-(R.2 j false-R'.2 j false)
  have d : |v|≤2*e := (abs_sub ..).trans (by linarith only [(cap j true).1,(cap j false).1])
  have f : |w|≤2*e := (abs_sub ..).trans (by linarith only [(cap j true).2,(cap j false).2])
  rw [show F μ ν R j-F μ ν R' j=(μ/512)*v+(ν/32)*w by unfold F v w;ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith only [hμ.1] : 0≤μ/512),abs_of_nonneg (by linarith only [hν.1] : 0≤ν/32)]
  nlinarith only [mul_le_mul (show μ/512≤1/512 by linarith only [hμ.2]) d (abs_nonneg _) (by norm_num),
    mul_le_mul (show ν/32≤1/32 by linarith only [hν.2]) f (abs_nonneg _) (by norm_num),en]

lemma rates (μ ν : ℝ) (j : Bool→Bool) : (∀ i,F μ ν (proxy j) i=if j i then -(B μ ν) else 0) ∧
    N μ (proxy j).1=(μ/2)*((if j true then 1 else 0)+(if j false then 1 else 0)) ∧
    N ν (proxy j).2=(ν/2)*((if j true then 1 else 0)+(if j false then 1 else 0)) := by
  constructor
  · intro i
    cases H : j i <;> simp [F,proxy,ideal,mode,B,H]
    ring
  · cases h : j true <;> cases hj : j false <;> simp [N,proxy,ideal,mode,h,hj]

end LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField
open LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.Seed

noncomputable def biasKick (p : BurnEnv) (R : Read) (μ ν : ℝ) (S : BurnSignal p)
    (live : Bool) (j b : Bool) (t : ℕ) :=
  p.h*(F μ ν R j+(if live then B μ ν else 0))+p.h*p.ν*S.v (j,b)*massNow S t/2

lemma unroll (p : BurnEnv) (R : Read) (μ ν : ℝ) (S : BurnSignal p) (j b : Bool) (t : ℕ) (hot : Bool) (P hq val : ℝ) :
    val+p.h*(P*hq-(if hot then B μ ν else 0))+biasKick p R μ ν S hot j b t =
      val+p.h*(P*hq+F μ ν R j)+(S.v (j,b)/2)*(p.h*p.ν*massNow S t) := by unfold biasKick;ring

lemma kick_small (p : BurnEnv) (R : Read) (μ ν : ℝ) (S : BurnSignal p) (live : Bool→Bool) (j b : Bool) (t : ℕ)
    (near : close R (proxy live) (1/p.h^1000)) (tc : (t:ℝ)*p.g^2≤2*p.h)
    (hμ : μ∈Set.Icc (0:ℝ) 1) (hν : ν∈Set.Icc (0:ℝ) 1) :
    |biasKick p R μ ν S (live j) j b t|≤1/4 := by
  have hp : 0<p.h := by linarith only [p.hp]
  have hp1 : 1≤p.h := by linarith only [p.hp]
  have raw := (controls near hμ hν).2.2 j
  rw [(rates μ ν live).1 j] at raw
  have hf : |F μ ν R j+(if live j then B μ ν else 0)|≤1/p.h^1000 := by
    cases H : live j <;> simpa only [H,Bool.false_eq_true,ite_true,ite_false,sub_neg_eq_add,sub_zero,add_zero] using raw
  have hv := S.vcap (j,b)
  have q := (S.absolute t tc).2.2
  have qp : 0≤massNow S t := Real.sigmoid_nonneg _
  have n₀ : 0≤p.ν := by linarith only [p.νbox.1]
  have hν1 : p.h*p.ν≤p.h := by simpa only [mul_one] using mul_le_mul_of_nonneg_left p.νbox.2 hp.le
  have qsmall := mul_le_mul_of_nonneg_left q hp.le
  have one (m : ℕ) (hm : 2≤m) : p.h*(1/p.h^m)≤1/32 := by
    have b := pow_le_pow_right₀ hp1 hm
    calc _ ≤ p.h*(1/p.h^2) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sq_pos_of_pos hp) b) hp.le
         _ ≤ _ := by rw [pow_two];field_simp;linarith only [p.hp]
  unfold biasKick
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos hp,abs_div,abs_mul,abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg n₀,abs_of_nonneg qp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have f₀ := mul_le_mul_of_nonneg_left hf hp.le
  have a₀ := mul_le_mul hν1 hv (abs_nonneg _) hp.le
  have a₁ := mul_le_mul a₀ q qp (by positivity : 0≤p.h*(1/6))
  nlinarith only [f₀,a₁,one 1000 (by norm_num),one 4096 (by norm_num)]

lemma kick_lip (p : BurnEnv) (R R' : Read) (μ ν : ℝ) (S S' : BurnSignal p) (live j b : Bool) (t : ℕ) {K : ℝ}
    (near : close R R' (K/p.h^300)) (tc : (t:ℝ)*p.g^2≤2*p.h) (kn : 0≤K)
    (raw : |massNow S t-massNow S' t|≤K/p.h^3900)
    (shape : |S.v (j,b)-S'.v (j,b)|≤K) (hμ : μ∈Set.Icc (0:ℝ) 1) (hν : ν∈Set.Icc (0:ℝ) 1) :
    |biasKick p R μ ν S live j b t-biasKick p R' μ ν S' live j b t|≤K/p.h^290 := by
  have hh : 0<p.h := by linarith only [p.hp]
  have h1 : 1≤p.h := by linarith only [p.hp]
  have c := (controls near hμ hν).2.2 j
  have r := (S'.absolute t tc).2.2
  have z : 0≤massNow S' t := Real.sigmoid_nonneg _
  let vv := S.v (j,b)
  let vv' := S'.v (j,b)
  let q := massNow S t
  let q' := massNow S' t
  have e : vv*q-vv'*q'=vv*(q-q')+(vv-vv')*q' := by ring
  have vq : |vv*q-vv'*q'|≤2*K/p.h^300 := by
    rw [e];apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg z]
    have low : K/p.h^3900≤K/p.h^300 := div_le_div_of_nonneg_left kn (pow_pos hh _) (pow_le_pow_right₀ h1 (by norm_num))
    have low' : 1/p.h^4096≤1/p.h^300 := one_div_le_one_div_of_le (pow_pos hh _) (pow_le_pow_right₀ h1 (by norm_num))
    have u := mul_le_mul (show |vv|≤1 by linarith only [S.vcap (j,b)]) (raw.trans low) (abs_nonneg _) (by norm_num)
    have v := mul_le_mul shape (r.trans low') z kn
    change |vv-vv'| *q'≤_ at v
    rw [show 2*K/p.h^300=2*(K/p.h^300) by ring,show K/p.h^300=K*(1/p.h^300) by ring] at *
    linarith only [u,v]
  have id : biasKick p R μ ν S live j b t-biasKick p R' μ ν S' live j b t=
      p.h*(F μ ν R j-F μ ν R' j)+(p.h*p.ν/2)*(vv*q-vv'*q') := by unfold biasKick vv vv' q q';ring
  rw [id];apply (abs_add_le ..).trans
  have pos : 0≤p.h*p.ν/2 := by have := p.νbox.1;positivity
  rw [abs_mul,abs_of_pos hh,abs_mul,abs_of_nonneg pos]
  have n := mul_le_mul_of_nonneg_left p.νbox.2 hh.le
  have v := mul_le_mul (show p.h*p.ν/2≤p.h by linarith only [n,hh]) vq (abs_nonneg _) hh.le
  have bound : p.h*(K/p.h^300)+p.h*(2*K/p.h^300)≤K/p.h^290 := by
    rw [show p.h^300=p.h^290*p.h*p.h^9 by ring];field_simp
    have a := pow_le_pow_right₀ h1 (show 1≤9 by norm_num)
    rw [pow_one] at a
    nlinarith only [mul_le_mul_of_nonneg_right (p.hp.trans a) kn,kn]
  exact (add_le_add (mul_le_mul_of_nonneg_left c hh.le) v).trans bound

lemma integral_bounds {μ ν ell : ℝ} (R : Read) (live : Bool→Bool)
    (hμ : μ∈Set.Icc (1/128:ℝ) (5/32)) (hν : ν∈Set.Icc (1/64:ℝ) (1/32))
    (hl : ell∈Set.Icc (2:ℝ) 4) (near : close R (proxy live) (1/8192)) (present : live true=true) :
    N μ R.1+ell*N ν R.2∈Set.Icc (1/128:ℝ) 1 ∧ ∀ j,live j=true → -2048*F μ ν R j∈Set.Icc (1/2:ℝ) 5 := by
  obtain ⟨c,g,f⟩ := controls near ⟨by linarith only [hμ.1],by linarith only [hμ.2]⟩ ⟨by linarith only [hν.1],by linarith only [hν.2]⟩
  obtain ⟨f',c',g'⟩ := rates μ ν live
  simp only [c',present,ite_true] at c;simp only [g',present,ite_true] at g
  let K : ℝ := (1+(if live false then 1 else 0))/2
  have hk : K∈Set.Icc (1/2:ℝ) 1 := by dsimp only [K];split <;> norm_num
  have hce : |N μ R.1-μ*K|≤1/4096 := by convert c using 2 <;> first | rfl | ring
  have hge : |N ν R.2-ν*K|≤1/4096 := by convert g using 2 <;> first | rfl | ring
  refine ⟨gate_drift hμ hν hl hce hge hk,fun j hj => ?_⟩
  have q := f j
  simp only [f' j,hj,ite_true,sub_neg_eq_add,B] at q
  obtain ⟨lo,hi⟩ := abs_le.mp q
  constructor <;> linarith only [lo,hi,hμ.1,hμ.2,hν.1,hν.2]

end LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField
open LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

structure Phase (P Q : ℝ) (live : Bool→Bool) where
  A : ℝ
  S : Bool→ℝ
  D : Bool→ℝ
  size : |A|≤P/256
  gate : ∀ j,|D j|≤P/16
  hot : ∀ j,live j=true → |S j-P|≤P/32
  closed : ∀ j,live j=false → |S j|≤2 ∧ Q+2≤A ∧ Q+1≤D j

omit [Fintype I] in
lemma separated {P Q : ℝ} {live : Bool→Bool} (m : Phase P Q live) (y : I→E) (z : E) (hp : 256≤P)
    (hQ : Q≤P/256) (hz : ‖z‖≤1) (unit : ∀ i,‖y i‖≤1) :
    (∀ a b i,orient (mode (live a) b) (biasTemp m.A (m.S a) 64 b-⟪z,y i⟫)≤ -Q) ∧
    (∀ a b,orient (mode (live a) b) (biasTemp (m.D a) (m.S a) 4 b)≤ -Q) := by
  have cen (i) : |⟪z,y i⟫|≤1 := (abs_real_inner_le_norm ..).trans ((mul_le_mul hz (unit i) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  constructor
  · intro a b i
    cases s : live a
    · obtain ⟨S,A,_⟩ := m.closed a s
      cases b <;> simp only [mode,orient,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip,biasTemp,ite_true,ite_false,Bool.false_eq_true,one_mul,neg_one_mul] <;>
        linarith only [A,(abs_le.mp S).1,(abs_le.mp S).2,(abs_le.mp (cen i)).1]
    · simpa only [s,mode,ite_true] using (bulk_orient hp m.size (m.hot a s) (cen i) b).trans (neg_le_neg hQ)
  · intro a b
    cases s : live a
    · obtain ⟨S,_,D⟩ := m.closed a s
      cases b <;> simp only [mode,orient,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip,biasTemp,ite_true,ite_false,Bool.false_eq_true,one_mul,neg_one_mul] <;>
        linarith only [D,(abs_le.mp S).1,(abs_le.mp S).2]
    · have d := abs_le.mp (m.gate a)
      have sh := abs_le.mp (m.hot a s)
      cases b <;> simp only [mode,orient,LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip,biasTemp,ite_true,ite_false,Bool.false_eq_true,one_mul,neg_one_mul,neg_sub] <;>
        linarith only [hQ,d.1,d.2,sh.1,sh.2,hp]

lemma readings {P Q : ℝ} {live : Bool→Bool} (m : Phase P Q live) (p : I→ℝ) (y : I→E) (z : E) (hp : 256≤P)
    (hQ : Q≤P/256) (hz : ‖z‖≤1) (unit : ∀ i,‖y i‖≤1) (p₀ : ∀ i,0≤p i) (pn : ∑ i,p i=1) :
    close (reads p y m.A m.S m.D z) (proxy live) (Real.exp (-Q)) := by
  obtain ⟨a,b⟩ := separated m y z hp hQ hz unit
  exact near_ideal p y m.A m.S m.D z live Q p₀ pn a b

lemma readings_lip {P Q K : ℝ} {live : Bool→Bool} (m n : Phase P Q live) (p : I→ℝ) (y : I→E) (z w : E)
    (hp : 256≤P) (hQ : Q≤P/256) (hz : ‖z‖≤1) (hw : ‖w‖≤1) (unit : ∀ i,‖y i‖≤1) (p₀ : ∀ i,0≤p i) (pn : ∑ i,p i=1)
    (mean : |m.A-n.A|≤K) (sums : ∀ j,|m.S j-n.S j|≤K) (axes : ∀ j,|m.D j-n.D j|≤K) (cen : ‖z-w‖≤K) :
    close (reads p y m.A m.S m.D z) (reads p y n.A n.S n.D w) (3*Real.exp (-Q)*K) := by
  obtain ⟨a,b⟩ := separated m y z hp hQ hz unit
  obtain ⟨c,d⟩ := separated n y w hp hQ hw unit
  exact compare p y m.A n.A m.S n.S m.D n.D z w live Q K p₀ pn unit a b c d mean sums axes cen

noncomputable def gateBase (l ρ A : ℝ) (v z : E) (j : Bool) := l*A+LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip j*⟪v,z⟫/ρ

lemma gate_base (l ρ A : ℝ) (v z : E) {P : ℝ} (hl : l∈Set.Icc (2:ℝ) 4) (hρ : 1/2≤ρ)
    (hz : ‖z‖≤1) (hv : ‖v‖≤1) (hp : 256≤P) (ma : |A|≤P/256) (j : Bool) :
    |gateBase l ρ A v z j|≤P/16 ∧ (0≤A → 2*A-2≤gateBase l ρ A v z j) := by
  have co := (abs_real_inner_le_norm v z).trans ((mul_le_mul hv hz (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have di : |LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip j*⟪v,z⟫/ρ|≤2 := by
    rw [abs_div,abs_mul,show |LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip j|=1 by cases j <;> norm_num [LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip],one_mul,abs_of_pos (by linarith only [hρ] : 0<ρ),div_le_iff₀ (by linarith only [hρ])]
    linarith only [co,hρ]
  unfold gateBase
  constructor
  · apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (by linarith only [hl.1])]
    nlinarith only [mul_le_mul hl.2 ma (abs_nonneg _) (by norm_num),di,hp]
  · intro a;linarith only [mul_le_mul_of_nonneg_right hl.1 a,(abs_le.mp di).1]

lemma gate_base_lip {l l' ρ A A' h K : ℝ} (v v' z z' : E) (lbox : |l|≤4) (hρ : 1/2≤ρ)
    (hm : |A'|≤h) (vt : ‖v‖≤1) (zt : ‖z'‖≤1) (dv : ‖v-v'‖≤K) (dz : ‖z-z'‖≤K)
    (dA : |A-A'|≤K) (dl : |l-l'|≤K) (j : Bool) : |gateBase l ρ A v z j-gateBase l' ρ A' v' z' j|≤(8+h)*K := by
  have kn := (norm_nonneg _).trans dv
  have h0 := (abs_nonneg _).trans hm
  have v₀ := (abs_real_inner_le_norm v (z-z')).trans ((mul_le_mul_of_nonneg_right vt (norm_nonneg _)).trans (by simpa only [one_mul] using dz))
  have v₁ := (abs_real_inner_le_norm (v-v') z').trans ((mul_le_of_le_one_right (norm_nonneg _) zt).trans dv)
  have co : |⟪v,z⟫-⟪v',z'⟫|≤2*K := by
    rw [show ⟪v,z⟫-⟪v',z'⟫=⟪v,z-z'⟫+⟪v-v',z'⟫ by rw [inner_sub_right,inner_sub_left];ring]
    exact (abs_add_le ..).trans (by linarith only [v₀,v₁])
  have tilt : |LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip j*(⟪v,z⟫-⟪v',z'⟫)/ρ|≤4*K := by
    rw [abs_div,abs_mul,show |LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip j|=1 by cases j <;> norm_num [LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip],one_mul,abs_of_pos (by linarith only [hρ] : 0<ρ),div_le_iff₀ (by linarith only [hρ])]
    nlinarith only [co,mul_le_mul_of_nonneg_right hρ kn]
  rw [show gateBase l ρ A v z j-gateBase l' ρ A' v' z' j=l*(A-A')+(l-l')*A'+LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk.flip j*(⟪v,z⟫-⟪v',z'⟫)/ρ by unfold gateBase;ring]
  apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))).trans
  rw [abs_mul,abs_mul]
  nlinarith only [mul_le_mul lbox dA (abs_nonneg _) (by norm_num),mul_le_mul dl hm (abs_nonneg _) kn,tilt]

end LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField

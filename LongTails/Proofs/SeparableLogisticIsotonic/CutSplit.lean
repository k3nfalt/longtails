import LongTails.Proofs.SeparableLogisticIsotonic.CutRuler
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodSelectedSource

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutSplit

open LogisticRenewal.Isotonic LogisticRenewal.Thermal LogisticRenewal.Motif
open LogisticRenewal.Motif.Segments LogisticRenewal.Period.Clock

lemma recover {p d:ℕ→ℝ} {n:ℕ} {A C m:ℝ} (mp:0<m) (ap:0<A)
    (s:∀i<n,m≤p i ∧ p i≤A*m) (rad:∀i<n,0≤d i ∧ d i≤1)
    (test:tests p (pulseEnergy p d) 0 n C) : n≤envelope A C+1 := by
  cases n with
  | zero=>omega
  | succ k=>
    have good:admissible A C k:=by
      refine ⟨fun i=>p i/m,fun i hi=>⟨(one_le_div mp).mpr (s i (by omega)).1,
        (div_le_iff₀ mp).mpr (s i (by omega)).2⟩,?_⟩
      intro t ht v vp vm
      have rel:=test t (by omega) (fun i=>v i/m) (fun i=>div_pos (vp i) mp) (fun i j ij=>div_le_div_of_nonneg_right (vm ij) mp.le)
      apply le_trans (Finset.sum_le_sum (g:=fun i=>value (p (0+i)) (pulseEnergy p d (0+i)) (v i/m)) ?_) rel
      intro i hi
      have ik:i<k+1:=(Finset.mem_range.mp hi).trans_le (by omega)
      obtain ⟨l,u⟩:=rad i ik
      have b:=pow_le_pow_left₀ l u 2
      have l':0≤(p i)^2*(v i/m)^2:=by positivity
      have f:=mul_le_mul_of_nonneg_right b l'
      simp only [Nat.zero_add,contact,pulseEnergy,value]
      have id:p i/m*v i = p i*(v i/m):=by ring
      rw [id];nlinarith only [f]
    exact Nat.succ_le_succ (maximum ap k good)

lemma components {a:ℕ→ℝ} {T J:ℕ} {A b c Q:ℝ} (B:Choice a T J A b c Q) (c1:1≤c)
    (b1:1≤b) (ba:b≤A) (bd:∀i<T,1≤a i ∧ a i≤A) :
    let out:=envelope (64*c*A/b) (B.P+5)
    let inner:=envelope (6*c*b) (c-B.P+4)
    Fintype.card (Active B.G.outerPick)≤out+1 ∧ B.fine.N+1 ≤ inner+1 := by
  intro out inner
  have bp:=zero_lt_one.trans_le b1
  have cp:=zero_lt_one.trans_le c1
  have ap:=bp.trans_le ba
  have nn i hi:0≤a i ∧ a i≤A:=⟨zero_le_one.trans (bd i hi).1,(bd i hi).2⟩
  have mn:0≤4*B.F:=by have :=B.fp;linarith
  have low i (hi:i<B.G.N) : b≤B.G.p i:=by
    have cell:=B.G.cell bp ba mn nn _ (B.G.inside hi)
    have one:=cell.2.2.1
    have sq:=cell.2.2.2.2.2.2.1
    have pos:=cell.1
    rw [le_div_iff₀ (by positivity)] at one
    rw [Groups.p,ite_eq_left hi]
    by_contra! bad
    nlinarith only [one,sq,mul_pos pos (sub_pos.mpr bad),mul_pos pos bp]
  have quant:=B.G.pulses bp ba mn nn
  have hi i (il:i<B.G.N) : B.G.p i≤64*c*A:=by
    apply le_trans _ B.doses
    exact Finset.single_le_sum (fun j _=>(quant j).1.le) (Finset.mem_range.mpr il)
  have outer:=recover (p:=B.G.p) (d:=B.G.d) (m:=b) bp (show 0<64*c*A/b by positivity)
    (fun i il=>⟨low i il,by simpa only [div_mul_cancel₀ _ bp.ne'] using hi i il⟩)
    (fun i _=>⟨(by linarith only [(quant i).2.1]),(quant i).2.2⟩) B.fees
  have cardinal:Fintype.card (Active B.G.outerPick)≤B.G.N:=by
    simpa only [Fintype.card_fin] using (Fintype.card_subtype_le (fun i:Fin B.G.N=>B.G.outerPick i=true))
  refine ⟨cardinal.trans outer,?_⟩
  apply recover (m:=1/2) (p:=B.fine.f) (d:=fun _=>1) (by norm_num) (show 0<6*c*b by positivity) _ (by intros;norm_num) B.fine.fee
  intro i _;refine ⟨B.fine.low i,(B.fine.high i).trans ?_⟩
  rw [B.fineCap];apply max_le
  · nlinarith only [mul_le_mul_of_nonneg_right c1 bp.le,bp.le]
  · linarith only [B.smallF]

lemma split {A b c:ℝ} {J:ℕ} (b1:1≤b) (ba:b≤A) (c1:1≤c) (area:max A (c*b)<(2:ℝ)^(J+1)) :
    ∃P:ℝ, 0≤P ∧ P≤c ∧
    (envelope A c:ℝ)≤2*((⌈c⌉₊:ℝ)+1)*((J:ℝ)+2)^2*((envelope (64*c*A/b) (P+5):ℝ)+1)*
      ((envelope (6*c*b) (c-P+4):ℝ)+1)+c*A/b+c*b+Real.sqrt ((c*A/b)*(c*A)) := by
  let T:=envelope A c
  let Q:=max 16 c
  have cn:=zero_le_one.trans c1
  obtain ⟨a,bd,fee⟩:=Balance.extremum (A:=A) cn
  by_cases short:(T:ℝ)≤c*A/b+c*b+Real.sqrt ((c*A/b)*(c*A))
  · refine ⟨0,le_rfl,cn,?_⟩
    exact short.trans (by linarith only [show 0≤2*((⌈c⌉₊:ℝ)+1)*((J:ℝ)+2)^2*((envelope (64*c*A/b) (0+5):ℝ)+1)*((envelope (6*c*b) (c-0+4):ℝ)+1) by positivity])
  have qp:16≤Q:=le_max_left ..
  have qc:c≤Q:=le_max_right ..
  have fcap:max b (3*(c*b))<Q^(J+1):=by
    have a:=area
    have source:3*max A (c*b)<3*(2:ℝ)^(J+1):=by linarith only [a]
    have d:3*(2:ℝ)^(J+1)≤Q^(J+1):=by
      rw [pow_succ,pow_succ]
      calc
        3*((2:ℝ)^J*2) = 2^J*6 := by ring
        _ ≤ Q^J*Q := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [qp]) _) (by linarith only [qp]) (by norm_num) (pow_nonneg (by linarith only [qp]) _)
    exact (max_le (by linarith only [ba,le_max_left A (c*b),b1]) (by linarith only [le_max_right A (c*b)])).trans_lt (source.trans_le d)
  obtain ⟨B⟩:=choosePlan b1 ba qp qc cn area fcap bd fee (lt_of_not_ge short)
  obtain ⟨outer,inner⟩:=components B c1 b1 ba bd
  refine ⟨B.P,B.paid.1,B.paid.2,?_⟩
  have du:=B.duration
  push_cast at du
  apply du.trans
  gcongr
  · exact_mod_cast outer
  · omega

end LongTails.Proofs.SeparableLogisticIsotonic.CutSplit

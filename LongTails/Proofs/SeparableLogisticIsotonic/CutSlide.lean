import LongTails.Proofs.SeparableLogisticIsotonic.CutRuler

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutSlide

open LogisticRenewal.Thermal

lemma telescope (f:ℕ→ℝ) (n d:ℕ) :
    ∑i∈Finset.range n,(f i-f (i+d))=∑i∈Finset.range d,(f i-f (i+n)) := by
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  have dn:=Finset.sum_range_add f d n
  have nd:=Finset.sum_range_add f n d
  rw [Nat.add_comm d n] at dn
  simp_rw [show (fun x=>f (d+x))=fun x=>f (x+d) by funext x;rw [Nat.add_comm d]] at dn
  simp_rw [show (fun x=>f (n+x))=fun x=>f (x+n) by funext x;rw [Nat.add_comm n]] at nd
  linarith only [dn,nd]

lemma rare {f:ℕ→ℝ} (mo:Antitone f) (n d:ℕ) (k:ℝ) :
    ((Finset.range n).filter (fun i=> k≤f i-f (i+d))).card*k ≤
      (d:ℝ)*(f 0-f (n+d)) := by
  classical
  let X:=(Finset.range n).filter (fun i=>k≤f i-f (i+d))
  have paid:=Finset.sum_le_sum (s:=X) (fun i hi=> (Finset.mem_filter.mp hi).2)
  change (∑i∈X,k)≤∑i∈X,(f i-f (i+d)) at paid
  have subs:X⊆Finset.range n:=Finset.filter_subset _ _
  have sub:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i=>f i-f (i+d)) subs
    (fun i _ _=>sub_nonneg.mpr (mo (Nat.le_add_right i d)))
  have total:=Finset.sum_le_sum (s:=Finset.range d) (f:=fun i=>f i-f (i+n)) (g:=fun _=>f 0-f (n+d)) (fun i hi=>by
    have lt:=Finset.mem_range.mp hi
    exact sub_le_sub (mo (Nat.zero_le i)) (mo (by omega)))
  change (X.card:ℝ)*k≤_
  have upto:= (paid.trans sub).trans ((telescope f n d).le.trans total)
  simpa [mul_sub] using upto

lemma price_mono {A C E:ℝ} (ap:0<A) (cn:0≤C) (ce:C≤E) : envelope A C≤envelope A E := by
  apply maximum ap
  obtain ⟨a,bd,fee⟩:=Balance.extremum (A:=A) cn
  exact ⟨a,bd,fun t ht v vn vm=>(fee t ht v vn vm).trans ce⟩

noncomputable def idx (n ε t C:ℝ) : ℕ := by
  classical
  let good (i:ℕ):=t≤((2:ℝ)^i*n)*ε*(envelope (131072*((2:ℝ)^i*n)) C:ℝ)
  exact if h:∃i,good i then Nat.find h else 0

lemma exists_idx {n ε t C:ℝ} (np:1≤n) (ep:0<ε) (_t1:1≤t) (cp:1≤C) :
    ∃i:ℕ,t≤((2:ℝ)^i*n)*ε*(envelope (131072*((2:ℝ)^i*n)) C:ℝ) := by
  let j:=⌈t/(n*ε)⌉₊
  have nz:=zero_lt_one.trans_le np
  have up:t/(n*ε)≤(j:ℝ):=Nat.le_ceil _
  have power:(j:ℝ)≤(2:ℝ)^j:=by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
  have pow1:1≤(2:ℝ)^j:=one_le_pow₀ (by norm_num)
  have p1:1≤(2:ℝ)^j*n:=one_le_mul_of_one_le_of_one_le pow1 np
  have b1:1≤(envelope (131072*((2:ℝ)^j*n)) C:ℝ):=Nat.one_le_cast.mpr (Balance.one (by linarith only [p1]) cp)
  refine ⟨j,?_⟩
  have pos:0≤(2:ℝ)^j*n*ε:=mul_nonneg (zero_le_one.trans p1) ep.le
  have small: t≤(2:ℝ)^j*(n*ε):=(div_le_iff₀ (mul_pos nz ep)).mp (up.trans power)
  exact (small.trans_eq (mul_assoc ..).symm).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left b1 pos)

lemma idx_mono {n ε t C E:ℝ} (np:1≤n) (ep:0<ε) (t1:1≤t) (cp:1≤C) (ce:C≤E) :
    idx n ε t E ≤ idx n ε t C := by
  classical
  have hp:=exists_idx np ep t1 cp
  have hq:=exists_idx np ep t1 (cp.trans ce)
  have use:=Nat.find_spec hp
  have b:0<(2:ℝ)^(Nat.find hp)*n:=mul_pos (by positivity) (zero_lt_one.trans_le np)
  have grow:=price_mono (show 0<131072*((2:ℝ)^(Nat.find hp)*n) by positivity) (zero_le_one.trans cp) ce
  simp only [idx,dite_eq_left hp,dite_eq_left hq]
  exact Nat.find_min' hq (use.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr grow) (mul_pos b ep).le))

lemma crossing_rare {n ε target C:ℝ} (np:1≤n) (ep:0<ε) (t1:1≤target) (cp:1≤C)
    (N D:ℕ) (K:ℝ) :
    let f:=fun i:ℕ=>(idx n ε target (C+i):ℝ)
    ((Finset.range N).filter (fun i=> K≤f i-f (i+D))).card*K ≤
      (D:ℝ)*(f 0-f (N+D)) := by
  intro f
  apply rare
  intro i j h
  have cij:C+(i:ℝ)≤C+j:=add_le_add_right (Nat.cast_le.mpr h) _
  exact Nat.cast_le.mpr (idx_mono np ep t1 (by linarith only [cp,Nat.cast_nonneg i (α:=ℝ)]) cij)

end LongTails.Proofs.SeparableLogisticIsotonic.CutSlide

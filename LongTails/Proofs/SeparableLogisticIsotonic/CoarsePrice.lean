import LongTails.Proofs.SeparableLogisticIsotonic.CoarseGreedy
namespace LogisticRenewal.Motif
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal

def receipts (a : ℕ→ℝ) (s:ℕ) (U : ℝ) : Set ℝ :=
  {Q|∃u : ℕ→ℝ,(∀i,0<u i) ∧ Monotone u ∧ (∀i<s,u i≤U) ∧
    Q=∑i∈Finset.range s,contact (a i*u i)}

def past (a : ℕ→ℝ) (s:ℕ) (U : ℝ) := sSup (insert 0 (receipts a s U))

lemma receipts_bound {a : ℕ→ℝ} {s : ℕ} {c U : ℝ} (cn : 0≤c)
    (cert : ∀u:ℕ→ℝ,(∀i,0<u i)→Monotone u→∑i∈Finset.range s,contact (a i*u i)≤c) :
    ∀Q∈insert 0 (receipts a s U), Q≤c :=by
  rintro Q (rfl|h)
  · exact cn
  obtain ⟨u,up,um,_,rfl⟩:=h;exact cert _ up um

lemma past_cap {a : ℕ→ℝ} {s : ℕ} {c U : ℝ} (cn : 0≤c)
    (cert : ∀u:ℕ→ℝ,(∀i,0<u i)→Monotone u→∑i∈Finset.range s,contact (a i*u i)≤c) :
    0≤past a s U ∧ past a s U≤c:=by
  have ub:=receipts_bound (U:=U) cn cert
  exact ⟨le_csSup ⟨c,ub⟩ (Set.mem_insert 0 _),csSup_le (Set.insert_nonempty ..) ub⟩

lemma past_fine {a : ℕ→ℝ} (s l : ℕ) (v : ℕ→ℝ) {c A b : ℝ} (bp : 0<b) (bA : b≤A)
    (old : ∀i<s,0≤a i ∧ a i≤A) (localSize : ∀i<l,0≤a (s+i) ∧ a (s+i)≤b) (vm : Monotone v)
    (good : ∀w : ℕ→ℝ,(∀i,0<w i) → Monotone w →
      ∑i∈Finset.range (s+l),contact (a i*w i) ≤c) :
    (∑j∈Finset.range l,contact (a (s+j)*v j))≤c-past a s (1/b):=by
  let F:=∑j∈Finset.range l,contact (a (s+j)*v j)
  have use (u:ℕ→ℝ) (up:∀i,0<u i) (um:Monotone u) (uc:∀i<s,u i≤1/b):
      (∑i∈Finset.range s,contact (a i*u i))+F≤c:=by
    let w i:=max (1/b) (v i)
    have all:=piece a s l u w bp localSize um up uc (monotone_const.max vm)
      (fun _=>(one_div_pos.mpr bp).trans_le (le_max_left ..)) good
    apply le_trans _ all;apply add_le_add_right
    apply Finset.sum_le_sum;intro j hj
    exact improve (localSize j (Finset.mem_range.mp hj)).1 bp (localSize j (Finset.mem_range.mp hj)).2
  have ap:=bp.trans_le bA
  have pos : 0≤∑i∈Finset.range s,contact (a i*(1/A)):=by
    apply Finset.sum_nonneg;intro i hi;obtain ⟨ai,cap⟩:=old i (Finset.mem_range.mp hi)
    have lo:=mul_nonneg ai (one_div_nonneg.mpr ap.le)
    have top : a i*(1/A)≤1:=by rw [←div_eq_mul_one_div];exact (div_le_one ap).mpr cap
    unfold contact;nlinarith only [mul_nonneg lo (sub_nonneg.mpr top),lo]
  have tmp:=use (fun _=>1/A) (fun _=>one_div_pos.mpr ap) monotone_const (fun _ _=>one_div_le_one_div_of_le bp bA)
  have bound : past a s (1/b)≤c-F:=by
    apply csSup_le (Set.insert_nonempty ..)
    rintro Q (rfl|h)
    · linarith only [pos,tmp]
    obtain ⟨u,up,um,uc,rfl⟩:=h;linarith only [use _ up um uc]
  linarith only [bound]

def value (p e u : ℝ) := 2*p*u-e*u^2

lemma clamp {p e U u : ℝ} (en : 0≤e) (cap : p≤e*U) : value p e u ≤ value p e (min U u):=by
  by_cases h:U≤u
  · rw [min_eq_left h];unfold value
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤e*(u+U)-2*p by nlinarith only [cap,mul_le_mul_of_nonneg_left h en])]
  rw [min_eq_right (le_of_not_ge h)]

lemma block {p e : ℝ} (n:ℕ) (hn:0<n) (v:ℕ→ℝ) (en:0≤e):
    ∑i∈Finset.range n,value p e (v i)≤n*value p e (mean v n):=by
  let w:=mean v n
  have id : w*(n:ℝ)=∑i∈Finset.range n,v i:=div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
  have sq : 0≤∑i∈Finset.range n, (v i-w)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have expand i : (v i-w)^2=(v i)^2-2*w*v i+w^2:=by ring
  simp_rw [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at sq
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sq
  rw [←id] at sq;dsimp only [value]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←id]
  change 2*p*(w*n)-e*(∑i∈Finset.range n,v i^2)≤n*(2*p*w-e*w^2)
  nlinarith only [mul_nonneg en sq]

lemma coarse_cell (a : ℕ→ℝ) (s k m : ℕ) (v : ℕ→ℝ) {p e : ℝ} (mp:0<m) (en:0≤e)
    (linear : m*p=64*total a s k)
    (quadratic : 64^2*(∑j∈Finset.range k,(a (s+j))^2)≤m*e) :
    ∑i∈Finset.range m,value p e (v i) ≤
       ∑j∈Finset.range k,contact (a (s+j)*(64*mean v m)):=by
  apply (block m mp v en).trans
  let z:=mean v m
  have expand j : contact (a (s+j)*(64*z))=128*z*a (s+j)-(64*z)^2*(a (s+j))^2:=by unfold contact;ring
  change m*value p e z≤∑j∈Finset.range k,contact (a (s+j)*(64*z))
  simp_rw [expand,Finset.sum_sub_distrib,←Finset.mul_sum]
  unfold total at linear;unfold value
  nlinarith only [mul_le_mul_of_nonneg_right quadratic (sq_nonneg z),congrArg (fun q:ℝ=>q*(2*z)) linear]
end
end LogisticRenewal.Motif

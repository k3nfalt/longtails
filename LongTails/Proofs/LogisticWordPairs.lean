import LongTails.Proofs.LogisticWordPath

namespace LongTails.Proofs.LogisticWord
noncomputable section

variable {d : ℕ} {b ρ δ M B : ℝ}

def partner (i : Fin (2*d)) : Fin (2*d) :=
  ⟨if i.val%2=0 then i.val+1 else i.val-1,by split <;> omega⟩

lemma partner_spec (i : Fin (2*d)) :
    partner i ≠ i ∧ (partner i).val/2=i.val/2 ∧ partner (partner i)=i := by
  have e (j : Fin (2*d)) : (partner j).val = if j.val%2=0 then j.val+1 else j.val-1 := rfl
  simp only [ne_eq,Fin.ext_iff,e]
  split_ifs <;> omega

structure PairEdges (F : Frame (2*d) ρ) (b : ℝ) : Prop where
  mate : ∀ i, 1-5*b ≤ F.K i (partner i)
  next : ∀ i j, i.val/2+1=j.val/2 → b ≤ F.K i j

lemma paired (rp : 0 < ρ) (rb : ρ ≤ b) (bu : b ≤ 1/100) (d : ℕ) :
    ∃ F : Frame (2*d) ρ, PairEdges F b := by
  let adj (a c : ℕ) := a+1=c ∨ c+1=a
  let : DecidableRel adj := fun a c => by unfold adj; infer_instance
  let T (i : Fin (2*d)) := Finset.univ.filter (fun j : Fin (2*d) => adj (i.val/2) (j.val/2))
  let w (i : Fin (2*d)) := 1-ρ-(T i).card*b
  have bp := rp.trans_le rb
  have high (i) : 1-5*b ≤ w i := by
    have card : (T i).card ≤ 4 := by
      let code (j : Fin (2*d)) : Fin 4 := ⟨j.val%2 + if j.val/2 < i.val/2 then 0 else 2,
        by split <;> omega⟩
      apply le_trans (Finset.card_le_card_of_injOn code
        (t:=Finset.univ) (fun j _ => Finset.mem_univ _) ?_) (by simp)
      intro j hj k hk e
      have h := (Finset.mem_filter.mp hj).2
      have l := (Finset.mem_filter.mp hk).2
      unfold adj at h l
      simp only [code,Fin.ext_iff] at e
      apply Fin.ext; split_ifs at e <;> omega
    unfold w
    nlinarith [show ((T i).card:ℝ) ≤ 4 by exact_mod_cast card]
  let K (i j : Fin (2*d)) := (if partner i=j then w i else 0) + (if j ∈ T i then b else 0)
  have sym (i j) : K i j = K j i := by
    have e : j ∈ T i ↔ i ∈ T j := by simp [T,adj,or_comm]
    have p : partner i = j ↔ partner j = i :=
      ⟨fun h => h ▸ (partner_spec i).2.2,fun h => h ▸ (partner_spec j).2.2⟩
    unfold K; simp only [e,p]
    split
    · rename_i h
      subst i; simp [w,T,(partner_spec j).2.1]
    · rfl
  have nn (i j) : 0 ≤ K i j := by
    have : 0 ≤ w i := by linarith [high i]
    unfold K; split_ifs <;> positivity
  have diag (i) : K i i = 0 := by simp [K,T,adj,(partner_spec i).1]
  have mass (i) : ∑ j,K i j = 1-ρ := by
    simp only [K,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    simp [w]
  refine ⟨⟨K,rp,nn,sym,diag,mass⟩,?_,?_⟩
  · intro i
    have e := high i
    simp only [K,ite_true]; split <;> linarith
  · intro i j h
    have hh : j ∈ T i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h⟩
    have : 0 ≤ w i := by linarith [high i]
    simp only [K,ite_eq_left hh]; split <;> linarith

variable {F : Frame (2*d) ρ}

def SetFor (F : Frame (2*d) ρ) (b δ M : ℝ) (i : Fin (2*d)) (f : Fin (2*d) → ℝ) :=
  (∀ j, 0 ≤ f j) ∧ (∑ j, f j) ≤ M ∧ ∀ j, j ≠ i → δ ≤ f j ∨ b ≤ F.K i j

def Back (F : Frame (2*d) ρ) (B δ M : ℝ) (i : Fin (2*d)) (f : Fin (2*d) → ℝ) (n : ℕ) :=
  ∃ y l, Walk F B δ M f y n ∧ Safe δ M l y ∧ l.val/2=i.val/2 ∧
    ∀ j, j.val/2 < i.val/2 → f j ≤ y j

def rounds (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 1+r*(1+rounds r k)

lemma rounds_size {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    r^k ≤ rounds r k ∧ 1+rounds r k ≤ (2*r)^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [rounds,pow_succ,pow_succ]
    by_cases e : k=0
    · subst k; simp [rounds]; omega
    obtain ⟨h,l⟩ := ih (by omega)
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_left l r,mul_le_mul_left hr (1+rounds r k)]


lemma set_next {i j : Fin (2*d)} {f : Fin (2*d) → ℝ}
    (s : Safe δ M i f) (e : b ≤ F.K j i) : SetFor F b δ M j f := by
  refine ⟨s.1,s.2.1,fun k _ => ?_⟩
  by_cases h : k=i
  · exact .inr (h.symm ▸ e)
  exact .inl (s.2.2 k h)

lemma retain {A a : ℝ} {t : ℕ} (bp : 0 < b) (bu : b ≤ 1/100)
    (rt : (t:ℝ)*b ≤ 1/20) (ap : 0 < A)
    (ad : 8*δ/b ≤ A) (h : A*(1+12*b*(t+1)) ≤ a) :
    A*(1+12*b*t) ≤ (a-δ)*(1-5*b) := by
  have e := (div_le_iff₀ bp).mp ad
  have k := mul_le_mul_of_nonneg_right
    (show 1+12*b*(t+1) ≤ 2 by linarith) (show 0 ≤ 5*b*A by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1-5*b),k,
    mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ 1-5*b),mul_nonneg bp.le ap.le,
    mul_nonneg (sq_nonneg b) ap.le,
    mul_le_mul_of_nonneg_left bu (show 0 ≤ b*A by positivity)]

lemma repeat_pair (edges : PairEdges F b) (bounds : Bounds B δ M)
    (bp : 0 < b) (bu : b ≤ 1/100) {r : ℕ} (small : (r:ℝ)*b ≤ 1/20)
    (k : ℕ) (i : Fin (2*d)) (hi : i.val/2+k < d)
    (f : Fin (2*d) → ℝ) (hf : SetFor F b δ M i f)
    (start : 2*(8*δ/b*(4/b)^k) ≤ f i) :
    Back F B δ M i f (rounds r (k+1)) := by
  have dp := bounds.pos
  induction k using Nat.strong_induction_on generalizing i f with
  | h k ih =>
    let A := 8*δ/b*(4/b)^k
    have ap : 0 < A := by unfold A; positivity
    have ad : 8*δ/b ≤ A := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ ((le_div_iff₀ bp).mpr (by linarith)))
    have a8 : 8*δ ≤ A := le_trans ((le_div_iff₀ bp).mpr (mul_le_of_le_one_right (by positivity) (by linarith))) ad
    have loop (t : ℕ) (ht : t ≤ r) (j : Fin (2*d)) (hj : j.val/2+k < d)
        (x : Fin (2*d) → ℝ) (hx : SetFor F b δ M j x)
        (a : A*(1+12*b*t) ≤ x j) : Back F B δ M j x (1+t*(1+rounds r k)) := by
      induction t generalizing j x with
      | zero =>
          have aj : A ≤ x j := le_trans (le_mul_of_one_le_right ap.le
            (le_add_of_nonneg_right (by positivity))) a
          have lo := a8.trans aj
          have ready (l) (ne : l ≠ j) : δ ≤ x l ∨ δ ≤ x j/2*F.K j l := by
            apply (hx.2.2 l ne).imp_right; intro e
            linarith only [(div_le_iff₀ bp).mp ad,dp,mul_le_mul aj e bp.le (hx.1 j)]
          obtain ⟨y,w,sy,rise⟩ := transfer F bounds ⟨hx.1,hx.2.1,ready⟩ lo
          have inc (l) (ne : l ≠ j) : x l ≤ y l :=
            le_trans (le_add_of_nonneg_right (mul_nonneg (by linarith) (F.nn j l))) (rise l ne)
          rw [zero_mul,add_zero]
          exact ⟨y,j,w,sy,rfl,fun l hl => inc l (by omega)⟩
      | succ t rec =>
        have aj : A ≤ x j := le_trans (le_mul_of_one_le_right ap.le
          (le_add_of_nonneg_right (by positivity))) a
        have lo := a8.trans aj
        have ready (l) (ne : l ≠ j) : δ ≤ x l ∨ δ ≤ x j/2*F.K j l := by
          apply (hx.2.2 l ne).imp_right; intro e
          linarith only [(div_le_iff₀ bp).mp ad,dp,mul_le_mul aj e bp.le (hx.1 j)]
        obtain ⟨y,w,sy,rise⟩ := transfer F bounds ⟨hx.1,hx.2.1,ready⟩ lo
        have inc (l) (ne : l ≠ j) : x l ≤ y l :=
          le_trans (le_add_of_nonneg_right (mul_nonneg (by linarith) (F.nn j l))) (rise l ne)
        have tr : (t:ℝ) ≤ r := by exact_mod_cast (show t ≤ r by omega)
        have rt := (mul_le_mul_of_nonneg_right tr bp.le).trans small
        rw [Nat.cast_succ] at a
        obtain ⟨ne,same,_⟩ := partner_spec j
        have gain : A*(1+12*b*t) ≤ y (partner j) := by
          apply (retain bp bu rt ap ad a).trans
          linarith only [rise _ ne,hx.1 (partner j),
            mul_le_mul_of_nonneg_left (edges.mate j) (show 0 ≤ x j-δ by linarith)]
        have child : ∃ z : Fin (2*d) → ℝ,
            (∀ l, l.val/2 ≤ j.val/2 → y l ≤ z l) ∧
            Walk F B δ M x z (1+rounds r k) ∧ SetFor F b δ M (partner j) z := by
          cases k with
          | zero =>
            refine ⟨y,fun _ _ => le_rfl,w,set_next sy ?_⟩
            rw [F.symm]; linarith [edges.mate j]
          | succ v =>
            let c : Fin (2*d) := ⟨2*(j.val/2+1),by omega⟩
            have ce : j.val/2+1=c.val/2 := by simp [c]
            have ec := edges.next j c ce
            have base : 2*(8*δ/b*(4/b)^v) ≤ y c := by
              have e : A*b = 4*(8*δ/b*(4/b)^v) := by unfold A; rw [pow_succ]; field_simp
              have h := mul_le_mul (show A/2 ≤ x j-δ by linarith) ec bp.le
                (by linarith)
              linarith only [e,h,rise c (by omega),hx.1 c]
            obtain ⟨z,l,vw,sz,sl,up⟩ := ih v (by omega) c (by omega) y
              (set_next sy (by rw [F.symm]; exact ec)) base
            exact ⟨z,fun a ha => up a (by omega),.join w vw,
              set_next sz (edges.next _ _ (by omega))⟩
        obtain ⟨z,up,wz,sz⟩ := child
        obtain ⟨u,l,wu,su,sl,iu⟩ := rec (by omega) (partner j) (by omega) z sz
          (gain.trans (up _ same.le))
        rw [show 1+t.succ*(1+rounds r k) = (1+rounds r k)+(1+t*(1+rounds r k))
          by rw [Nat.succ_eq_add_one]; ring]
        exact ⟨u,l,.join wz wu,su,sl.trans same,fun a h =>
          (inc _ (by omega)).trans ((up a h.le).trans (iu a (by omega)))⟩
    apply loop r le_rfl i hi f hf
    apply le_trans _ start
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_right (by linarith) ap.le

end
end LongTails.Proofs.LogisticWord

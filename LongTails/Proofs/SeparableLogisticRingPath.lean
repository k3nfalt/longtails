import LongTails.Proofs.SeparableLogisticRingFiring
import LongTails.Proofs.SeparableLogisticShadow

open LongTails.Proofs.SeparableLogisticRingFiring
open LongTails.Proofs.SeparableLogisticSchedule (repeats schedule repeats_succ length_repeats
  schedule_length schedule_head schedule_from)
open LongTails.Proofs.SeparableLogisticShadow (sigmoid_lip)

namespace LongTails.Proofs.SeparableLogisticRingPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def run (G : ι → ι → ℝ) : List ι → (ι → ℝ) → (ι → ℝ)
  | [], v => v
  | i :: l, v => run G l (fire G i v)

def above (G : ι → ι → ℝ) (δ : ℝ) : List ι → (ι → ℝ) → Prop
  | [], _ => True
  | i :: l, v => δ ≤ v i ∧ above G δ l (fire G i v)

def linked (G : ι → ι → ℝ) (a : ℝ) : List ι → Prop
  | [] => True
  | [_] => True
  | i :: j :: t => G j i ≤ -a ∧ linked G a (j :: t)

omit [Fintype ι] in
omit [DecidableEq ι] in
lemma run_append (G : ι → ι → ℝ) (l k : List ι) (v : ι → ℝ) :
    run G (l ++ k) v = run G k (run G l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => exact ih (fire G i v)

omit [Fintype ι] in
omit [DecidableEq ι] in
lemma above_append (G : ι → ι → ℝ) (δ : ℝ) (l k : List ι) (v : ι → ℝ) :
    above G δ (l ++ k) v ↔ above G δ l v ∧ above G δ k (run G l v) := by
  induction l generalizing v with
  | nil => simp [above, run]
  | cons i l ih => simp [above, run, ih, and_assoc]

omit [Fintype ι] in
omit [DecidableEq ι] in
lemma above_mono (G : ι → ι → ℝ) {δ δ' : ℝ} (h : δ ≤ δ') (l : List ι) (v : ι → ℝ)
    (hv : above G δ' l v) : above G δ l v := by
  induction l generalizing v with
  | nil => trivial
  | cons i l ih => exact ⟨h.trans hv.1, ih _ hv.2⟩

lemma run_nonneg {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) (l : List ι) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) : ∀ i, 0 ≤ run G l v i := by
  induction l generalizing v with
  | nil => exact hv
  | cons i l ih => exact ih (fire_nonneg hG i hv)

lemma preserved {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) (l : List ι) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (i : ι) (hi : i ∉ l) : v i ≤ run G l v i := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    have h : i ≠ j ∧ i ∉ l := by simpa using hi
    calc
      v i ≤ fire G j v i := by
        have := fire_raise hG h.1 (hv j)
        linarith [mul_nonneg hG.pos (hv j)]
      _ ≤ _ := ih (fire_nonneg hG j hv) h.2

lemma repeat_above {G : ι → ι → ℝ} {f σ C d : ℝ} (hG : Linked G f σ) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hd' : d ≤ 1) (l : List ι) (i : ι) (m : ℕ)
    (hb : ∀ v : ι → ℝ, (∀ j, 0 ≤ v j) →
      above G (C * v i) l v ∧ d * v i ≤ run G l v i)
    (v : ι → ℝ) (hv : ∀ j, 0 ≤ v j) :
    above G (C * d ^ m * v i) (repeats m l) v := by
  induction m generalizing v with
  | zero => trivial
  | succ m ih =>
    rw [repeats_succ, above_append]
    obtain ⟨h₁, h₂⟩ := hb v hv
    constructor
    · apply above_mono G _ l v h₁
      calc
        _ ≤ C * 1 * v i := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hd hd') hC) (hv i)
        _ = _ := by ring
    · apply above_mono G _ _ _ (ih (run G l v) (run_nonneg hG l hv))
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hC (pow_nonneg hd m))]

lemma schedule_above {G : ι → ι → ℝ} {f σ a : ℝ} (hG : Linked G f σ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (m : ℕ) (hm : 0 < m)
    (i : ι) (t : List ι) (hn : (i :: t).Nodup) (hl : linked G a (i :: t))
    (v : ι → ℝ) (hv : ∀ j, 0 ≤ v j) :
    above G (a ^ ((2 * m + 1) * t.length) * v i) (schedule m i t) v := by
  induction t generalizing i v with
  | nil => simp [above, schedule]
  | cons j t ih =>
    let b := a ^ ((2*m+1)*t.length)
    have hb : 0 ≤ b := pow_nonneg ha _
    have hb' : b ≤ 1 := pow_le_one₀ ha ha'
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨hij', hl'⟩ := hl
    have hij : i ≠ j := by intro h; exact hi (List.mem_cons.mpr (Or.inl h))
    have hblock (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) :
        above G ((b*a) * w i) (i :: schedule m j t) w ∧
          a^2 * w i ≤ run G (i :: schedule m j t) w i := by
      have hnew := fire_nonneg hG i hw
      have hinc : a*w i ≤ fire G i w j := by
        have := mul_le_mul_of_nonneg_left hij' (hw i)
        dsimp only [fire]
        rw [hG.symm i j]
        linarith [hw j]
      constructor
      · constructor
        · have hc := mul_le_mul_of_nonneg_right hb' ha
          nlinarith [mul_le_mul_of_nonneg_right (show b*a ≤ 1 by linarith) (hw i)]
        · exact above_mono G (by
            change (b*a)*w i ≤ b*fire G i w j
            nlinarith [mul_le_mul_of_nonneg_left hinc hb]) _ _
            (ih j hn' hl' _ hnew)
      · obtain ⟨k, hk⟩ := schedule_head m hm j t
        have hnot : i ∉ k := by
          intro him
          apply hi
          apply schedule_from m j t
          rw [hk]
          exact List.mem_cons.mpr (Or.inr him)
        rw [hk]
        change a^2*w i ≤ run G k (fire G j (fire G i w)) i
        apply le_trans _ (preserved hG k (fire_nonneg hG j hnew) i hnot)
        have hback := mul_le_mul_of_nonneg_left hij' (hnew j)
        have h0 : fire G i w i = 0 := fire_self hG i w
        have hexp : fire G j (fire G i w) i = fire G i w i - fire G i w j * G j i := rfl
        rw [hexp, h0]
        nlinarith [mul_le_mul_of_nonneg_left hinc ha]
    unfold schedule
    have hr := repeat_above hG (mul_nonneg hb ha) (sq_nonneg a)
      (show a^2 ≤ 1 by exact pow_le_one₀ ha ha') _ i m hblock v hv
    convert hr using 1
    simp only [List.length_cons, b, ← pow_mul, Nat.mul_add, Nat.mul_one, pow_add]
    ring

def trace (G : ι → ι → ℝ) (B δ : ℝ) (E : ℝ) : List ι → (ι → ℝ) → (ι → ℝ) → Prop
  | [], v, w => w = v
  | i :: l, v, w => ∃ z : ι → ℝ, δ/2 ≤ Real.sigmoid (-(B*z i)) ∧
      (∑ k, |z k-fire G i v k|) ≤ 2*Real.log (2/δ)/B ∧
      (∀ k, |scoreStep G B z k - v k| ≤ E) ∧ trace G B δ E l z w

lemma reverse_path_sign {G : ι → ι → ℝ} {f σ B δ : ℝ} (hG : Linked G f σ) (hB : 0 < B) (hδ : 0 < δ)
    (hscale : Real.log (2/δ)/B ≤ δ/2) (l : List ι) (v u : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hsmall : (∑ i, v i) ≤ 1/4) (hfire : above G (2*δ) l v)
    (d : ℝ) (herror : (∑ i, |u i-v i|) ≤ d)
    (hroom : d+l.length*(2*Real.log (2/δ)/B) ≤ min (f*δ/4) (min δ (1/4))) :
    ∃ w : ι → ℝ, (∀ i,0 ≤ u i → 0≤w i) ∧ trace G B δ ((Fintype.card ι : ℝ)*Real.exp (-(B*f*δ/4))) l u w ∧
      (∑ i, |w i-run G l v i|) ≤ d+l.length*(2*Real.log (2/δ)/B) := by
  induction l generalizing v u d with
  | nil => exact ⟨u,fun _ h => h,rfl,by simpa [run] using herror⟩
  | cons i l ih =>
    obtain ⟨hi,hrest⟩ := hfire
    let h := 2*Real.log (2/δ)/B
    have htotal : v i ≤ 1/4 := (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)).trans hsmall
    have hlog : 0 ≤ Real.log (2/δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have hh : 0 ≤ h := by dsimp [h]; positivity
    change d + ((i :: l).length : ℝ)*h ≤ _ at hroom
    simp only [List.length_cons, Nat.cast_succ] at hroom
    have hd : d ≤ min (f*δ/4) (min δ (1/4)) := by
      apply le_trans _ hroom
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hh)
    have herr (k : ι) : |u k - v k| ≤ d :=
      (Finset.single_le_sum (fun j _ => abs_nonneg (u j-v j)) (Finset.mem_univ k)).trans herror
    have hlow (k : ι) : -(f*δ/4) ≤ u k := by
      linarith [(le_min_iff.mp hd).1, (abs_le.mp (herr k)).1, hv k]
    have hd' := le_min_iff.mp (le_min_iff.mp hd).2
    obtain ⟨z,hpos,hz,hze,hforward⟩ := reverse_step_positive hG B δ i u hB hδ
      (by linarith [(abs_le.mp (herr i)).1]) (by linarith [(abs_le.mp (herr i)).2])
      (fun k _ => hlow k) hscale
    have hnorm : (∑ k, |z k-fire G i v k|) ≤ d+h := by
      calc
        _ ≤ ∑ k, (|z k-fire G i u k| + |fire G i u k-fire G i v k|) := by
          apply Finset.sum_le_sum
          intro k _
          simpa only [sub_add_sub_cancel] using
            abs_add_le (z k-fire G i u k) (fire G i u k-fire G i v k)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          have hn := (fire_nonexpansive hG i u v).trans herror
          change _ ≤ h at hze
          linarith
    have hsum : (∑ k, fire G i v k) ≤ 1/4 := by
      have hfs := fire_sum hG i v (hv i)
      linarith [mul_nonneg (sub_nonneg.mpr hG.cap) (hv i)]
    have hroom' : (d+h)+l.length*h ≤ min (f*δ/4) (min δ (1/4)) := by linarith
    obtain ⟨w,hpositive,hpath,hend⟩ := ih _ z (fire_nonneg hG i hv) hsum hrest (d+h) hnorm hroom'
    refine ⟨w,fun k _ => hpositive k (hpos k),⟨z,hz,hze,hforward,hpath⟩, ?_⟩
    simp only [List.length_cons, Nat.cast_succ, run]
    change _ ≤ d + (_+1)*h
    change _ ≤ d+h+_*h at hend
    linarith

omit [DecidableEq ι] in
lemma step_lip {G : ι → ι → ℝ} {f σ B d : ℝ} (hG : Linked G f σ) (hB : 0 ≤ B)
    {u v : ι → ℝ} (hc : ∀ i, |u i-v i| ≤ d) (i : ι) :
    |scoreStep G B u i - scoreStep G B v i| ≤ (1+(Fintype.card ι : ℝ)*B)*d := by
  have hq (j : ι) : |Real.sigmoid (-(B*u j)) - Real.sigmoid (-(B*v j))| ≤ B*d := by
    apply (sigmoid_lip _ _).trans
    rw [show -(B*u j)- -(B*v j) = -B*(u j-v j) by ring,abs_mul,abs_neg,abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left (hc j) hB
  have he : scoreStep G B u i-scoreStep G B v i = (u i-v i)+
      ∑ j, (Real.sigmoid (-(B*u j))-Real.sigmoid (-(B*v j)))*G j i := by
    simp [scoreStep,sub_mul,Finset.sum_sub_distrib]; ring
  rw [he]
  calc
    _ ≤ |u i-v i|+∑ j, |(Real.sigmoid (-(B*u j))-Real.sigmoid (-(B*v j)))*G j i| :=
      (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ d+∑ _j : ι, B*d := by
      apply add_le_add (hc i) (Finset.sum_le_sum _)
      intro j _
      rw [abs_mul]
      have hh : |G j i| ≤ 1 := hG.bound i j
      simpa using mul_le_mul (hq j) hh (abs_nonneg _) ((abs_nonneg _).trans (hq j))
    _ = _ := by simp; ring

lemma fire_norm {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) (i : ι) (v : ι → ℝ) :
    ∑ k, |fire G i v k| ≤ ∑ k, |v k| := by
  simpa [fire] using fire_nonexpansive hG i v (fun _ => 0)

lemma shadow {G : ι → ι → ℝ} {f σ B δ E H d M : ℝ} (hG : Linked G f σ) (hB : 0 ≤ B)
    {l : List ι} {u w : ι → ℝ} (ht : trace G B δ E l u w)
    (Ψ : ℕ → ι → ℝ) (hind : ∀ i, |Ψ 0 i-w i| ≤ d)
    (hpert : ∀ t < l.length, (∑ j, |Ψ t j|) ≤ M → ∀ i,
      |Ψ (t+1) i-scoreStep G B (Ψ t) i| ≤ H)
    (e : ℕ → ℝ) (e0 : d ≤ e 0) (es : ∀ j < l.length,
      H+(1+(Fintype.card ι : ℝ)*B)*e j+E ≤ e (j+1))
    (hroom : ∀ j ≤ l.length,
      (∑ k, |u k|)+((l.length : ℝ)-j)*(2*Real.log (2/δ)/B)+(Fintype.card ι : ℝ)*e j ≤ M) :
    (∀ i, |Ψ l.length i-u i| ≤ e l.length) ∧
      ∀ j < l.length, ∃ i, δ/2-B*e j ≤ Real.sigmoid (-(B*Ψ j i)) := by
  induction l generalizing u with
  | nil =>
    change w = u at ht
    subst w
    exact ⟨fun i => (hind i).trans e0,fun j hj => by simp at hj⟩
  | cons i l ih =>
    obtain ⟨z,hq,hrev,hfwd,htail⟩ := ht
    let diff := 2*Real.log (2/δ)/B
    have hz : (∑ k, |z k|) ≤ (∑ k, |u k|)+diff := by
      calc
        _ ≤ ∑ k, (|z k-fire G i u k|+|fire G i u k|) := by
          apply Finset.sum_le_sum
          intro k _
          simpa only [sub_add_cancel] using abs_add_le (z k-fire G i u k) (fire G i u k)
        _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [fire_norm hG i u]
    have hroom' (j : ℕ) (hj : j ≤ l.length) :
        (∑ k, |z k|)+((l.length : ℝ)-j)*diff+(Fintype.card ι : ℝ)*e j ≤ M := by
      have hh := hroom j (by simp; omega)
      simp only [List.length_cons,Nat.cast_succ] at hh
      change _+(_+1-_)*diff+_ ≤ M at hh
      linarith
    obtain ⟨hend,hbad⟩ := ih htail (fun t hh => hpert t (by simp; omega))
      (fun j hj => es j (by simp; omega)) hroom'
    have hnorm : (∑ k, |Ψ l.length k|) ≤ M := by
      calc
        _ ≤ ∑ k, (|Ψ l.length k-z k|+|z k|) := by
          apply Finset.sum_le_sum
          intro k _
          simpa only [sub_add_cancel] using abs_add_le (Ψ l.length k-z k) (z k)
        _ ≤ ∑ k, (e l.length + |z k|) := Finset.sum_le_sum fun k _ => add_le_add_left (hend k) _
        _ ≤ _ := by
          simp [Finset.sum_add_distrib]
          have hh := hroom' l.length le_rfl
          simp only [sub_self,zero_mul,add_zero] at hh
          linarith
    have hnext := hpert l.length (by simp) hnorm
    constructor
    · intro k
      have htri := abs_add_le (Ψ (l.length+1) k-scoreStep G B (Ψ l.length) k)
        (scoreStep G B (Ψ l.length) k-scoreStep G B z k)
      have htri' := abs_add_le (Ψ (l.length+1) k-scoreStep G B z k) (scoreStep G B z k-u k)
      simp only [sub_add_sub_cancel] at htri htri'
      simp only [List.length_cons]
      exact le_trans htri' (by linarith [step_lip hG hB hend k,hnext k,hfwd k,es l.length (by simp)])
    · intro t ht
      by_cases hh : t < l.length
      · exact hbad t hh
      · have he : t=l.length := by simp only [List.length_cons] at ht; omega
        subst t
        refine ⟨i,?_⟩
        have hb := sigmoid_lip (-(B*Ψ l.length i)) (-(B*z i))
        rw [show -(B*z i)- -(B*Ψ l.length i) = B*(Ψ l.length i-z i) by ring,abs_mul,abs_of_nonneg hB] at hb
        linarith [le_abs_self (Real.sigmoid (-(B*z i))-Real.sigmoid (-(B*Ψ l.length i))),
          mul_le_mul_of_nonneg_left (hend i) hB]

end LongTails.Proofs.SeparableLogisticRingPath

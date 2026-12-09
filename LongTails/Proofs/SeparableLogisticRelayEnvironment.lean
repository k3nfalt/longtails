import LongTails.Proofs.SeparableLogisticRelayGeometry
import LongTails.Proofs.SeparableLogisticCenteredInverse

namespace LongTails.Proofs.SeparableLogisticLevelGram

open LongTails.Proofs.SeparableLogisticDistanceKernel
open LongTails.Proofs.SeparableLogisticPriority

variable {k : ℕ}

noncomputable def across (π : Fin (k+1) → ℝ) (b : ℝ) (i : Fin (k+1)) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,2*π j*(b*decay i j)

noncomputable def partner (π : Fin (k+1) → ℝ) (s b : ℝ) (i : Fin (k+1)) : ℝ :=
  1-(s+across π b i)/π i

noncomputable def cross (π : Fin (k+1) → ℝ) (s b : ℝ) (a j : Site k) : ℝ :=
  if a.1=j.1 then (if a.2=j.2 then 0 else partner π s b a.1) else b*decay a.1 j.1

lemma diagonal (π : Fin (k+1) → ℝ) (s b : ℝ) (a : Site k) : cross π s b a a=0 := by simp [cross]

lemma symmetric (π : Fin (k+1) → ℝ) (s b : ℝ) (i j : Site k) : cross π s b i j=cross π s b j i := by
  by_cases h : i.1=j.1
  · by_cases hh : i.2=j.2 <;> simp [cross,h,hh,eq_comm]
  · simp [cross,h,Ne.symm h,decay_symm i.1 j.1]

lemma balance (π : Fin (k+1) → ℝ) {s b : ℝ} (hp : ∀ i,0 < π i) (a : Site k) :
    (∑ j : Site k,π j.1*cross π s b a j)=π a.1-s := by
  rw [Fintype.sum_prod_type]
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a.1)]
  have h (i : Fin (k+1)) (hi : i ∈ Finset.univ.erase a.1) :
      (∑ j : Bool,π i*cross π s b a (i,j))=2*π i*(b*decay a.1 i) := by
    simp only [Fintype.sum_bool,cross,ite_eq_right (Ne.symm (Finset.mem_erase.mp hi).1)]
    ring
  rw [Finset.sum_congr rfl h,show (∑ i ∈ Finset.univ.erase a.1,2*π i*(b*decay a.1 i))=across π b a.1 from rfl]
  have hself : (∑ j : Bool,π a.1*cross π s b a (a.1,j))=π a.1*partner π s b a.1 := by
    obtain ⟨i,z⟩ := a; cases z <;> simp [cross]
  rw [hself,partner]; field_simp [(hp _).ne']; ring

lemma partner_range (π : Fin (k+1) → ℝ) {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hb' : b ≤ 1/512)
    (hp : ∀ i,0 < π i) (hr : ∀ i j : Fin (k+1),π j ≤ 2*((sep i j:ℕ)+1:ℝ)^2*π i)
    (hsize : ∀ i,s ≤ π i/4) (i : Fin (k+1)) : 1/2 ≤ partner π s b i ∧ partner π s b i ≤ 1 := by
  have hnon (j : Fin (k+1)) : 0 ≤ π j*decay i j := mul_nonneg (hp j).le (by dsimp [decay]; positivity)
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
    (fun j _ _ => hnon j)).trans (weighted k π (fun i => (hp i).le) hr i)
  have hA : across π b i=2*b*∑ j ∈ Finset.univ.erase i,π j*decay i j := by
    rw [across,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have ha := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num : (0:ℝ)≤2) hb)
  have hsmall := mul_le_mul_of_nonneg_right hb' (hp i).le
  have h₁ : (s+across π b i)/π i ≤ 1/2 := (div_le_iff₀ (hp i)).mpr (by rw [hA]; nlinarith only [ha,hsmall,hsize i,(hp i).le])
  have h₂ : 0 ≤ (s+across π b i)/π i := by
    rw [hA]
    exact div_nonneg (add_nonneg hs (mul_nonneg (mul_nonneg (by norm_num) hb) (Finset.sum_nonneg (fun j _ => hnon j)))) (hp i).le
  dsimp only [partner]; constructor <;> linarith

end LongTails.Proofs.SeparableLogisticLevelGram

namespace LongTails.Proofs.SeparableLogisticWarmKick

lemma local_warm {b w w' r Y K x : ℝ} (hb : 0 < b) (hw : 0 < w) (hw' : 0 < w')
    (hsize : 2^20 ≤ b^2*w) (hr : 0 ≤ r) (hprev : -(r/(8*w))-1 ≤ x)
    (hc : b/8 ≤ K) (hscale : w ≤ 8*w') (hroom : b*w'/4 ≤ Y) (hseed : K*r/2 ≤ Y) :
    b^2*w/4096+1 ≤ x+K*Y/4 := by
  have hK : 0 ≤ K := by linarith
  have hY : 0 ≤ Y := by linarith [mul_pos hb hw']
  have h₁ := mul_le_mul_of_nonneg_left hscale hb.le
  have h₂ := mul_le_mul hc hroom (by positivity : 0 ≤ b*w'/4) hK
  have h₃ := mul_le_mul_of_nonneg_left h₁ hb.le
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ b/8) hc 2) hr
  have h₅ := mul_le_mul_of_nonneg_left hseed hK
  have h₆ : r/(8*w) ≤ b^2*r/4096 := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hsize hr,hr])
  nlinarith only [h₂,h₃,h₄,h₅,h₆,hsize,hprev]

lemma up_warm {b w w' r Y K x : ℝ} (hb : 0 < b) (hw : 0 < w) (hsize : 2^20 ≤ b^2*w)
    (hr : r ≤ 8*w) (hprev : -(r/(8*w))-1 ≤ x) (hK : 0 ≤ K)
    (hc : b*w ≤ K*w') (hroom : b*w'/4 ≤ Y) :
    b^2*w/4096+1 ≤ x+K*Y/4 := by
  have h := (div_le_one (by positivity : 0 < 8*w)).mpr hr
  have h₁ := mul_le_mul_of_nonneg_left hc hb.le
  have h₂ := mul_le_mul_of_nonneg_left hroom hK
  nlinarith only [h,hprev,h₁,h₂,hsize]

lemma pass {b M w w' Y K : ℝ} (hb : 0 < b) (hM : 0 < M) (hw : M ≤ w) (hw' : M ≤ w')
    (hroom : b*w'/4 ≤ Y) (hcross : b*min (w/w') (w'/w) ≤ K) :
    b^2*M^2/(16*w) ≤ K*Y/4 := by
  have hwp := hM.trans_le hw
  have hw'p := hM.trans_le hw'
  have hm : 0 ≤ min (w/w') (w'/w) := le_min (by positivity) (by positivity)
  have hK := (mul_nonneg hb.le hm).trans hcross
  have hsq : M^2 ≤ (min (w/w') (w'/w))*w'*w := by
    rcases le_total (w/w') (w'/w) with h|h
    · rw [min_eq_left h,div_mul_cancel₀ _ hw'p.ne',← sq]
      exact pow_le_pow_left₀ hM.le hw 2
    · rw [min_eq_right h,show w'/w*w'*w=w'^2 by field_simp]
      exact pow_le_pow_left₀ hM.le hw' 2
  rw [div_le_iff₀ (by positivity : 0 < 16*w)]
  have hh := mul_le_mul hcross hroom (by positivity : 0 ≤ b*w'/4) hK
  nlinarith only [mul_le_mul_of_nonneg_right hh hwp.le,mul_le_mul_of_nonneg_left hsq (sq_nonneg b)]

lemma cold_tail {a w : ℝ} (ha : 0 < a) (hw : 8 ≤ w) (hroom : 1024 ≤ a^2*w) :
    8*w*Real.exp (-(a*w)) ≤ 1/w^8 := by
  have hp : 0 < w := by linarith
  let t := Real.sqrt w
  have ht : 0 < t := Real.sqrt_pos.mpr hp
  have ht' : t^2=w := Real.sq_sqrt hp.le
  have h₁ : 32 ≤ a*t := by
    have h₂ : 1024 ≤ (a*t)^2 := by rwa [mul_pow,ht']
    nlinarith [mul_pos ha ht]
  have hl : Real.log w ≤ 2*t := by
    rw [← ht',Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos ht]
  have he := mul_le_mul_of_nonneg_right h₁ ht.le
  have hwlog := Real.log_nonneg (by linarith : 1 ≤ w)
  have hx : -(a*w) ≤ -(10*Real.log w) := by nlinarith only [hl,he,ht',congrArg (fun x : ℝ => a*x) ht',ht.le]
  have hm := Real.exp_le_exp.mpr hx
  rw [show 10*Real.log w=Real.log (w^10) by rw [Real.log_pow]; norm_num,Real.exp_neg (Real.log (w^10)),Real.exp_log (pow_pos hp 10)] at hm
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8*w)).trans
  rw [← div_eq_mul_inv,div_le_div_iff₀ (pow_pos hp 10) (pow_pos hp 8)]
  nlinarith only [mul_le_mul_of_nonneg_right hw (pow_nonneg hp.le 9)]

end LongTails.Proofs.SeparableLogisticWarmKick

namespace LongTails.Proofs.SeparableLogisticWarmState

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmKick
open LongTails.Proofs.SeparableLogisticCenteredStep
open LongTails.Proofs.SeparableLogisticBoxInverse

variable {k : ℕ}

structure Environment (k : ℕ) where
  b : ℝ
  M : ℝ
  w : Fin (k+1) → ℝ
  m : Site k → ℝ
  K : Site k → Site k → ℝ
  beta : 0 < b
  small : b ≤ 1
  floor : 8 ≤ M
  amplitudeFloor : 2^20 ≤ b^2*M
  mass : ∀ i,0 < m i
  base : ∀ l,M ≤ w l
  scale : ∀ l,1024 ≤ (b^2/4096)^2*w l
  room : ∀ l,2^20 ≤ b^2*w l
  hot : ∀ l,2*Real.log (16*w l) ≤ b*w l/4
  kernel : ∀ i j,0 ≤ K i j
  sum : ∀ i,(∑ j ∈ Finset.univ.erase i,K i j) ≤ 3
  symm : ∀ i j,K i j=K j i
  mate : ∀ i,1/2 ≤ K (SeparableLogisticPriority.mate i) i
  cross : ∀ i j,i ≠ j → b*min (w i.1/w j.1) (w j.1/w i.1) ≤ K i j
  upward : ∀ i j : Site k,j.1.val < i.1.val → b*w i.1 ≤ K i j*w j.1
  adjacent : ∀ p a : Site k,p ≠ a → p.1.val ≤ a.1.val → a.1.val ≤ p.1.val+1 →
    b/8 ≤ K p a ∧ w p.1 ≤ 8*w a.1

structure State (f : Environment k) (Y : Site k → ℝ) (p : Site k) (r : ℝ) : Prop where
  pulse : 16 ≤ r
  residual : -(r/(8*f.w p.1))-1 ≤ Y p
  reset : Y p < f.w p.1
  warm : ∀ i,i ≠ p → (f.b^2/4096)*f.w i.1 ≤ Y i
  seed : ∀ i,i ≠ p → f.K i p*r/2 ≤ Y i
  frontier : ∀ i : Site k,p.1.val < i.1.val → f.b*f.w i.1/4 ≤ Y i

lemma weight (f : Environment k) (l : Fin (k+1)) : 8 ≤ f.w l := f.floor.trans (f.base l)

lemma amplitude (f : Environment k) {Y : Site k → ℝ} {p a : Site k} {r : ℝ}
    (s : State f Y p r) (h : Pick f.w Y p a) : f.b*f.w a.1/4 ≤ Y a := by
  have hwp (i : Fin (k+1)) : 0 ≤ f.w i := by linarith [weight f i]
  have hh := warm (b := f.b/4) (by linarith [f.small]) hwp h (fun i hi => by linarith only [s.frontier i hi])
  linarith only [hh]

lemma repair (f : Environment k) {Y : Site k → ℝ} {p a : Site k} {r : ℝ}
    (s : State f Y p r) (h : Pick f.w Y p a) :
    f.b^2*f.w p.1/4096+1 ≤ Y p+f.K p a*Y a/4 := by
  have ha := amplitude f s h
  have hp : 0 < f.w p.1 := by linarith [weight f p.1]
  have hn := distinct h s.reset
  by_cases hup : a.1.val < p.1.val
  · have hbound := (ascending h hup).2
    have hseed := s.seed (mate p) (mate_ne p)
    have hmul := mul_le_mul_of_nonneg_right (f.mate p) (by linarith [s.pulse] : 0 ≤ r)
    exact up_warm f.beta hp (f.room _) (by linarith) s.residual (f.kernel _ _) (f.upward _ _ hup) ha
  · obtain ⟨hc,hs⟩ := f.adjacent p a (Ne.symm hn) (le_of_not_gt hup) (advance h)
    have hseed := s.seed a hn
    rw [f.symm a p] at hseed
    exact local_warm f.beta hp (by linarith [weight f a.1]) (f.room _) (by linarith [s.pulse]) s.residual hc hs ha hseed

lemma cap (f : Environment k) {Y : Site k → ℝ} {p : Site k} {r : ℝ}
    (s : State f Y p r) (i : Site k) : Y i ≤ 2*(Y i+Y (mate i)) ∧ 0 ≤ Y i+Y (mate i) := by
  have nonneg (l : Site k) (hl : l ≠ p) : 0 ≤ Y l :=
    (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (by linarith [weight f l.1])).trans (s.warm l hl)
  have hh := s.seed (mate p) (mate_ne p)
  have hmul := mul_le_mul_of_nonneg_right (f.mate p) (by linarith [s.pulse] : 0 ≤ r)
  have hw := weight f p.1
  have hr : r/(8*f.w p.1) ≤ r/32 := (div_le_iff₀ (by linarith)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hw (by linarith [s.pulse] : 0 ≤ r),s.pulse])
  have hp : -(Y p) ≤ Y (mate p)/2 := by linarith [s.residual,s.pulse]
  by_cases hi : i=p
  · subst i; constructor <;> linarith [nonneg (mate p) (mate_ne p)]
  · by_cases hm : mate i=p
    · have h : mate (mate i)=i := by obtain ⟨l,z⟩ := i; cases z <;> rfl
      rw [← hm,h] at hp
      rw [hm] at hp ⊢
      constructor <;> linarith [nonneg i hi]
    · constructor <;> linarith [nonneg i hi,nonneg (mate i) hm]

end LongTails.Proofs.SeparableLogisticWarmState

namespace LongTails.Proofs.SeparableLogisticGeometricSites

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticLevelGram
open LongTails.Proofs.SeparableLogisticDistanceKernel
open LongTails.Proofs.SeparableLogisticWarmState

variable {k : ℕ}

noncomputable def size (M : ℝ) (i : Fin (k+1)) : ℝ := M*8^(k-i.val)

lemma compare_size (M : ℝ) (i j : Fin (k+1)) (hi : i.val ≤ j.val) :
    size M i=size M j*8^(j.val-i.val) := by
  dsimp only [size]
  rw [mul_assoc,← pow_add,show k-j.val+(j.val-i.val)=k-i.val by have := j.isLt; omega]

lemma weight_ratio {M : ℝ} (hM : 0 < M) (i j : Fin (k+1)) (hi : i.val ≤ j.val) :
    decay i j=size M j/size M i := by
  have hj : 0 < size M j := by dsimp only [size]; positivity
  rw [compare_size M i j hi,decay,sep,Nat.sub_eq_zero_of_le hi,zero_add,one_div,inv_pow]
  field_simp

lemma minimum_size {M : ℝ} (hM : 0 ≤ M) (i : Fin (k+1)) : M ≤ size M i := by
  change M ≤ M*8^(k-i.val)
  exact le_mul_of_one_le_right hM (one_le_pow₀ (by norm_num))

lemma row (π : Fin (k+1) → ℝ) {s b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/512)
    (hp : ∀ i,partner π s b i ≤ 1) (a : Site k) :
    (∑ j ∈ Finset.univ.erase a,cross π s b a j) ≤ 3 := by
  rw [← add_zero (∑ j ∈ Finset.univ.erase a,cross π s b a j),← diagonal π s b a,
    Finset.sum_erase_add _ _ (Finset.mem_univ _),Fintype.sum_prod_type]
  have ha (l : Fin (k+1)) : (∑ z : Bool,cross π s b a (l,z)) ≤
      (if l=a.1 then 1 else 0)+2*b*decay a.1 l := by
    rcases a with ⟨i,z⟩
    by_cases h : l=i
    · subst l
      have hh := hp i
      cases z <;> simp [cross,decay,sep] <;> linarith
    · simp [cross,Ne.symm h,h]; ring_nf; rfl
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
  have hsum : (∑ j : Fin (k+1),decay a.1 j) ≤ 48 := by
    simpa using weighted k (fun _ => (1:ℝ)) (fun _ => by norm_num) (fun i j => by
      nlinarith [sq_nonneg ((sep i j:ℕ):ℝ),Nat.cast_nonneg (sep i j) (α := ℝ)]) a.1
  nlinarith only [hh,mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num : (0:ℝ)≤2) hb),hb']

lemma heat {b w : ℝ} (hb : 0 < b) (hw : 8 ≤ w) (hsize : 2^20 ≤ b^2*w) :
    2*Real.log (16*w) ≤ b*w/4 := by
  have hwp : 0 < w := by linarith
  let t := Real.sqrt w
  have ht : 0 < t := Real.sqrt_pos.mpr hwp
  have ht' : t^2=w := Real.sq_sqrt hwp.le
  have hbt : 1024 ≤ b*t := by
    have h : (1024:ℝ)^2 ≤ (b*t)^2 := by rw [mul_pow,ht']; norm_num at hsize ⊢; exact hsize
    nlinarith [mul_pos hb ht]
  have ht1 : 1 ≤ t := by nlinarith
  have hl : Real.log w ≤ 2*t := by
    rw [← ht',Real.log_pow]; norm_num; linarith [Real.log_le_sub_one_of_pos ht]
  rw [Real.log_mul (by norm_num) hwp.ne']
  have h := mul_le_mul_of_nonneg_right hbt ht.le
  nlinarith only [hl,h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16),ht1,congrArg (fun x : ℝ => b*x) ht']


noncomputable def environment (π : Fin (k+1) → ℝ) (m : Site k → ℝ) {M s b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/512) (hM : 8 ≤ M) (hfl : 2^20 ≤ b^2*M)
    (hscale : 1024 ≤ (b^2/4096)^2*M) (hs : 0 ≤ s) (hm : ∀ i,0 < m i)
    (hp : ∀ i,0 < π i) (hr : ∀ i j : Fin (k+1),π j ≤ 2*((sep i j:ℕ)+1:ℝ)^2*π i)
    (hs' : ∀ i,s ≤ π i/4) : Environment k := by
  have hMp : 0 < M := by linarith
  have hpartner := partner_range π hs hb.le hb' hp hr hs'
  have nonneg (i j : Site k) : 0 ≤ cross π s b i j := by
    unfold cross; split
    · split
      · exact le_rfl
      · linarith [(hpartner i.1).1]
    · exact mul_nonneg hb.le (by dsimp only [decay]; positivity)
  have hwp (i : Fin (k+1)) : 0 < size M i := hMp.trans_le (minimum_size hMp.le i)
  have hsiz (i : Fin (k+1)) : 2^20 ≤ b^2*size M i := hfl.trans
    (mul_le_mul_of_nonneg_left (minimum_size hMp.le i) (sq_nonneg b))
  refine ⟨b,M,size M,m,cross π s b,hb,by linarith,hM,hfl,hm,minimum_size hMp.le,fun i =>
    hscale.trans (mul_le_mul_of_nonneg_left (minimum_size hMp.le i) (sq_nonneg _)),hsiz,
    fun i => heat hb (hM.trans (minimum_size hMp.le i)) (hsiz i),nonneg,
    row π hb.le hb' (fun i => (hpartner i).2),symmetric π s b,?_,?_,?_,?_⟩
  · rintro ⟨i,z⟩
    cases z <;> simpa only [mate,cross,ite_true,Bool.not_true,Bool.not_false,Bool.true_eq_false,
      Bool.false_eq_true,ite_false] using (hpartner i).1
  · intro i j hij
    by_cases h : i.1=j.1
    · have hd : i.2 ≠ j.2 := fun he => hij (Prod.ext h he)
      rw [cross,ite_eq_left h,ite_eq_right hd,h,div_self (hwp _).ne',min_self,mul_one,← h]
      linarith [(hpartner i.1).1]
    · rw [cross,ite_eq_right h]
      apply mul_le_mul_of_nonneg_left _ hb.le
      rcases le_total i.1.val j.1.val with hij|hji
      · rw [weight_ratio hMp _ _ hij]; exact min_le_right _ _
      · rw [decay_symm,weight_ratio hMp _ _ hji]; exact min_le_left _ _
  · intro i j hj
    have hne : i.1 ≠ j.1 := fun he => by rw [he] at hj; omega
    rw [cross,ite_eq_right hne,decay_symm,weight_ratio hMp _ _ hj.le,mul_assoc,div_mul_cancel₀ _ (hwp _).ne']
  · intro p a hne hpa hap
    by_cases h : p.1=a.1
    · have hd : p.2 ≠ a.2 := fun he => hne (Prod.ext h he)
      rw [cross,ite_eq_left h,ite_eq_right hd,h]
      constructor <;> linarith [(hpartner a.1).1,hwp a.1]
    · have hd : p.1.val ≠ a.1.val := fun he => h (Fin.ext he)
      have ht : a.1.val-p.1.val=1 := by omega
      rw [cross,ite_eq_right h,decay,sep,Nat.sub_eq_zero_of_le hpa,zero_add,ht,pow_one,compare_size M _ _ hpa,ht,pow_one]
      constructor <;> linarith

end LongTails.Proofs.SeparableLogisticGeometricSites

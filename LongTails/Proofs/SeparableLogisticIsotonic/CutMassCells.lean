import LongTails.Proofs.SeparableLogisticIsotonic.CutSplit
import LongTails.Proofs.SeparableLogisticScalarGrouping
import Mathlib.Algebra.Order.Floor.Semifield

namespace LogisticRenewal.MassCells
open LogisticRenewal.Isotonic LogisticRenewal.Thermal LogisticRenewal.Motif
open LongTails.Proofs.SeparableLogisticScalarGrouping
open LongTails.Proofs.SeparableLogisticScalarChunks
noncomputable section

lemma coarse {a f:ℕ→ℝ} {U X C:ℝ} {N K:ℕ} (u0:0<U) (x0:0<X) (c0:0≤C)
    (an:∀i<N,0≤a i) (s:ℕ→ℕ) (ze:s 0=0) (inc:StrictMono s) (last:s K≤N)
    (raw:∀j<K,f j=mass a (s j) (s (j+1))/U)
    (bounds:∀j<K,1≤f j ∧ f j≤X)
    (cap:∀j<K,past a (s (j+1)) (1/U)≤C):
    K≤envelope X C:=by
  apply maximum x0
  refine ⟨f,bounds,?_⟩
  intro l hl v vp vm
  cases l with
  | zero=>simpa using c0
  | succ l=>
    let u:=fun j=>min 1 (v j)/U
    let w:=fun i=>u (phase s i)
    have um:Monotone u:=fun i j h=>div_le_div_of_nonneg_right (min_le_min_left 1 (vm h)) u0.le
    have wp i:0<w i:=div_pos (lt_min (by norm_num) (vp _)) u0
    have wm:Monotone w:=um.comp (phases s inc).1
    have wc i:w i≤1/U:=div_le_div_of_nonneg_right (min_le_left ..) u0.le
    have en:s (l+1)≤N:=(inc.monotone hl).trans last
    have witness:(∑i∈Finset.range (s (l+1)),contact (a i*w i))∈receipts a (s (l+1)) (1/U):=
      ⟨w,wp,wm,fun i _=>wc i,rfl⟩
    have ub (t:ℕ) (v:ℕ→ℝ):(∑i∈Finset.range t,contact (a i*v i))≤(t:ℝ):=by
      calc
        _≤∑_i∈Finset.range t,(1:ℝ):=Finset.sum_le_sum (fun i _=>sub_le_self _ (sq_nonneg _))
        _=_:=by simp
    have test:=le_csSup (show BddAbove (insert 0 (receipts a (s (l+1)) (1/U))) from
      ⟨_,receipts_bound (Nat.cast_nonneg (s (l+1))) (fun v _ _=>ub _ v)⟩) (Set.mem_insert_of_mem _ witness)
    apply le_trans _ ((show _≤past a (s (l+1)) (1/U) from test).trans (cap _ (by omega)))
    rw [←join s inc ze]
    apply Finset.sum_le_sum
    intro j hj
    have lt:j<K:=(Finset.mem_range.mp hj).trans_le hl
    have fp:0<f j:=zero_lt_one.trans_le (bounds j lt).1
    have scale:f j*U=mass a (s j) (s (j+1)):=by rw [raw _ lt,div_mul_cancel₀ _ u0.ne']
    have clamp0:=clamp (p:=f j) (e:=(f j)^2) (U:=1) (u:=v j) (sq_nonneg _) (by nlinarith only [mul_nonneg fp.le (sub_nonneg.mpr (bounds j lt).1)])
    have c:contact (f j*v j)≤contact (f j*min 1 (v j)):=by
      unfold contact;unfold value at clamp0;nlinarith only [clamp0]
    apply c.trans
    have eq i (hi:i∈Finset.Ico (s j) (s (j+1))):w i=u j:=congrArg u ((phases s inc).2 j i hi)
    have eq' i (hi:i∈Finset.Ico (s j) (s (j+1))):
        contact (a i*w i)=(2*u j)*a i-(u j)^2*(a i)^2:=by rw [eq i hi];unfold contact;ring
    rw [Finset.sum_congr rfl eq',Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
    have pos i (hi:i∈Finset.Ico (s j) (s (j+1))):0≤a i:=
      an i ((Finset.mem_Ico.mp hi).2.trans_le ((inc.monotone lt).trans last))
    have en0:(∑i∈Finset.Ico (s j) (s (j+1)),(a i)^2)≤(mass a (s j) (s (j+1)))^2:=by
      unfold mass
      exact Finset.sum_sq_le_sq_sum_of_nonneg pos
    unfold mass at scale
    rw [←scale]
    change (∑i∈Finset.Ico (s j) (s (j+1)),a i^2)≤_ at en0
    unfold mass at en0;rw [←scale] at en0
    have le:=mul_le_mul_of_nonneg_left en0 (sq_nonneg (u j))
    have dose: u j*U=min 1 (v j):=div_mul_cancel₀ _ u0.ne'
    rw [←dose];unfold contact
    nlinarith only [le]
end
end LogisticRenewal.MassCells

namespace LogisticRenewal.MassCells
open LogisticRenewal.Motif LogisticRenewal.Thermal
open LongTails.Proofs.SeparableLogisticScalarChunks
noncomputable section

def totalMass (a:ℕ→ℝ) (t:ℕ):=∑i∈Finset.range t,a i
def bucket (a:ℕ→ℝ) (U:ℝ) (t:ℕ):=⌊totalMass a t/U⌋₊

lemma total_mono {a:ℕ→ℝ} (nn:∀i,0≤a i):Monotone (totalMass a):=by
  intro i j ij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ij) (fun x _ _=>nn x)

lemma subtract_mass (a:ℕ→ℝ) {i j:ℕ} (h:i≤j):
    mass a i j=totalMass a j-totalMass a i:=by
  unfold mass totalMass
  linarith only [Finset.sum_range_add_sum_Ico a h]

lemma mass_zero (a:ℕ→ℝ):totalMass a 0=0:=by simp [totalMass]
lemma total_nonneg {a:ℕ→ℝ} (nn:∀i,0≤a i) (j:ℕ):0≤totalMass a j:=
  (mass_zero a) ▸ (total_mono nn (Nat.zero_le j))

lemma bin_mono {a:ℕ→ℝ} (nn:∀i,0≤a i) {U:ℝ} (up:0<U):Monotone (bucket a U):=
  fun _ _ le=>Nat.floor_mono (div_le_div_of_nonneg_right (total_mono nn le) up.le)

lemma bounds {a:ℕ→ℝ} (nn:∀i,0≤a i) {U:ℝ} (up:0<U) (j:ℕ):
    (bucket a U j:ℝ)*U≤totalMass a j ∧ totalMass a j<((bucket a U j:ℝ)+1)*U:=by
  refine ⟨(le_div_iff₀ up).mp (Nat.floor_le (div_nonneg (total_nonneg nn _) up.le)),?_⟩
  exact (div_lt_iff₀ up).mp (Nat.lt_floor_add_one _)

lemma coarse_bins {a:ℕ→ℝ} (nn:∀i,0≤a i) {N:ℕ} {U X C:ℝ}
    (up:0<U) (xp:0<X) (cn:0≤C) (cap:totalMass a N≤X*U)
    (E:Finset ℕ) (inside:∀i∈E,i≤N)
    (priced:∀i∈E,past a i (1/U)≤C):
    (E.image (bucket a U)).card≤2*(envelope X C+1):=by
  classical
  let I:=E.image (bucket a U)
  let K:ℕ:=(I.card-1)/2
  have rep (j:Fin I.card):∃i∈E,bucket a U i=I.orderEmbOfFin rfl j:=
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem I rfl j)
  choose r mem eq using rep
  have ri (j:Fin I.card):r j≤N:=inside _ (mem _)
  have order {j k:Fin I.card} (le:j<k):r j<r k:=by
    by_contra! bad
    have mono:=bin_mono nn up bad
    rw [eq,eq] at mono
    exact (not_lt_of_ge mono) ((I.orderEmbOfFin rfl).strictMono le)
  let pos (j:ℕ) (h:j<K):Fin I.card:=⟨2*j+2,by dsimp [K] at h;omega⟩
  let f:ℕ→ℕ:=fun i=>match i with
    | 0=>0
    | j+1=>if h:j<K then r (pos j h) else N+j+1
  have f0:f 0=0:=rfl
  have fs (j:ℕ) (h:j<K):f (j+1)=r (pos j h):=by simp [f,h]
  have fhit (j:ℕ) (h:j<K):f (j+1)∈E:=(fs j h).symm ▸ mem _
  have pre (j:ℕ) (h:j<K):1≤bucket a U (f (j+1)):=by
    rw [fs _ h,eq]
    let z:Fin I.card:=⟨0,by dsimp [K] at h;omega⟩
    have sm:StrictMono (I.orderEmbOfFin rfl):=(I.orderEmbOfFin rfl).strictMono
    exact (show 0≤I.orderEmbOfFin rfl z from Nat.zero_le _).trans_lt (sm (show z<pos j h by change 0<2*j+2;omega))
  have skip (j:ℕ) (h:j+1<K):bucket a U (f (j+1))+2≤bucket a U (f (j+2)):=by
    let mid:Fin I.card:=⟨2*j+3,by dsimp [K] at h;omega⟩
    have lo:pos j (by omega)<mid:=by change 2*j+2<2*j+3;omega
    have hi:mid<pos (j+1) h:=by change 2*j+3<2*(j+1)+2;omega
    have sm:StrictMono (I.orderEmbOfFin rfl):=(I.orderEmbOfFin rfl).strictMono
    have l:=sm lo;have r':=sm hi
    rw [fs _ (by omega),fs _ h,eq,eq]
    omega
  have inc:StrictMono f:=strictMono_nat_of_lt_succ (fun j=>by
    by_cases hj:j<K
    · cases j with
      | zero=>
        have b:=pre 0 hj
        change 0 < f 1
        by_contra! bad
        have z:f 1=0:=by omega
        rw [z] at b;simp [bucket,mass_zero] at b
      | succ j=>rw [fs _ (by omega),fs _ hj];exact order (by change 2*j+2<2*(j+1)+2;omega)
    · cases j with
      | zero=>simp [f,hj]
      | succ j=>
        by_cases prev:j<K
        · have fin:=ri (pos j prev);rw [fs _ prev];simp only [f,dite_eq_right hj];omega
        · simp [f,hj,prev])
  have endN:f K≤N:=by
    cases h:K with
    | zero=>simp [f]
    | succ j=>rw [fs _ (by omega)];apply ri
  have sizes (j:ℕ) (h:j<K):U≤mass a (f j) (f (j+1)) ∧ mass a (f j) (f (j+1))≤X*U:=by
    rw [subtract_mass a (inc.monotone (Nat.le_succ _))]
    constructor
    · cases j with
      | zero=>
        rw [f0,mass_zero,sub_zero]
        have p:=pre 0 h
        have one:1≤(bucket a U (f 1):ℝ):=by exact_mod_cast (show 1≤bucket a U (f 1) by omega)
        simpa using (mul_le_mul_of_nonneg_right one up.le).trans (bounds nn up _).1
      | succ j=>
        have s:(bucket a U (f (j+1)):ℝ)+2≤(bucket a U (f (j+2)):ℝ):=by exact_mod_cast skip j h
        have d:=mul_le_mul_of_nonneg_right s up.le
        have u:=(bounds nn up (f (j+1))).2
        have l:=(bounds nn up (f (j+2))).1
        nlinarith only [d,u,l]
    · linarith only [total_nonneg nn (f j),(total_mono nn (inside _ (fhit j h))).trans cap]
  have got:=coarse (a:=a) (f:=fun j=>mass a (f j) (f (j+1))/U) up xp cn (fun i _=>nn i)
    f f0 inc endN (fun _ _=>rfl) (fun j h=>⟨(one_le_div up).mpr (sizes _ h).1,(div_le_iff₀ up).mpr (sizes _ h).2⟩)
    (fun j h=>priced _ (fhit _ h))
  change I.card≤_
  dsimp [K] at got
  omega
end
end LogisticRenewal.MassCells

namespace LogisticRenewal.MassCells
open LogisticRenewal.Motif LogisticRenewal.Thermal LogisticRenewal.Isotonic
open LongTails.Proofs.SeparableLogisticScalarChunks
noncomputable section

lemma fine_bins {a:ℕ→ℝ} (one:∀i,1≤a i) {N:ℕ} {A U C p:ℝ}
    (up:0<U) (size:∀i<N,a i≤A)
    (cert:∀j≤N,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→
      ∑i∈Finset.range j,contact (a i*v i)≤C)
    (F:Finset ℕ) (inside:∀i∈F,i≤N) (b:ℕ) (bin:∀i∈F,bucket a U i=b)
    (price:∀i∈F,p≤past a i (1/U)):F.card≤envelope U (C-p)+1:=by
  classical
  by_cases non:F.Nonempty
  · let s:=F.min' non
    let t:=F.max' non
    have sm:s∈F:=Finset.min'_mem _ _
    have tm:t∈F:=Finset.max'_mem _ _
    have order:s≤t:=F.min'_le _ tm
    have cover:F⊆Finset.Icc s t:=fun i hi=>Finset.mem_Icc.mpr ⟨F.min'_le _ hi,F.le_max' _ hi⟩
    have bound:=Finset.card_le_card cover
    rw [Nat.card_Icc] at bound
    have pay:t-s≤envelope U (C-p):=by
      apply maximum up
      have nn i:0≤a i:=zero_le_one.trans (one i)
      have eq:=bin s sm;have eq':=bin t tm
      have small:mass a s t≤U:=by
        rw [subtract_mass a order]
        have u:=(bounds nn up t).2;have l:=(bounds nn up s).1
        rw [eq'] at u;rw [eq] at l
        linarith only [u,l,show ((b:ℝ)+1)*U=b*U+U by ring]
      have localCap (i:ℕ) (hi:i<t-s):a (s+i)≤U:=by
        have mem:s+i∈Finset.Ico s t:=Finset.mem_Ico.mpr ⟨by omega,by omega⟩
        exact (Finset.single_le_sum (fun j _=>nn j) mem).trans small
      refine ⟨fun j=>a (s+j),?_,?_⟩
      · exact fun j h=>⟨one _,localCap j h⟩
      · intro l hl v vp vm
        have endLt:s+l≤N:=by have z:=inside _ tm;omega
        have atS:=past_fine (a:=a) s l v up (le_max_left U A)
          (fun i hi=>⟨nn _,(size i (by omega)).trans (le_max_right ..)⟩)
          (fun i hi=>⟨nn _,localCap _ (hi.trans_le hl)⟩) vm (cert _ endLt)
        linarith only [price s sm,atS]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]

lemma count_cells {a:ℕ→ℝ} (one:∀i,1≤a i) {N R:ℕ} {A U X C p q:ℝ}
    (up:0<U) (rp:0<R) (xp:0<X) (pn:0≤p) (size:∀i<N,a i≤A)
    (cert:∀j≤N,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→
      ∑i∈Finset.range j,contact (a i*v i)≤C)
    (cap:totalMass a N≤X*(U*R)) (E:Finset ℕ) (inside:∀i∈E,i≤N)
    (coarseFee:∀i∈E,past a i (1/(U*R))≤p)
    (fineFee:∀i∈E,q≤past a i (1/U)):
    E.card≤2*(envelope X p+1)*R*(envelope U (C-q)+1):=by
  classical
  let h:=bucket a (U*R)
  let l:=bucket a U
  let I:=E.image h
  let f:=fun i:ℕ=>(h i,l i%R)
  have rup:0<U*(R:ℝ):=mul_pos up (Nat.cast_pos.mpr rp)
  have hi:I.card≤2*(envelope X p+1):=coarse_bins (fun i=>zero_le_one.trans (one i)) rup xp pn cap E inside coarseFee
  have qr (i:ℕ):h i=l i/R:=by
    dsimp only [h,l,bucket];rw [←div_div,Nat.floor_div_natCast]
  have maps:∀i∈E,f i∈I×ˢFinset.range R:=fun i he=>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem h he,Finset.mem_range.mpr (Nat.mod_lt _ rp)⟩
  have bnd (j:ℕ×ℕ) (_:j∈I×ˢFinset.range R):
      (E.filter (fun i=>f i=j)).card≤envelope U (C-q)+1:=by
    apply fine_bins one up size cert _ (fun i e=>inside i (Finset.mem_filter.mp e).1) (R*j.1+j.2)
    · intro i e
      have hit:= (Finset.mem_filter.mp e).2
      have hi:h i=j.1:=congrArg Prod.fst hit
      have lo:l i%R=j.2:=congrArg Prod.snd hit
      change l i=_
      rw [←hi,←lo,qr,Nat.div_add_mod]
    · exact fun i e=>fineFee i (Finset.mem_filter.mp e).1
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply (Finset.sum_le_sum bnd).trans
  simp only [Finset.sum_const,Finset.card_product,Finset.card_range,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right R hi)
end
end LogisticRenewal.MassCells

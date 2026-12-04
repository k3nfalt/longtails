import LongTails.Proofs.SeparableLogisticIsotonic.CutMassCells
import LongTails.Proofs.SeparableLogisticIsotonic.CutObstruction
import LongTails.Proofs.SeparableLogisticIsotonic.CutLiquid

namespace LogisticRenewal.MassCells
open LogisticRenewal.Motif LogisticRenewal.Thermal LogisticRenewal.Isotonic
open LongTails.Proofs.SeparableLogisticIsotonic CutTree
noncomputable section

lemma full_upper {a:ℕ→ℝ} (nn:∀i,0≤a i) {t:ℕ} {U:ℝ} (up:0≤U):
    past a t U≤2*totalMass a t*U:=by
  apply csSup_le (Set.insert_nonempty ..)
  rintro y (rfl|⟨v,vp,vm,vc,rfl⟩)
  · positivity [total_nonneg nn t]
  · rw [mul_right_comm,mul_comm 2]
    change (∑i∈Finset.range t,contact (a i*v i))≤U*2*totalMass a t
    unfold totalMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have b:=mul_le_mul_of_nonneg_left (vc _ (Finset.mem_range.mp hi)) (nn i)
    unfold contact;nlinarith only [b,sq_nonneg (a i*v i)]
lemma clipped_mono {a:ℕ→ℝ} (t:ℕ) {U V:ℝ} (uv:U≤V):
    past a t U≤past a t V:=by
  have b:BddAbove (insert 0 (receipts a t V)):=⟨(t:ℝ),receipts_bound (Nat.cast_nonneg t) (fun w _ _=>by
    calc _≤∑_i∈Finset.range t,(1:ℝ):=Finset.sum_le_sum (fun _ _=>sub_le_self _ (sq_nonneg _))
         _=_:=by simp)⟩
  apply csSup_le_csSup b (Set.insert_nonempty ..)
  rintro x (rfl|⟨v,vl,vm,cap,rfl⟩)
  · exact Set.mem_insert ..
  · exact Set.mem_insert_of_mem _ ⟨v,vl,vm,fun i hi=>(cap i hi).trans uv,rfl⟩

lemma bucket_one {a:ℕ→ℝ} (one:∀i,1≤a i):StrictMono (bucket a 1):=by
  apply strictMono_nat_of_lt_succ
  intro i
  change ⌊totalMass a i/1⌋₊<⌊totalMass a (i+1)/1⌋₊
  simp only [div_one,totalMass,Finset.sum_range_succ]
  have nn:0≤∑j∈Finset.range i,a j:=Finset.sum_nonneg (fun j _=>zero_le_one.trans (one j))
  have add:(∑j∈Finset.range i,a j)+1≤(∑j∈Finset.range i,a j)+a i:=by linarith only [one i]
  have cmp:=Nat.floor_mono add
  rw [Nat.floor_add_one nn] at cmp
  omega

lemma jumps (g:ℕ→ℝ) {M:ℕ} {c D:ℝ} (mp:0<M) (start:c-D<g 0) (last:g M≤2)
    (room:(M:ℝ)*(4*D+16)+2≤c-D):
    ∃j<M,4*D+16≤g j-g (j+1):=by
  obtain ⟨j,jm,h⟩:=CutObstruction.grid g mp
  refine ⟨j,jm,?_⟩
  have pos:0<(M:ℝ):=Nat.cast_pos.mpr mp
  exact (le_of_mul_le_mul_left (a:=(M:ℝ)) (by linarith only [start,last,room,h]) pos)

lemma cell_pay {x U C A p D:ℝ} {R:ℕ} (C1:1≤C) (A1:1≤A) (U1:1≤U) (x1:1≤x) (D1:1≤D)
    (p1:1≤p) (room:p+2*D+11≤C) (span:U*x≤C*A) (ri:0<R) (ceil:(R:ℝ)≤2*x)
    {L:ℝ} (lp:1≤L) (liquid:x≤L*W x D):
    ((2*(envelope (C*A/(U*x)) p+1)*R*(envelope U (C-(p+2*D+10))+1):ℕ):ℝ)≤
    16*L*W (2*(C+4)^4*C*A) (C-D):=by
  let X:=C*A/(U*x)
  let q:=C-(p+2*D+10)
  let H:=C+4
  have xp:=zero_lt_one.trans_le x1
  have up:=zero_lt_one.trans_le U1
  have h1:1≤H:=by dsimp only [H];linarith
  have fq:1≤q:=by dsimp only [q];linarith only [room]
  have X1:1≤X:=(one_le_div (mul_pos up xp)).mpr span
  have aa:1≤W X p:=Nat.one_le_cast.mpr (Balance.one X1 p1)
  have bb:1≤W U q:=Nat.one_le_cast.mpr (Balance.one U1 fq)
  change (1:ℝ)≤W X p at aa
  change (1:ℝ)≤W U q at bb
  have pH:p≤H:=by dsimp only [H];linarith
  have dH:D≤H:=by dsimp only [H];linarith
  have qH:q≤H:=by dsimp only [H,q];linarith
  have joined:=product X1 x1 p1 D1 pH dH
  have big:1≤H^2*(X*x):=one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_mul_of_one_le_of_one_le X1 x1)
  have add:=product big U1 (show 1≤p+D+3 by linarith) fq (show p+D+3≤H by dsimp only [H];linarith) qH
  have f0:0≤p+D+3+q+3:=by linarith
  have capA:H^2*(H^2*(X*x)*U)≤2*(C+4)^4*C*A:=by
    have id:X*x*U=C*A:=by dsimp only [X];field_simp
    calc _=H^4*(X*x*U):=by ring
         _≤_:=by rw [id];dsimp only [H];nlinarith only [mul_nonneg (pow_nonneg (show 0≤C+4 by linarith) 4) (mul_nonneg (zero_le_one.trans C1) (zero_le_one.trans A1))]
  have cost:p+D+3+q+3≤C-D:=by dsimp only [q];linarith
  have Wpos:0≤W U q:=zero_le_one.trans bb
  have follow:=mono (one_pos.trans_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_mul_of_one_le_of_one_le big U1))) capA f0 cost
  have paid:W X p*W x D*W U q≤W (2*(C+4)^4*C*A) (C-D):=
    ((mul_le_mul_of_nonneg_right joined Wpos).trans add).trans follow
  push_cast
  change 2*(W X p+1)*(R:ℝ)*(W U q+1)≤_
  calc
    _ ≤ 2*(2*W X p)*(2*(L*W x D))*(2*W U q):=by
      have wx:0≤W x D:=Nat.cast_nonneg _
      have hl:0≤L:=zero_le_one.trans lp
      gcongr <;> first | positivity | linarith
    _=16*L*(W X p*W x D*W U q):=by ring
    _≤_:=mul_le_mul_of_nonneg_left paid (by positivity)
end
end LogisticRenewal.MassCells

namespace LogisticRenewal.MassCells
open LogisticRenewal.Motif LogisticRenewal.Thermal LogisticRenewal.Isotonic
open LongTails.Proofs.SeparableLogisticIsotonic CutTree
noncomputable section
def serves (a:ℕ→ℝ) (i M:ℕ) (x C D:ℝ) (k:ℕ×ℕ) : Prop :=
  (k.1=M ∧ past a i 1≤C-D) ∨
  (k.1<M ∧ 1≤(k.2:ℝ) ∧ (k.2:ℝ)+2*D+11≤C ∧
    past a i (1/(x^k.1*x))≤(k.2:ℝ) ∧ (k.2:ℝ)+2*D+10≤past a i (1/x^k.1))

lemma label {a:ℕ→ℝ} {A C D x:ℝ} {M i:ℕ} (nn:∀i,0≤a i) (A1:1≤A) (C1:1≤C)
    (D1:1≤D) (top:x^M=C*A) (mp:0<M) (room:(M:ℝ)*(4*D+16)+2≤C-D)
    (cert:∀v:ℕ→ℝ,(∀j,0<v j)→Monotone v→∑j∈Finset.range i,contact (a j*v j)≤C)
    (cap:totalMass a i≤C*A):
    ∃k∈Finset.range (M+1)×ˢFinset.range (⌈C⌉₊+2), serves a i M x C D k:=by
  have cn:=zero_le_one.trans C1
  by_cases cheap:past a i 1≤C-D
  · exact ⟨(M,0),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,Or.inl ⟨rfl,cheap⟩⟩
  · let g j:=past a i (1/x^j)
    have first:C-D<g 0:=by simpa [g] using lt_of_not_ge cheap
    have ca:0<C*A:=by positivity
    have last:g M≤2:=by
      dsimp only [g];rw [top]
      have ub:=full_upper nn (t:=i) (by positivity : 0≤1/(C*A))
      calc _≤_:=ub
           _≤2*(C*A)*(1/(C*A)):=by gcongr
           _=2:=by field_simp
    obtain ⟨j,hj,jump⟩:=jumps g mp first last room
    let p:=⌈g (j+1)⌉₊+1
    have low:=past_cap (U:=1/x^(j+1)) cn cert
    have high:=past_cap (U:=1/x^j) cn cert
    have pLow:g (j+1)≤(p:ℝ):=by dsimp only [p];push_cast;linarith only [Nat.le_ceil (g (j+1))]
    have pHigh:(p:ℝ)≤g (j+1)+2:=by dsimp only [p];push_cast;linarith only [Nat.ceil_lt_add_one low.1]
    have pBound:p<⌈C⌉₊+2:=by
      dsimp only [p];have h:=Nat.ceil_mono low.2;change ⌈g (j+1)⌉₊≤⌈C⌉₊ at h;omega
    refine ⟨(j,p),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr pBound⟩,Or.inr ⟨hj,?_,?_,?_,?_⟩⟩
    · dsimp [p];push_cast;have := Nat.cast_nonneg (α:=ℝ) ⌈g (j+1)⌉₊;linarith
    · have topFee:g j≤C:=high.2
      linarith only [topFee,jump,pHigh,D1]
    · change past a i (1/(x^j*x))≤(p:ℝ);simpa only [g,pow_succ] using pLow
    · change (p:ℝ)+2*D+10≤g j;linarith only [jump,pHigh,D1]
end
end LogisticRenewal.MassCells

namespace LogisticRenewal.MassCells
open LogisticRenewal.Motif LogisticRenewal.Thermal LogisticRenewal.Isotonic
open LongTails.Proofs.SeparableLogisticIsotonic CutTree
noncomputable section
lemma fiber_bound {a:ℕ→ℝ} (one:∀i,1≤a i) {N M:ℕ} {A C D x L:ℝ}
    (A1:1≤A) (C1:1≤C) (x1:1≤x) (D1:1≤D) (price:1≤C-D) (top:x^M=C*A)
    (lp:1≤L) (liquid:x≤L*W x D) (cap:totalMass a N≤C*A) (size:∀i<N,a i≤A)
    (cert:∀j≤N,∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→∑i∈Finset.range j,contact (a i*v i)≤C)
    (k:ℕ×ℕ) (E:Finset ℕ) (inside:∀i∈E,i≤N) (served:∀i∈E,serves a i M x C D k):
    (E.card:ℝ)≤16*L*W (2*(C+4)^4*C*A) (C-D):=by
  classical
  have nn i:0≤a i:=zero_le_one.trans (one i)
  have ca:0<C*A:=by positivity
  have ample:C*A≤2*(C+4)^4*C*A:=by
    have q:1≤(C+4)^4:=one_le_pow₀ (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right (show 1≤2*(C+4)^4 by linarith) ca.le,mul_assoc (2*(C+4)^4) C A]
  have w1:1≤W (C*A) (C-D):=Nat.one_le_cast.mpr (Balance.one (one_le_mul_of_one_le_of_one_le C1 A1) price)
  have w2:=mono ca ample (zero_le_one.trans price) (le_refl (C-D))
  by_cases empty:E=∅
  · rw [empty,Finset.card_empty,Nat.cast_zero];exact mul_nonneg (by positivity) (Nat.cast_nonneg _)
  obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr empty
  by_cases last:k.1=M
  · have h:=coarse_bins nn (U:=1) zero_lt_one ca (zero_le_one.trans price) (by simpa only [mul_one] using cap) E inside (fun j hj=>by
      simpa only [div_one] using (served j hj).resolve_right (fun h=>by have h':=h.1;omega) |>.2)
    rw [Finset.card_image_of_injective _ (bucket_one one).injective] at h
    have b:(E.card:ℝ)≤2*(W (C*A) (C-D)+1):=by dsimp only [W];exact_mod_cast h
    calc _≤_:=b
         _≤4*W (2*(C+4)^4*C*A) (C-D):=by linarith only [w1,w2]
         _≤_:=by have wn:0≤W (2*(C+4)^4*C*A) (C-D):=Nat.cast_nonneg _;gcongr;linarith
  · have expc j (hj:j∈E):= (served j hj).resolve_left (fun h=>last h.1)
    obtain ⟨jm,p1,room,_,_⟩:=expc _ hi
    let U:=x^k.1
    let R:=⌈x⌉₊
    have U1:1≤U:=one_le_pow₀ x1
    have up:=zero_lt_one.trans_le U1
    have xp:=zero_lt_one.trans_le x1
    have rx:x≤(R:ℝ):=Nat.le_ceil _
    have rp:0<R:=Nat.cast_pos.mp (xp.trans_le rx)
    have r2:(R:ℝ)≤2*x:=by dsimp only [R];linarith only [Nat.ceil_lt_add_one xp.le,x1]
    have span:U*x≤C*A:=by rw [←top];exact pow_succ x k.1 ▸ pow_le_pow_right₀ x1 (Nat.succ_le_of_lt jm)
    let X:=C*A/(U*x)
    have Xp:0<X:=div_pos ca (mul_pos up xp)
    have eq:X*(U*x)=C*A:=div_mul_cancel₀ _ (mul_pos up xp).ne'
    have cap':totalMass a N≤X*(U*R):=by
      calc _≤C*A:=cap
           _=X*(U*x):=eq.symm
           _≤_:=by gcongr
    have b:=count_cells one up rp Xp (zero_le_one.trans p1) size cert cap' E inside
      (fun i h=> (clipped_mono i (one_div_le_one_div_of_le (mul_pos up xp) (mul_le_mul_of_nonneg_left rx up.le))).trans (expc i h).2.2.2.1)
      (fun i h=>(expc i h).2.2.2.2)
    exact (Nat.cast_le.mpr b).trans (cell_pay C1 A1 U1 x1 D1 p1 room span rp r2 lp liquid)
end
end LogisticRenewal.MassCells

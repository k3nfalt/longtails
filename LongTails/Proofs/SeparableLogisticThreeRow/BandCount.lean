import LongTails.Proofs.SeparableLogisticThreeRow.GramOrbit
import LongTails.Proofs.SeparableLogisticTripleContacts

namespace LogisticThreeRow.Geometry
noncomputable section
open LongTails.Proofs.SeparableLogisticTriplePartition (Run)
variable (A:Orbit)
structure Window (A:Orbit) (K:ℕ) (θ μ τ C L U:ℝ) : Prop where
  cp : 0<C
  floor : ∀e:I≃I,1/C≤angle A e
  wp : W A≤C
  mp : 0<μ
  tn : 0≤θ
  hn : 0≤τ
  reserve : τ≤μ/64
  droplet : 128*θ≤μ/C
  one : 1≤L
  logCap : Real.log (1+2*U/μ)≤L
  tiny : 128*W A*τ≤1
  pos : ∀t≤2*K,1/2≤V A t
  cap : ∀t≤2*K,∀i,A.s t i≤U
  feas : ∀t<2*K,∀i,0≤A.s t i
  each : ∀t<2*K,μ≤∑i,A.q t i
  cold : ∀t<2*K,∀i,θ≤A.q t i → A.s t i≤τ
  dust : 16*θ≤μ/2
def mark (θ:ℝ) (j:ℕ) (i:I):Prop:=θ≤A.q (2*j) i ∨ θ≤A.q (2*j+1) i
open Classical in
def label (θ:ℝ) (j:ℕ):Option I:=if h:∃i,¬mark A θ j i then some (Classical.choose h) else none
lemma absent {θ:ℝ} {j:ℕ} {i:I} (h:label A θ j=some i):¬mark A θ j i:=by
  classical
  unfold label at h;split at h
  next yes=>exact Option.some.inj h ▸ Classical.choose_spec yes
  next=>contradiction
lemma all {θ:ℝ} {j:ℕ} (h:label A θ j=none):∀i,mark A θ j i:=by
  classical
  unfold label at h;split at h
  next=>contradiction
  next no=>push Not at no;exact no
lemma sight {K:ℕ} {θ μ τ C L U:ℝ} (D:Window A K θ μ τ C L U) {j:ℕ} (jk:j<K) {i:I}
    (m:mark A θ j i):∃h,2*j≤h ∧ h<2*j+2 ∧ A.s h i≤τ:=by
  obtain a|b:=m
  · exact ⟨_,le_rfl,by omega,D.cold _ (by omega) _ a⟩
  · exact ⟨_,by omega,by omega,D.cold _ (by omega) _ b⟩
lemma pairCap (e:I≃I) {j:ℕ} {τ:ℝ} (hits:∀a:I,a≠2 → ∃t,2*j≤t ∧ t<2*j+2 ∧ A.s t (e a)≤τ):
    pair A e (2*j)≤2*τ+2*(mass A (2*j+2)-mass A (2*j)):=by
  have each (a:I) (ha:a≠2):A.s (2*j) (e a)≤τ+(mass A (2*j+2)-mass A (2*j)):=by
    obtain ⟨t,lo,hi,v⟩:=hits a ha
    have d:=(abs_le.mp (drift A lo (e a))).1;linarith only [d,v,mm A hi.le]
  dsimp [pair];linarith only [each 0 (by decide),each 1 (by decide)]
lemma another {K:ℕ} {θ μ τ C L U:ℝ} (D:Window A K θ μ τ C L U) {j:ℕ} (jk:j<K) (e:I≃I) :
    mark A θ j (e 0) ∨ mark A θ j (e 1):=by
  by_contra! neg
  have a:=neg.1;have b:=neg.2
  simp only [mark,not_or,not_le] at a b
  let t:=2*j
  have lo:=D.each t (by dsimp [t];omega)
  have hi:=D.each (t+1) (by dsimp [t];omega)
  rw [perm e] at lo hi
  have q:θ≤A.q (t+1) (e 2):=by
    dsimp [t] at *;linarith only [hi,a.2,b.2,D.mp,D.dust]
  have touch:=D.cold (t+1) (by dsimp [t];omega) (e 2) q
  rw [A.step,perm e,A.diag,mul_one] at touch
  have ctr (k:I): -(A.q t (e k))≤A.q t (e k)*A.G (e k) (e 2):=by
    have h:=mul_le_mul_of_nonneg_left (abs_le.mp (A.corr (e k) (e 2))).1 (A.qn t (e k));linarith only [h]
  have okay:=D.feas t (by dsimp [t];omega) (e 2)
  dsimp [t] at *;linarith only [lo,a.1,b.1,ctr 0,ctr 1,touch,okay,D.reserve,D.mp,D.dust]
lemma rest {K:ℕ} {θ μ τ C L U:ℝ} (D:Window A K θ μ τ C L U) {j:ℕ} (jk:j<K)
    (e:I≃I) (off:¬mark A θ j (e 2)) :∀i:I,i≠2 → mark A θ j (e i):=by
  have h0:=another A D jk ((Equiv.swap (1:I) 2).trans e)
  have h1:=another A D jk ((Equiv.swap (0:I) 2).trans e)
  have ne : (Equiv.swap (1:I) 2) 0=0:=by decide
  have ne' : (Equiv.swap (0:I) 2) 1=1:=by decide
  simp only [Equiv.trans_apply,ne,ne',Equiv.swap_apply_left] at h0 h1
  intro i hi;fin_cases i
  · exact h0.resolve_right off
  · exact h1.resolve_left off
  · contradiction
lemma flipped (i:I):∃e:I≃I,e 2=i ∧ A.G (e 2) (e 0)≤A.G (e 2) (e 1):=by
  let p:=Equiv.swap (2:I) i
  have eq:p 2=i:=Equiv.swap_apply_left ..
  by_cases h:A.G (p 2) (p 0)≤A.G (p 2) (p 1)
  · exact ⟨p,eq,h⟩
  let e:=(Equiv.swap (0:I) 1).trans p
  have z:e 2=p 2:=by change p ((Equiv.swap (0:I) 1) 2)=_;rw [show (Equiv.swap (0:I) 1) 2=2 by decide]
  exact ⟨e,z.trans eq,by change A.G (e 2) (p ((Equiv.swap (0:I) 1) 0))≤A.G (e 2) (p ((Equiv.swap (0:I) 1) 1));rw [z,Equiv.swap_apply_left,Equiv.swap_apply_right];exact le_of_not_ge h⟩
lemma nextMark {K:ℕ} {θ μ τ C L U:ℝ} (D:Window A K θ μ τ C L U) {j:ℕ} (jk:j<K)
    {i:I} (diff:label A θ j≠some i):mark A θ j i:=by
  cases eq:label A θ j with
  | none=>exact all A eq i
  | some k=>
    obtain ⟨e,h,_⟩:=flipped A k
    have miss:=absent A eq
    obtain ⟨a,rfl⟩:=e.surjective i
    apply rest A D jk e (h ▸ miss) a
    rintro rfl;exact diff (eq.trans (congrArg some h.symm))
end
end LogisticThreeRow.Geometry

namespace LogisticThreeRow.Geometry
open LongTails.Proofs.SeparableLogisticTriplePartition (Run)
open LongTails.Proofs.SeparableLogisticPairGrowth
noncomputable section
variable (A:Orbit) {K:ℕ} {θ μ τ C L U:ℝ} (D:Window A K θ μ τ C L U)
lemma motion (e:I≃I) (s t:ℕ):
    pair A e t=pair A e s+angle A e*(mass A t-mass A s-bill A s t (e 2))+
      (A.G (e 2) (e 0)+A.G (e 2) (e 1))*bill A s t (e 2):=by
  have h0:=move A s t (e 0);have h1:=move A s t (e 1);have su:=total A s t
  rw [perm e] at h0 h1 su
  simp only [A.diag,mul_one] at h0 h1
  rw [A.sym (e 1) (e 0)] at h0
  dsimp only [pair,angle];rw [←su];linarith only [h0,h1]
include D
lemma block {j:ℕ} (jk:j<K) (e:I≃I) (off:¬mark A θ j (e 2)):
    (1+angle A e/4)*(pair A e (2*j)+μ)≤pair A e (2*j+2)+μ:=by
  let s:=2*j
  have hits:=rest A D jk e off
  have hlim:=pairCap A e (fun a h=>sight A D jk (hits a h))
  have fw:bill A s (s+2) (e 2)≤2*θ:=by
    simp only [mark,not_or,not_le] at off
    change cum A (s+1+1) (e 2)-cum A s (e 2)≤2*θ
    rw [more,more];dsimp only [s];linarith only [off.1,off.2]
  have tr:=mul_le_mul_of_nonneg_right (D.floor e) D.mp.le
  have inc:=D.each s (by dsimp [s];omega)
  rw [←ms] at inc
  apply LongTails.Proofs.SeparableLogisticPairGrowth.block (F:=bill A s (s+2) (e 2))
    (c₃:=A.G (e 2) (e 0)+A.G (e 2) (e 1))
  · exact (one_div_nonneg.mpr D.cp.le).trans (D.floor e)
  · dsimp only [angle];linarith only [(abs_le.mp (A.corr (e 0) (e 1))).2]
  · exact D.mp.le
  · exact D.reserve
  · exact bn A (by omega) _
  · rw [one_div,←div_eq_inv_mul] at tr;linarith only [D.droplet,fw,tr]
  · linarith only [(abs_le.mp (A.corr (e 2) (e 0))).1,(abs_le.mp (A.corr (e 2) (e 1))).1]
  · exact inc.trans (sub_le_sub_right (mm A (show s+1≤s+2 by omega)) _)
  · exact hlim
  · exact motion A e s (s+2)
lemma run {s k:ℕ} (e:I≃I) (room:s+k≤K) (r:Run (label A θ) s k (e 2)):
    angle A e*k≤8*L:=by
  by_cases k0:k=0
  · subst k;simp;linarith only [D.one]
  let Z (j:ℕ):=pair A e (2*(s+j))
  have g:0<angle A e:=(one_div_pos.mpr D.cp).trans_le (D.floor e)
  have g':angle A e≤2:=by unfold angle;linarith only [(abs_le.mp (A.corr (e 0) (e 1))).2]
  have z0:0≤Z 0:=by
    dsimp [Z,pair];exact add_nonneg (D.feas _ (by omega) _) (D.feas _ (by omega) _)
  have endCap:Z k≤2*U:=by
    dsimp [Z,pair];linarith only [D.cap (2*(s+k)) (by omega) (e 0),D.cap (2*(s+k)) (by omega) (e 1)]
  have each j (jk:j<k):(1+angle A e/4)*(Z j+μ)≤Z (j+1)+μ:=by
    dsimp only [Z];rw [show 2*(s+(j+1))=2*(s+j)+2 by omega]
    exact block A D (by omega) e (absent A (r j jk))
  have h:=run_length g g' D.mp Z z0 endCap each
  exact h.trans (mul_le_mul_of_nonneg_left D.logCap (by norm_num))
end
end LogisticThreeRow.Geometry

namespace LogisticThreeRow.Geometry
open LongTails.Proofs.SeparableLogisticTriplePartition (Run)
noncomputable section
variable (A:Orbit) {K:ℕ} {θ μ τ C L U:ℝ} (D:Window A K θ μ τ C L U)
include D
lemma full {s k:ℕ} (kp:0<k) (ht:s+k<K) (e:I≃I) (orient:A.G (e 2) (e 0)≤A.G (e 2) (e 1))
    (r:Run (label A θ) s k (e 2)) (diff:label A θ (s+k)≠some (e 2)):
    ((k+1:ℕ):ℝ)≤(128*W A*L)*(mass A (2*(s+k+1))-mass A (2*s)):=by
  let a:=2*s
  let t:=2*(s+k+1)
  have last:=sight A D ht (nextMark A D ht diff)
  have hits (j:ℕ) (jk:j<k) (i:I) (hi:i≠2):∃v,2*(s+j)≤v ∧ v<2*(s+j)+2 ∧ A.s v (e i)≤τ:=
    sight A D (by omega) (rest A D (by omega) e (absent A (r j jk)) i hi)
  have cov (i:I):∃v,a≤v ∧ v≤t ∧ A.s v i≤τ:=by
    obtain ⟨i,rfl⟩:=e.surjective i
    by_cases d:i=2
    · subst i;obtain ⟨v,lo,hi,h⟩:=last; exact ⟨v,by dsimp [a];omega,by dsimp [t];omega,h⟩
    · obtain ⟨v,lo,hi,h⟩:=hits 0 kp i d;exact ⟨v,by dsimp [a];omega,by dsimp [t];omega,h⟩
  have q:=complete A e τ L (s:=a) (t:=t) (k:=k) (by dsimp [a,t];omega) D.hn D.one D.tiny
    (fun j _ hj=>D.pos j (by dsimp [t] at hj;omega))
    (fun j _ hj=>D.feas j (by dsimp [t] at hj;omega)) orient cov
    (by obtain ⟨v,lo,hi,h⟩:=last; exact ⟨v,by dsimp [a];omega,by dsimp [t];omega,h⟩)
    (by intro j jk;change pair A e (2*s+2*j)≤2*τ+2*(mass A (2*s+2*(j+1))-mass A (2*s+2*j))
        rw [←Nat.mul_add,show 2*s+2*(j+1)=2*(s+j)+2 by omega];exact pairCap A e (hits j jk))
    (run A D e ht.le r) ((one_div_pos.mpr D.cp).trans_le (D.floor e))
  change ((k+1:ℕ):ℝ)≤128*W A*(mass A t-mass A a)*L at q
  linarith only [q]
lemma single {s:ℕ} (sk:s<K) (off:label A θ s=none):1≤(128*W A*L)*(mass A (2*(s+1))-mass A (2*s)):=by
  have c:=cover A (s:=2*s) (t:=2*(s+1)) (h:=τ) (fun i=>by
    obtain ⟨t,lo,hi,v⟩:=sight A D sk (all A off i);exact ⟨t,lo,by omega,v⟩)
  have d:=D.pos (2*s) (by omega)
  have gap:=sub_nonneg.mpr (mm A (show 2*s≤2*(s+1) by omega))
  have h:=mul_le_mul_of_nonneg_left D.one (mul_nonneg (weight A) gap)
  nlinarith only [c,d,D.tiny,h,mul_nonneg (weight A) gap]
lemma duration: (K:ℝ)≤128*W A*L*(mass A (2*K)-mass A 0)+8*C*L:=by
  let cost j:=mass A (2*j)
  have wp:=weight A
  have Lp:0≤L:=by linarith only [D.one]
  have z:=LongTails.Proofs.SeparableLogisticTriplePartition.length (label A θ) cost K
    (A:=128*W A*L) (U:=8*C*L) (by positivity) (by have c:=D.cp;positivity)
    (fun s sk h=>single A D sk h) (fun s k i kp lim r endr=>by
      obtain ⟨e,eq,order⟩:=flipped A i;subst i;exact full A D kp lim e order r endr)
    (fun s k i eq r=>by
      obtain ⟨e,ei,_⟩:=flipped A i;subst i
      have h:=run A D e eq.le r
      have lo:=mul_le_mul_of_nonneg_right (D.floor e) (Nat.cast_nonneg k (α:=ℝ))
      rw [one_div,←div_eq_inv_mul] at lo
      have b: (k:ℝ)/C≤8*L:=lo.trans h
      linarith only [(div_le_iff₀ D.cp).mp b])
    (fun _ _ h=>mm A (Nat.mul_le_mul_left 2 h)) 0 K (by omega)
  simpa [cost] using z
lemma short (budget:V A (2*K)-V A 0≤2) : (K:ℝ)≤264*C*L:=by
  have dp:= (gain A (Nat.zero_le (2*K))).trans budget
  have l0:0≤L:=by linarith only [D.one]
  nlinarith only [duration A D,mul_le_mul_of_nonneg_left dp (show 0≤128*W A*L by have h:=weight A;positivity),
    mul_le_mul_of_nonneg_right D.wp l0]
end
end LogisticThreeRow.Geometry

namespace LogisticThreeRow.Geometry
noncomputable section
variable (A:Orbit)
def scale (t:ℕ) (a:ℝ) (ap:0<a):Orbit where
  G:=A.G
  sym:=A.sym
  diag:=A.diag
  corr:=A.corr
  w:=A.w
  wn:=A.wn
  dual:=A.dual
  q j i:=A.q (t+j) i/a
  qn j i:=div_nonneg (A.qn _ _) ap.le
  s j i:=A.s (t+j) i/a
  step j i:=by
    rw [←Nat.add_assoc,A.step,add_div];congr 1;rw [Finset.sum_div]
    apply Finset.sum_congr rfl;intro k _;ring
lemma sv (s:ℕ) {a:ℝ} (ap:0<a) (j:ℕ):V (scale A s a ap) j=V A (s+j)/a:=by
  unfold V;rw [Finset.sum_div];apply Finset.sum_congr rfl;intro k _;change A.w k*(A.s _ _/a)=_/a;ring
structure Clean (A:Orbit) (N:ℕ) (θ μ τ C L U:ℝ) : Prop where
  cp : 0<C
  floor : ∀e:I≃I,1/C≤angle A e
  wp : W A≤C
  mp : 0<μ
  tn : 0≤θ
  hn : 0≤τ
  reserve : τ≤μ/64
  droplet : 128*θ≤μ/C
  one : 1≤L
  logCap : Real.log (1+2*U/μ)≤L
  tiny : 128*W A*τ≤μ
  cap : ∀t≤N,∀i,A.s t i≤U
  feas : ∀t<N,∀i,0≤A.s t i
  each : ∀t<N,μ≤∑i,A.q t i
  cold : ∀t<N,∀i,θ≤A.q t i → A.s t i≤τ
  dust : 16*θ≤μ/2
lemma band {j k N:ℕ} {θ μ τ C L U:ℝ} (D:Clean A N θ μ τ C L U) (room:j+2*k≤N)
    (paid:μ≤V A j) (same:V A (j+2*k)≤2*V A j): (k:ℝ)≤264*C*L:=by
  let v:=V A j
  have vp:0<v:=D.mp.trans_le paid
  let Z:=scale A j v vp
  have D':Window Z k (θ/v) (μ/v) (τ/v) C L (U/v):=by
    refine ⟨D.cp,D.floor,D.wp,div_pos D.mp vp,div_nonneg D.tn vp.le,div_nonneg D.hn vp.le,?_,?_,D.one,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · calc τ/v≤(μ/64)/v:=div_le_div_of_nonneg_right D.reserve vp.le
           _=_:=by ring
    · calc 128*(θ/v)=(128*θ)/v:=by ring
           _≤(μ/C)/v:=div_le_div_of_nonneg_right D.droplet vp.le
           _=_:=by ring
    · convert D.logCap using 3;field_simp [D.mp.ne',vp.ne']
    · change 128*W A*(τ/v)≤1
      rw [←mul_div_assoc,div_le_one vp];exact D.tiny.trans paid
    · intro t ht;rw [sv];apply (le_div_iff₀ vp).mpr
      have h:=vm A (Nat.le_add_right j t);change _≤V A (j+t);dsimp [v];linarith only [h,vp]
    · intro t ht i;exact div_le_div_of_nonneg_right (D.cap _ (by omega) i) vp.le
    · intro t ht i;exact div_nonneg (D.feas _ (by omega) i) vp.le
    · intro t ht;change μ/v≤∑i,A.q (j+t) i/v;rw [←Finset.sum_div];exact div_le_div_of_nonneg_right (D.each _ (by omega)) vp.le
    · intro t ht i h;exact div_le_div_of_nonneg_right (D.cold _ (by omega) i ((div_le_div_iff_of_pos_right vp).mp h)) vp.le
    · calc 16*(θ/v)=(16*θ)/v:=by ring
           _≤(μ/2)/v:=div_le_div_of_nonneg_right D.dust vp.le
           _=_:=by ring
  apply short Z D'
  dsimp only [Z];rw [sv,sv,Nat.add_zero,div_self vp.ne'];have h:V A (j+2*k)/v≤2:=(div_le_iff₀ vp).mpr same;linarith only [h]
lemma cleanCount {k J:ℕ} {θ μ τ C L U:ℝ} (D:Clean A (1+J*(2*k)) θ μ τ C L U)
    (gainCap:V A (1+J*(2*k))<2^J*μ) : (k:ℝ)≤264*C*L:=by
  let t j:=1+j*(2*k)
  have q0:0≤V A 0:=Finset.sum_nonneg fun i _=>mul_nonneg (A.wn i) (D.feas 0 (by omega) i)
  have inc:=D.each 0 (by omega)
  rw [←ms] at inc
  have v0:μ≤V A 1:=by linarith only [inc,gain A (show 0≤1 by decide),q0]
  have paid j:μ≤V A (t j):=v0.trans (vm A (by dsimp [t];omega))
  by_contra! bad
  have growth j (hj:j<J):2*V A (t j)<V A (t (j+1)):=by
    have eq:t (j+1)=t j+2*k:=by dsimp [t];ring
    rw [eq];by_contra! slow
    have fit:t j+2*k≤1+J*(2*k):=by rw [←eq];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
    exact (not_le_of_gt bad) (band A D fit (paid j) slow)
  have geometric j (hj:j≤J):(2:ℝ)^j*μ≤V A (t j):=by
    induction j with
    | zero=>simpa [t] using v0
    | succ i ih=>
      have prev:=ih (by omega);have next:=growth i (by omega);rw [pow_succ'];linarith only [prev,next]
  exact (not_le_of_gt gainCap) (geometric J le_rfl)
end
end LogisticThreeRow.Geometry

import LongTails.Proofs.SeparableLogisticIsotonic.CalendarLeafBounds
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarEuclid
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource
noncomputable section
open CalendarLeaf CalendarTrace LogisticRenewal.Motif LogisticRenewal.Motif.Ladder LogisticRenewal.Period LogisticRenewal.Thermal
open scoped RealInnerProductSpace

structure Piece (A C K r:ℝ) where
  n : ℕ
  E : Type
  [ng : NormedAddCommGroup E]
  [ip : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  trace : CalendarTrace.Trace (Label n) E
  valid : Shape trace A A K (1/2) (1-4/r)
  len : envelope A C≤trace.length

attribute [local instance] Piece.ng Piece.ip Piece.fd

lemma binaryRange {A C Q:ℝ} {J:ℕ} (a1:1≤A) (c0:0≤C) (qq:16≤Q)
    (range:6*((C+1)*A)≤(2:ℝ)^J) :3*((C+1)*A)<Q^(J+1):=by
  have qp:0<Q:=by linarith
  have ap:=zero_lt_one.trans_le a1
  rw [pow_succ]
  nlinarith only [range,pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) (by linarith only [qq]:2≤Q) J,
    mul_le_mul_of_nonneg_right qq (pow_nonneg qp.le J),mul_nonneg c0 ap.le,ap]

lemma makePiece {A C Q K r F P price:ℝ} {J:ℕ} (a1:1≤A) (c0:0≤C) (qq:16≤Q)
    (lo:A≤F) (top:F≤(C+1)*A) (M:Core (envelope A C+1) J F Q (3*F) P)
    (X₀:FiniteBank M.f (fun _=>1) 0 (M.N+1) price) (r64:64≤r) (k64:64≤K)
    (count:r^2*((C+2)*(J+1:ℝ))≤K) (heat:r^3*(1+Q)≤K) (large:8*(C+1)≤K)
    (axis:4*price≤K) : ∃B:Piece A C K r, ‖B.trace.axis‖^2=price/(1-8/r)^2:=by
  have rp:0<r:=by linarith only [r64]
  have kp:0<K:=by linarith only [k64]
  have ap:=zero_lt_one.trans_le a1
  obtain ⟨X,dim⟩:=euclidean X₀
  let : FiniteDimensional ℝ X.E:=dim
  let p(i:ℕ):=2*M.f i
  let Y:FiniteBank p (fun _=>1) 0 (M.N+1) price:=X.scaled 2 (by norm_num)
  let : FiniteDimensional ℝ Y.E:=dim
  let α:=1-8/r
  let δ:=1/r
  let G:=1/(r^3*(1+Q))
  have dp:0<δ:=one_div_pos.mpr rp
  have gp:0<G:=by dsimp only [G];positivity
  have g1:G≤1:=by
    dsimp only [G]
    apply (div_le_one (by positivity)).mpr
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [r64]:1≤r)) (by linarith only [qq])
  have al:1/2≤α:=by dsimp only [α];field_simp;linarith only [r64]
  have an:α≠0:=by linarith only [al]
  have dose(i):1≤p i:=by dsimp [p];linarith only [M.low i]
  have pp(i):0<p i:=zero_lt_one.trans_le (dose i)
  have ord(i):p (i+1)≤2*Q*p i:=by dsimp only [p];nlinarith only [M.next i]
  have maj:2*(∑i∈Finset.range M.N,p i)≤p M.N:=by dsimp only [p];rw [←Finset.mul_sum];linarith only [M.last]
  let D:=leaf Y α δ G an dp.le gp.le pp (fun _ _=>rfl) maj
  have prog:progress D D.length=8*F:=by
    rw [total D le_rfl]
    change ∑t∈Finset.range (M.N+1),p (CalendarLeaf.event M.N t)=_
    have eq: (∑t∈Finset.range (M.N+1),p (CalendarLeaf.event M.N t))=∑t∈Finset.range (M.N+1),p t:=by
      apply Finset.sum_congr rfl;intro t ht
      exact congrArg p (min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp ht)))
    rw [eq];dsimp only [p];rw [←Finset.mul_sum,M.mass];ring
  have cnt: ((M.N+1:ℕ):ℝ)≤((C+2)*(J+1:ℝ))*A:=by
    have sz:((M.N+1:ℕ):ℝ)≤((envelope A C:ℝ)+2)*(J+1:ℝ):=by exact_mod_cast M.size
    have ea:=Balance.cap (mul_nonneg ap.le c0)
    have Jp:0≤(J:ℝ)+1:=by positivity
    have co: (envelope A C:ℝ)+2≤(C+2)*A:=by linarith only [ea,a1]
    nlinarith only [sz,mul_le_mul_of_nonneg_right co Jp]
  have price_eq:‖D.axis‖^2=price/α^2:=cost Y α
  refine ⟨⟨M.N,Ambient Y.E M.N,D,?_,?_⟩,price_eq⟩
  · constructor
    · rw [prog];linarith only [lo,ap]
    · rw [prog];nlinarith only [top,mul_le_mul_of_nonneg_right large ap.le]
    · intro i;exact dose i
    · intro i;change 2*M.f i≤_
      nlinarith only [M.high i,top,mul_le_mul_of_nonneg_right large ap.le,mul_nonneg c0 ap.le,ap]
    · intro i;refine ⟨i,i.isLt,?_⟩;exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
    · rw [Fintype.card_fin]
      have rr:1≤r^2:=one_le_pow₀ (by linarith only [r64]:1≤r)
      have h:0≤(C+2)*(J+1:ℝ):=by positivity
      nlinarith only [cnt,mul_le_mul_of_nonneg_right count ap.le,mul_le_mul_of_nonneg_right rr (mul_nonneg h ap.le)]
    · intro i;exact thermal_cost Y r64 (by linarith only [qq]) dose ord (fun _ _=>rfl) i
    · rw [price_eq]
      apply (div_le_iff₀ (sq_pos_of_ne_zero an)).mpr
      nlinarith only [axis,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1/2) al 2) kp.le]
    · exact one_div_le_one_div_of_le (by positivity) heat
    · rw [prog];change (8*F)^2≤K*(α^2*(p M.N)^2/2)
      have f0:=ap.trans_le lo
      have endp:4*F≤p M.N:=by dsimp only [p];linarith only [M.major]
      have m:=mul_le_mul (pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1/2) al 2) (pow_le_pow_left₀ (by positivity : 0≤4*F) endp 2) (sq_nonneg _) (sq_nonneg α)
      nlinarith only [m,mul_le_mul_of_nonneg_right k64 (mul_nonneg (sq_nonneg α) (sq_nonneg (p M.N)))]
    · intro i;change -(_*(A/A))≤⟪pos Y α δ G i,row Y α δ G i⟫ ∧ ⟪pos Y α δ G i,row Y α δ G i⟫≤0
      rw [div_self ap.ne',mul_one,threshold_value Y gp.le pp]
      split <;> constructor <;> linarith only [g1,gp.le,k64]
    · have cal:=interpolate Y α δ G an dp gp.le pp (fun _ _=>rfl) maj
      constructor
      intro x z zn xz
      obtain ⟨y,rd,ort,norm⟩:=cal.interpolate x z zn xz
      refine ⟨y,rd,ort,norm.trans (mul_le_mul_of_nonneg_right ?_ zn)⟩
      change Real.sqrt ((M.N:ℝ)+1)/(1/r)≤K*Real.sqrt A
      rw [div_div_eq_mul_div,div_one]
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt ap.le]
      push_cast at cnt
      have kk:K≤K^2:=by nlinarith only [k64,mul_nonneg (sub_nonneg.mpr (by linarith only [k64]:1≤K)) kp.le]
      nlinarith only [mul_le_mul_of_nonneg_right cnt (sq_nonneg r),mul_le_mul_of_nonneg_right count ap.le,mul_le_mul_of_nonneg_right kk ap.le]
  · change envelope A C≤M.N+1;have := M.length;omega

lemma atom {A C K r Q:ℝ} {J:ℕ} (a1:1≤A) (c0:0≤C) (qq:16≤Q) (cq:C+1≤Q)
    (range:6*((C+1)*A)≤(2:ℝ)^J) (r64:64≤r) (k64:64≤K)
    (count:r^2*((C+2)*(J+1:ℝ))≤K) (heat:r^3*(1+Q)≤K) (large:8*(C+1)≤K)
    (axis:4*(C+1+4+cheapestRadix (C+1+4) J)≤K) : ∃B:Piece A C K r, ‖B.trace.axis‖^2=(C+1+4+cheapestRadix (C+1+4) J)/(1-8/r)^2:=by
  have cap:=binaryRange a1 c0 qq range
  obtain ⟨F,lo,top,M⟩:= (source a1 c0 qq cq cap).some
  obtain ⟨X₀⟩:=economical_bank M.f (fun _=>1) (fun i=>by linarith only [M.low i]) (fun _=>by norm_num)
    (C:=C+1+4) (by linarith only [c0]) (m:=1/2) (by norm_num) 0 (M.N+1) J (Nat.zero_lt_succ _) M.fee (fun i _=>by
      rw [Nat.zero_add];exact ⟨M.low i,by linarith only [M.high i,top,range]⟩)
  exact makePiece a1 c0 qq lo top M X₀ r64 k64 count heat large axis

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource

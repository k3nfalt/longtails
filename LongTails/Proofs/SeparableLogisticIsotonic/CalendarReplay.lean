import LongTails.Proofs.SeparableLogisticIsotonic.CalendarFrame
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarFrame
noncomputable section
open CalendarTrace CalendarLaunch LogisticRenewal.Motif CalendarHelper SeparableLogisticPhysicalInverse
open scoped RealInnerProductSpace
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma replay (A:Trace I E) (w:E) (m s:I→ℝ) {B Q G b c:ℝ} (BQ:0<B) (qp:128≤Q)
    (size:∀i,1/8≤‖A.row i‖ ∧ ‖A.row i‖≤1) (eq:‖A.axis‖^2+b^2=c) (cp:1≤c) (bp:4≤b)
    (normalCost:‖normal A.axis b‖≤Q) (ort:⟪w,A.axis⟫=0) (wn:‖w‖≤Q/64) (traceCost:progress A A.length≤Q/64)
    (counts:(∑i,m i)+2*B≤Q/64) (hp:∀i,0<m i)
    (bias:Reads A w (fun i=>s i-A.threshold i)) (sn:∀i,0≤s i)
    (hit:∀i,m i*Real.sigmoid (-(s i))=A.dose i) (large:∀i,2048≤A.dose i)
    (gap:G≤A.gap) (cool:G≤Q/32) (pad:G*c≤Q/4*b)
    (thermal:256*((A.length:ℝ)+1)*(Q*Real.exp (-G))≤1):
    let x:=vec A b c
    let M:=mass m B
    ∃v:CalendarLaunch.Space E,‖correction x M Q v‖≤1 ∧ 1≤⟪normal A.axis b,correction x M Q v⟫ ∧
      ∀k<A.length, A.dose (A.event k)/2 ≤ m (A.event k)*Real.sigmoid
        (-⟪(forward (rows x M Q v) (weights M Q))^[k+1] 0,x (.inl (A.event k))⟫):=by
  intro x M
  let o:=site A w Q
  let j(k:ℕ):I⊕Bool:=.inl (A.event k)
  let tail:=Q*Real.exp (-G)
  let δ:=2*tail
  have q0:0<Q:=by linarith only [qp]
  have tp:0<tail:=mul_pos q0 (Real.exp_pos _)
  have dn:0≤δ:=by dsimp only [δ];positivity
  have tcost:64*((A.length:ℝ)+1)*δ≤1:=by change _*(2*(Q*Real.exp (-G)))≤_;nlinarith only [thermal,mul_nonneg (show 0≤(A.length:ℝ)+1 by positivity) tp.le]
  have tube:2*(A.length:ℝ)*δ≤1/32:=by nlinarith only [tcost,dn]
  have prep:=endows A b c (fun i=>(size i).2) eq cp bp
  have warm:=launch x M w A.axis qp bp normalCost (by rw [real_inner_comm];exact ort) wn
    (fun i=>by cases i with | inl i=>exact (hp i).le | inr _=>exact BQ.le) prep.1
    (by rw [show (∑i,M i)=(∑i,m i)+2*B from massSum m B];exact counts) (fun i=>(prep.2.1 i).2)
  have hm(i):0<M i:=by cases i with | inl i=>exact hp i | inr _=>exact BQ
  have o0:o 0=raised w Q:=by simp only [o,site,A.origin,add_zero]
  have normP {k:ℕ} (hk:k≤A.length):‖A.pos k‖≤Q/64:=(normPos A (fun i=>(size i).2) hk).trans ((extent A hk).2.trans traceCost)
  have act(k:ℕ)(hk:k<A.length):grad x M (o k) (j k)=A.dose (A.event k):=by
    change m _*Real.sigmoid (-⟪site _ _ _ _,vec _ _ _ (.inl _)⟫)=_
    rw [score A w Q b c s bias hk,hit]
  have parts(k:ℕ)(hk:k<A.length): (∑i∈Finset.univ.erase (j k),curvature x M (o k) i)≤tail ∧
      ‖forward x M (o k)-o (k+1)‖≤tail:=by
    rw [show o (k+1)=o k+A.dose (A.event k) • x (j k) from move A w Q b c hk]
    apply CalendarOrbit.tails x M (o k) (j k) hm prep.1 _ _ (act k hk)
    · rw [show (∑i,M i)=(∑i,m i)+2*B from massSum m B];linarith only [counts,q0.le]
    · exact cold A w Q b c s bias sn ort gap (by linarith only [cool,q0.le]) (zero_lt_one.trans_le cp) pad hk
  obtain ⟨v,near,unit,follow⟩:=calibrated x M Q A.length o j dn dn q0 hm prep.1 tcost tcost
    (by rw [o0];have coeff:2/Q≤1:=(div_le_one q0).mpr (by linarith only [qp])
        nlinarith only [warm.1,mul_le_mul coeff tube (by positivity : 0≤2*(A.length:ℝ)*δ) (by norm_num : (0:ℝ)≤1)])
    (A:=G) (K:=tail) (fun k hk=>by
      rw [o0]
      have base:=warm.2.1 (A.pos k) (normP hk.le)
      have bounded:‖o k‖≤Q/2:=by
        have norm:‖o k‖≤‖w+A.pos k‖+Q/4:=raised_norm (w+A.pos k) q0.le
        linarith only [norm,wn,norm_add_le w (A.pos k),normP hk.le,q0.le]
      have cf:0≤2/Q:=by positivity
      have mult:=mul_le_mul_of_nonneg_right bounded (mul_nonneg cf (mul_nonneg (by positivity : 0≤2*(A.length:ℝ)) dn))
      have cancel:(Q/2)*((2/Q)*(2*(A.length:ℝ)*δ))=2*(A.length:ℝ)*δ:=by field_simp
      rw [cancel] at mult
      change _≤⟪raised (w+A.pos k) Q,_⟫
      linarith only [mult,tube,qp,cool,base])
    le_rfl (fun k hk=>by
      apply CalendarOrbit.hot x M (o k) (j k) _ (act k hk) (large _) _
      · change 0≤⟪site _ _ _ _,vec _ _ _ (.inl _)⟫;rw [score A w Q b c s bias hk];exact sn _
      · exact (size _).1.trans_eq (prep.2.2 _).symm)
    (fun k hk=>by change _+tail≤2*tail;linarith only [(parts k hk).1])
    (fun k hk=>by change _+tail≤2*tail;linarith only [(parts k hk).2])
  rw [o0] at near
  refine ⟨v,unit,warm.2.2 v (near.trans tube),fun k hk=>?_⟩
  have tracked:=follow k hk.le
  have count:((A.length-k:ℕ):ℝ)≤A.length:=(Nat.cast_le (α:=ℝ)).mpr (Nat.sub_le ..)
  have safe:=tracked.trans (show 2*((A.length-k:ℕ):ℝ)*δ≤1/32 by nlinarith only [tube,mul_le_mul_of_nonneg_right count dn])
  have win:=CalendarOrbit.near x (o k) (j k) _ safe (prep.1 _)
  have sub:=mul_le_mul_of_nonneg_left win (hp (A.event k)).le
  have act_k : m (A.event k)*Real.sigmoid (-⟪o k,x (j k)⟫)=A.dose (A.event k):=act k hk
  nlinarith only [sub,act_k]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarFrame

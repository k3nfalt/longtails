import LongTails.Proofs.SeparableLogisticNestedPair.JointShooting

namespace LongTails.Proofs.SeparableLogisticNestedPair.LaunchContraction
open scoped BigOperators

lemma regular_decay {q δ b t:ℝ} {J:ℕ} {a:Block} {out:Scores} (qn:0≤q) (qu:q≤1)
    (bn:0≤b) (dp:0<δ) (tn:0≤t) (nn:0≤out.p ∧ 0≤out.m)
    (pos:0≤a.dose) (du:a.dose≤13*δ) (normal:a.reset=none)
    (thin:(q^2)^J≤1/1024) (lo:∀i,0≤a.left i ∧ 0≤a.right i)
    (hi:∀i,a.left i≤t ∧ a.right i≤t) (heat:t≤b*δ/4) :
    Y q (rewind q b a out J)≤(Y q out)/2+b*δ := by
  have lim:=(SeparableLogisticNestedPair.range qn qu tn (shift (b*a.dose) out) _ _ lo hi J).2
  have rp:0≤(q^2)^J:=pow_nonneg (sq_nonneg _) _
  have rr:0≤Y q out:=add_nonneg nn.2 (mul_nonneg qn nn.1)
  have sh : Y q (shift (b*a.dose) out)≤Y q out+26*(b*δ):=by
    dsimp only [Y,shift]
    nlinarith only [mul_le_mul_of_nonneg_left du bn,
      mul_le_mul_of_nonneg_right qu (mul_nonneg bn pos)]
  have g:=mul_le_mul thin sh (by dsimp [Y,shift]; positivity [nn.1,nn.2])
    (by norm_num : (0:ℝ)≤1/1024)
  dsimp only [rewind,entered];rw [normal]
  nlinarith only [lim,g,rr,heat,mul_nonneg tn rp,mul_nonneg bn dp.le]

lemma small_slot {Y:ℕ→ℝ} {p:ℕ} {b δ:ℝ} (bn:0<b) (fit:2≤(p:ℝ)*δ)
    (start:Y 0≤b/64) (finish:0≤Y p)
    (step:∀i<p,Y (i+1)≤Y i/2+b*δ) : ∃i<p,Y i≤4*b*δ := by
  by_contra! h
  have dec (i:ℕ) (hi:i≤p) : Y i≤Y 0-i*(b*δ) := by
    induction i with
    | zero => simp
    | succ i ih => have a:=ih (by omega);push_cast;linarith only [step i (by omega),a,h i (by omega)]
  have end':=dec p le_rfl
  nlinarith only [end',finish,start,mul_le_mul_of_nonneg_left fit bn.le,bn]

open SeparableLogisticMixedPivots (lower)
open ExpandedClock (rankRow rankFirst)

lemma pair_small {K P J : ℕ} {w:Model K P J} {τ t:ℝ} (W:w.Windows τ t) (k:Fin K) (s:Fin (2*P)) :
    (w.block k s).dose≤13*w.δ := by
  let G:=w.gates.source
  let f:=SeparableLogisticShiftedScale.frame w.δ w.r G.β G.κ
  let i:=rankRow s
  have Q:=(SeparableLogisticShiftedStages.invariants W.scale W.time W.fit.core.1 W.fit.core.2.1
    W.fit.core.2.2.1 G.inputs W.fit.core.2.2.2 k k.isLt.le).2
  have C:=(W.scale.bounds W.fit.core.1 W.fit.core.2.1).1
  have a0:0≤1-w.δ:=by linarith only [W.scale.tiny]
  have au:(1-w.δ)^2≤1:=by nlinarith only [mul_nonneg W.scale.pos.le (show 0≤2-w.δ by linarith only [a0])]
  have d:=mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (sq_nonneg _) au i.isLt.le) W.scale.pos.le
  have ang : f.a=1-w.δ := rfl
  have lim : 100*τ≤(f.a^2)^(i:ℕ)*w.δ := by rw [ang]; exact W.time.floor.trans d
  have bounds:=C.pair_bounds Q (W.fit.core.2.2.2 k) (by linarith only [W.time.small,W.scale.pos]) i lim
  change (if rankFirst s then _ else _)≤13*w.δ
  split
  · exact bounds.2.1.2
  · exact bounds.1.2.trans (by linarith only [W.scale.pos])

lemma last {K P J:ℕ} {w:Model K P J} {τ t:ℝ} (W:w.Windows τ t) (k:Fin K)
    (fit:2≤(P:ℝ)*w.δ) :
    let v:=w.after ((k.val+1)*(2*P))
    v.p≤8*w.b*w.δ ∧ v.m≤4*w.b*w.δ := by
  have pp:0<P:=by
    by_contra! h
    have n : (P:ℝ)=0:=by exact_mod_cast Nat.le_zero.mp h
    rw [n] at fit
    norm_num at fit
  let A:=k.val*(2*P)+1
  let u:=fun i:ℕ=>Y w.q (w.after (A+i))
  have ql:1/2≤w.q:=by dsimp [Model.q];linarith only [W.ku]
  have qu:w.q≤1:=by dsimp [Model.q];linarith only [W.kp]
  have qn:0≤w.q:=by linarith only [ql]
  have ix (i:ℕ) (bound:i≤2*P-1) : A+i≤K*(2*P):=by
    have r:=Nat.mul_le_mul_right (2*P) (show k.val+1≤K from k.isLt)
    dsimp [A];rw [Nat.add_mul,Nat.one_mul] at r;omega
  have p0:=Model.chart_at W (A+0) (ix 0 (by omega))
  have p1:=Model.chart_at W (A+P) (ix P (by omega))
  have st:u 0≤w.b/64:=by
    change _+w.q*_≤_;have h:=mul_le_mul_of_nonneg_right qu p0.1
    have m:=p0.2.2;dsimp only [mass] at m;linarith only [h,m]
  have fin:0≤u P:=add_nonneg p1.2.1 (mul_nonneg qn p1.1)
  have valid (s:Fin (2*P)) : BlockOK (lower w.δ P) t (w.block k s):=by
    have o:=blocks_good W.scale W.time w.gates W.fit W.tiny (blockNo k s) (Model.block_lt k s)
    rwa [at_no] at o
  have norm (s:Fin (2*P)) (nz:s.val≠0) : (w.block k s).reset=none:=by
    change (if s.val=0 then _ else _)=_;rw [ite_eq_right nz]
  have m : lower w.δ P ≤ w.δ := by
    have c0:=show 0≤1-w.δ by linarith only [W.scale.tiny]
    have ch:=pow_le_one₀ (sq_nonneg (1-w.δ)) (pow_le_one₀ c0 (by linarith only [W.scale.pos]) (n:=2)) (n:=P)
    dsimp only [lower]; nlinarith only [mul_le_mul_of_nonneg_right ch W.scale.pos.le,W.scale.pos]
  have heat: t≤w.b*w.δ/4 := by linarith only [W.heat,W.tiny,mul_le_mul_of_nonneg_left m W.bp.le]
  have step (i:ℕ) (bound:i<2*P-1) : u (i+1)≤u i/2+w.b*w.δ:=by
    let s:Fin (2*P):=⟨1+i,by omega⟩
    have eq:blockNo k s=A+i:=by dsimp [s,blockNo,A];omega
    have base:=Model.chart_at W (A+i) (ix i bound.le)
    have chain:=block_chain w.δ w.r w.a w.q w.b w.gates k s
    change w.after (blockNo k s+1)=rewind w.q w.b (w.block k s) (w.after (blockNo k s)) J at chain
    rw [eq] at chain
    change Y w.q (w.after (A+(i+1)))≤_
    rw [←Nat.add_assoc,chain]
    exact regular_decay qn qu W.bp.le W.scale.pos W.tiny ⟨base.1,base.2.1⟩
      (W.positive.le.trans (valid s).tlo) (pair_small W k s) (norm s (by dsimp [s];omega))
      W.depth.2 (valid s).lo (valid s).hi heat
  obtain ⟨i,ib,si⟩:=small_slot W.bp fit st fin (fun j hj=>step j (by omega))
  have remain (d:ℕ) (hd:i+d≤2*P-1) : u (i+d)≤4*w.b*w.δ := by
    induction d with
    | zero => simpa using si
    | succ d ih =>
      have z:=step (i+d) (by omega)
      have l:=ih (by omega)
      rw [Nat.add_succ]
      nlinarith only [z,l,mul_nonneg W.bp.le W.scale.pos.le]
  have le:i≤2*P-1:=by omega
  have cap:=remain (2*P-1-i) (by omega)
  rw [Nat.add_sub_of_le le] at cap
  change Y w.q (w.after (A+(2*P-1)))≤_ at cap
  have eq:A+(2*P-1)=(k.val+1)*(2*P):=by
    dsimp only [A]; rw [Nat.add_mul,Nat.one_mul];omega
  have ch:=Model.chart_at W _ (ix (2*P-1) le_rfl)
  rw [eq] at ch cap
  dsimp only [Y] at cap
  exact ⟨by linarith only [cap,ch.2.1,mul_le_mul_of_nonneg_right ql ch.1],
    by linarith only [cap,mul_nonneg qn ch.1]⟩

lemma launch {K P J:ℕ} {w:Model K P J} {τ t:ℝ} (W:w.Windows τ t)
    (fit:2≤(P:ℝ)*w.δ) (M:ℝ) (mp:0<M) (small:M*w.δ≤1/800) :
    let v:=w.after (K*(2*P))
    v.p/w.b≤1/(100*M) ∧ v.m/w.b≤1/(100*M) := by
  cases K with
  | zero =>
    simp [Model.after, afterBlock, history, mp.le]
  | succ K =>
    have h:=last W (⟨K,Nat.lt_succ_self K⟩:Fin (K+1)) fit
    change _≤8*w.b*w.δ ∧ _≤4*w.b*w.δ at h
    have x:8*w.δ≤1/(100*M):=(le_div_iff₀ (by positivity)).mpr (by nlinarith only [small])
    have a:4*w.δ≤1/(100*M):=le_trans (by linarith only [W.scale.pos]) x
    exact ⟨le_trans ((div_le_iff₀ W.bp).mpr (by linarith only [h.1])) x,
      le_trans ((div_le_iff₀ W.bp).mpr (by linarith only [h.2])) a⟩

lemma feedback {K P:ℕ} {δ r c B τ Q M:ℝ} {N:ℤ} (burn:ℕ)
    (S:Shooting.Scales δ r N c τ Q P K) (x:Shooting.Controls K P τ c Q)
    (fit:2≤(P:ℝ)*δ) (mp:0<M) (sub:8*M≤N) :
    Shooting.feedback δ r c B N burn x (.inl 3)≤1/(100*M) ∧
      Shooting.feedback δ r c B N burn x (.inl 4)≤1/(100*M) := by
  have small:M*δ≤1/800:=by
    nlinarith only [mul_le_mul_of_nonneg_right sub S.core.pos.le,S.core.normal,S.core.pos]
  exact launch (Shooting.tuned S x) fit M mp small

end LongTails.Proofs.SeparableLogisticNestedPair.LaunchContraction

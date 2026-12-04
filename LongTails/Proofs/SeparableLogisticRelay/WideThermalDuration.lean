import LongTails.Proofs.SeparableLogisticRelay.WideThermalPath

namespace LogisticUniformCollision.Balanced.Wide

open Real Replay

noncomputable def duration (β δ:ℝ):ℕ:=⌊log β/(1000*δ)⌋₊

lemma duration_bound {β δ B:ℝ} (dp:0<δ) (du:δ≤1/100) (ht:2000≤log β) (bp:0<β)
    (scale:B*δ=β) :
    let K:=duration β δ
    1≤δ*(K:ℝ) ∧ (K:ℝ)≤B/100 ∧ log β/(2000*δ)≤(K:ℝ) ∧ (1+50*δ)^K≤β/100:=by
  intro K
  have z:0≤log β/(1000*δ):=div_nonneg (by linarith only [ht]) (by positivity)
  have low:log β/(1000*δ)<(K:ℝ)+1:=Nat.lt_floor_add_one _
  have top:(K:ℝ)≤log β/(1000*δ):=Nat.floor_le z
  have kp:= (lt_div_iff₀ (by positivity : 0<1000*δ)).2 (by linarith only [ht,du]:1*(1000*δ)<log β)
  have lo:log β<((K:ℝ)+1)*(1000*δ):=(div_lt_iff₀ (by positivity)).mp low
  have hi:(K:ℝ)*(1000*δ)≤log β:=(le_div_iff₀ (by positivity)).mp top
  have ex:exp (log β/2)≤β/100:=by
    have a:100≤exp (log β/2):=by linarith only [ht,add_one_le_exp (log β/2)]
    have eq:exp (log β/2)*exp (log β/2)=β:=by rw [←exp_add,show log β/2+log β/2=log β by ring,exp_log bp]
    nlinarith only [eq,mul_le_mul_of_nonneg_right a (exp_pos (log β/2)).le]
  refine ⟨by nlinarith only [lo,du,ht],?_,(div_le_iff₀ (by positivity)).mpr (by nlinarith only [lo,du,ht]),?_⟩
  · apply (mul_le_mul_iff_left₀ dp).mp;nlinarith only [hi,log_le_sub_one_of_pos bp,scale,bp]
  · have e:1+50*δ≤exp (50*δ):=by linarith only [add_one_le_exp (50*δ)]
    apply (pow_le_pow_left₀ (by positivity) e K).trans
    rw [←exp_nat_mul];apply (exp_le_exp.mpr ?_).trans ex
    nlinarith only [hi,ht]

lemma finish_height {B:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (k:f.k=4)
    (dp:0≤f.δ) (height:1/8≤w.h) (sp:0≤f.s) (start:0≤y f w B)
    (lg:100≤log B) (K:ℕ) (length:1≤f.δ*(K:ℝ))
    (order:∀ j ≤ K,y f w B≤y f (orbit B f w j) B ∧ y f (orbit B f w j) B≤y f (orbit B f w K) B)
    (path:∀ j ≤ K,|u f (orbit B f w j) B|≤width B (y f (orbit B f w j) B)):
    log B-100≤y f (orbit B f w K) B:=by
  let p:=orbit B f w
  by_contra! bad
  have top (j:ℕ) (l:j≤K):y f (p j) B≤log B:=by linarith only [(order j l).2,bad]
  have inc (j:ℕ) (l:j<K):(B*f.δ)/10^9≤U f (p (j+1)) B-U f (p j) B:=by
    have raw:=path j l.le
    change |u f (p j) B|≤16+2*max 0 (y f (p j) B-log B) at raw
    rw [max_eq_left (by linarith only [top j l.le]),mul_zero,add_zero] at raw
    rw [show p (j+1)=realStep B f (p j) from at_step B f w j]
    exact odds_gain b C k (height.trans (Replay.height f B w j sp).1) dp (start.trans (order j l.le).1)
      (top j l.le) (by linarith only [lg]) raw
  have sum (j:ℕ) (l:j≤K):((B*f.δ)/10^9)*j≤U f (p j) B:=by
    induction j with
    | zero=>simp only [Nat.cast_zero,mul_zero];exact (exp_pos _).le
    | succ j ih=>rw [Nat.cast_succ];nlinarith only [ih (by omega),inc j (by omega)]
  have bp:0<B:=by linarith only [b]
  have lower:B/(10:ℝ)^9≤U f (p K) B:=by nlinarith only [sum K le_rfl,mul_le_mul_of_nonneg_left length bp.le]
  have z:=log_le_log (div_pos bp (by norm_num)) lower
  change log (B/10^9)≤log (exp (y f (p K) B)) at z
  rw [log_exp,log_div bp.ne' (by norm_num),log_pow,Nat.cast_ofNat] at z
  change y f (p K) B<log B-100 at bad
  linarith only [z,bad,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)]

end LogisticUniformCollision.Balanced.Wide

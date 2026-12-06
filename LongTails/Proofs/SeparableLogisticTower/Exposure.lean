import LongTails.Proofs.SeparableLogisticNestedLifts.Chronology

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open StackClock SeparableLogisticNestedPair
noncomputable section

lemma propagated {D G:Schedule} {α a:ℝ} {C:ℕ}
    (A:Variable D α C) (B:Variable G a (C*(2*D.length))) (lp:0<D.length)
    (original:∀h<C,Y D.rate (D.endOfSweep h)≤2*(gain D*profile D h))
    (dates:∀h<C,∀i<2*D.length,G.weight (h*(2*D.length)+i)=fineMass D h i)
    {h i:ℕ} (hc:h<C) (ic:i<2*D.length):
    profile G (h*(2*D.length)+i)≤10*(1+6*gain D)*profile D h:=by
  let K:=2*D.length
  let s:=carry G
  let ρ:=carry D
  have sp:0≤s:=pow_nonneg (sq_nonneg _) _
  have su:s≤1/1024:=B.depth.2
  have rp':0≤ρ:=pow_nonneg (sq_nonneg _) _
  have memory (v:ℕ) (vc:v+1<C):ρ*profile D v≤profile D (v+1):=le_add_of_nonneg_right (A.pos _ vc)
  have weights (v:ℕ) (vc:v<C) (j:ℕ) (jc:j<K): fineMass D v j≤(1+6*gain D)*profile D v:=by
    have top:=A.amount_upper vc (show j/2<D.length by dsimp [K] at jc;omega) (original v vc) (decide (j%2=0))
    have pay:D.weight v≤profile D v:=le_add_of_nonneg_left (A.hist v vc.le)
    dsimp only [fineMass]
    split <;> nlinarith only [top,pay,A.pf v vc]
  have paid:s^K≤ρ/2:=by
    have p:=pow_le_pow_of_le_one sp (by linarith only [su]) (show 2≤K by dsimp [K];omega)
    have p':=pow_le_pow_left₀ sp su 2
    have r':1/2048≤ρ:=A.depth.1
    linarith only [p,p',r']
  have compare:s≤2*ρ:=by linarith only [su,A.depth.1]
  have profileBound:= (Filter.domination sp (by linarith only [su]) compare
    (show 0≤1+6*gain D by linarith only [A.gn]) K paid (profile D) C A.pf memory (fineMass D) weights).2 h hc i ic
  have bill:profile G (h*K+i)≤10*(1+6*gain D)*profile D h:=by
    dsimp only [profile]
    rw [block_index s G.weight (fineMass D) K C dates h i hc ic.le,dates h hc i ic]
    exact profileBound
  exact bill

lemma price_ratio {u v:Tilt} {S P Q k l:ℝ} (H:Hardware u k S P) (F:Hardware v l (S+1) Q)
    (sep:10^12*P≤Q):10^8*(10*(1+6*strength u k))*strength v l≤strength u k:=by
  let σ:=strength u k
  have pp:0<P:=by linarith only [H.price]
  have sp:0<S:=by linarith only [H.start]
  have qp:0<Q:=by linarith only [F.price]
  obtain ⟨_,_,_,_,_,low,high,_⟩:=H.rates
  obtain ⟨_,_,_,_,_,low',high',_⟩:=F.rates
  have p:1≤P*S:=one_le_mul_of_one_le_of_one_le (by linarith only [H.price]) (by linarith only [H.start])
  have small:σ≤4:=high.trans (div_le_self (by norm_num) p)
  have non:0≤strength v l:=(one_div_pos.mpr (by positivity)).le.trans low'
  have scaled:10^8*(10*(1+6*σ))*strength v l≤10^8*250*(4/(Q*(S+1))):=
    mul_le_mul (by linarith only [small]) high' non (by norm_num)
  have finance:10^8*250*(4/(Q*(S+1)))≤1/(2*(P*S)):=by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right sep sp.le,qp,mul_pos pp sp]
  exact scaled.trans (finance.trans low)

def signal (D:Schedule) (h:ℕ):=gain D*profile D h

lemma shrink {D G:Schedule} {α a:ℝ} {C:ℕ}
    (A:Variable D α C) (B:Variable G a (C*(2*D.length))) (lp:0<D.length)
    (original:∀h<C,Y D.rate (D.endOfSweep h)≤2*signal D h)
    (dates:∀h<C,∀i<2*D.length,G.weight (h*(2*D.length)+i)=fineMass D h i)
    {u v:Tilt} {S P Q k l:ℝ} (H:Hardware u k S P) (F:Hardware v l (S+1) Q)
    (sep:10^12*P≤Q) (first:gain D=strength u k) (second:gain G=strength v l)
    {h i:ℕ} (hc:h<C) (ic:i<2*D.length):
    10^8*signal G (h*(2*D.length)+i)≤signal D h:=by
  have hist:=propagated A B lp original dates hc ic
  have bill:=price_ratio H F sep
  rw [←first,←second] at bill
  dsimp only [signal]
  nlinarith only [mul_le_mul_of_nonneg_left hist (show 0≤10^8*gain G by positivity [B.gn]),
    mul_le_mul_of_nonneg_right bill (A.pf h hc)]

lemma inherited_group {f:ℕ→ℕ} {C K t:ℕ} (M:StrictMono f) (N:StrictMono (StackClock.next f K)) (kp:0<K)
    (ready:f 0≤t) (live:t<f C):
    let h:=oldBlock f C t
    let j:=stamp f C K t
    let F:=StackClock.next f K
    C*K-1-oldBlock F (C*K) j=(C-1-h)*K:=by
  intro h j F
  have g:=group ready live
  change h<C ∧ f h≤t ∧ t<f (h+1) at g
  let a:=h*K+(K-1)
  have top:=Nat.mul_le_mul_right K g.1
  rw [Nat.succ_mul] at top
  have ac:a<C*K:=by dsimp only [a];omega
  have last:K-1<K:=by omega
  have eq₁:F a=edge f K h+(K-1):=locate f h last
  have step:a+1=(h+1)*K:=by dsimp only [a];rw [Nat.succ_mul];omega
  have eq₂:F (a+1)=edge f K (h+1):=by rw [step];exact boundary _ _ _ kp
  have addr:j=edge f K h+K+(t-f h):=by
    have id:=Nine.stamp_at M g.1 K (t-f h) (by rw [Nat.add_sub_of_le g.2.1];exact g.2.2)
    rwa [Nat.add_sub_of_le g.2.1] at id
  have lo:F a≤j:=by rw [addr,eq₁];omega
  have hi:j<F (a+1):=by
    rw [addr,eq₂];dsimp only [edge];rw [Nat.succ_mul]
    omega
  rw [Nine.index_of_group N ac lo hi,show C*K-1-a=(C-1-h)*K+(K-1-(K-1)) from Nine.reverse_address g.1 last,Nat.sub_self,Nat.add_zero]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open StackClock SeparableLogisticNestedPair
noncomputable section

lemma unit_charge {u:Tilt} {k S P:ℝ} (H:Hardware u k S P) :
    0≤1-u.unit k ∧ 1-u.unit k≤1/P:=by
  obtain ⟨kp,ku,up,um,mean,_⟩:=H.rates
  have D:=distortion up.le um.le kp.le (by linarith only [ku]) mean
  have sp:0<S:=by linarith only [H.start]
  have pp:0<P:=by linarith only [H.price]
  have half:1/S≤1/2:=(div_le_div_iff₀ sp (by norm_num)).mpr (by linarith only [H.start])
  have small:=pow_le_pow_left₀ (one_div_pos.mpr sp).le half 2
  have fee: k*P≤2:=by have h:=(le_div_iff₀ (by positivity:0<100*P)).mp H.fee.2; linarith only [h]
  refine ⟨D.1,D.2.trans ?_⟩
  apply (le_div_iff₀ pp).mpr
  nlinarith only [mul_le_mul_of_nonneg_left small (mul_nonneg kp.le pp.le),fee]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open StackClock SeparableLogisticNestedPair
noncomputable section

lemma funding_contract {D G:Schedule} {α a:ℝ} {C:ℕ}
    (A:Variable D α C) (B:Variable G a (C*(2*D.length))) (lp:0<D.length)
    (original:∀h<C,Y D.rate (D.endOfSweep h)≤2*signal D h)
    (dates:∀h<C,∀i<2*D.length,G.weight (h*(2*D.length)+i)=fineMass D h i)
    {u v:Tilt} {S P Q k l:ℝ} (H:Hardware u k S P) (F:Hardware v l (S+1) Q)
    (sep:10^12*P≤Q) (first:gain D=strength u k) (second:gain G=strength v l)
    {h i:ℕ} (hc:h<C) (ic:i<2*D.length):
    let j:=h*(2*D.length)+i
    G.weight j+7*signal G j≤D.weight h+7*signal D h:=by
  intro j
  have contract:=shrink A B lp original dates H F sep first second hc ic
  change 10^8*signal G j≤signal D h at contract
  have pay:=A.amount_upper hc (show i/2<D.length by omega) (original h hc) (decide (i%2=0))
  have nn:=A.pos h hc
  have jp:j<C*(2*D.length):=by
    have bound:=Nat.mul_le_mul_right (2*D.length) hc
    rw [Nat.succ_mul] at bound
    dsimp only [j];omega
  have sn:0≤signal G j:=mul_nonneg B.gn (B.pf j jp)
  have old:G.weight j≤6*signal D h+D.weight h:=by
    rw [show G.weight j=fineMass D h i from dates h hc i ic]
    unfold fineMass
    change D.amount h (i/2) (decide (i%2=0))≤6*signal D h at pay
    split <;> linarith only [pay,nn]
  linarith only [old,contract,sn]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

namespace LongTails.Proofs.SeparableLogisticPairExtension.Envelope
open StackClock SeparableLogisticNestedPair
noncomputable section

lemma memory_depth {N m:ℕ} {P ρ:ℝ} (np:1≤N) (room:(12*m)^2≤N)
    (pp:0<P) (cap:P≤(N:ℝ)^6) (rp:0≤ρ) (ru:ρ≤1/1024):4*ρ^N*32≤1/P^m:=by
  let q:=N.sqrt
  have qm:12*m≤q:=Nat.le_sqrt'.mpr room
  have num: N≤(q+1)^2:=(Nat.lt_succ_sqrt' _).le
  have binary(i:ℕ):i+1≤2^i:=by
    induction i with
    | zero=>decide
    | succ i ih=>rw [pow_succ];omega
  have squares:(q+1)^2≤(2^q)^2:=Nat.pow_le_pow_left (binary _) 2
  have p:P≤((2:ℝ)^q)^(2*6):=by
    have sq:(N:ℝ)≤((2:ℝ)^q)^2:=by exact_mod_cast num.trans squares
    exact cap.trans (by rw [pow_mul];exact pow_le_pow_left₀ (Nat.cast_nonneg _) sq 6)
  have ex:q*(2*6)*m≤N:=by
    have m':=Nat.mul_le_mul_left q qm
    have sq:=Nat.sqrt_le N
    dsimp only [q] at *
    nlinarith only [m',sq]
  have price:P^m≤(2:ℝ)^N:=calc
    _≤(((2:ℝ)^q)^(2*6))^m:=pow_le_pow_left₀ pp.le p _
    _=(2:ℝ)^(q*(2*6)*m):=by simp only [pow_mul]
    _≤_:=pow_le_pow_right₀ (by norm_num) ex
  have gain:128≤(512:ℝ)^N:=le_trans (by norm_num : (128:ℝ)≤512^1) (pow_le_pow_right₀ (by norm_num) np)
  have enough:128*P^m≤(1024:ℝ)^N:=by
    have mul:=mul_le_mul gain price (pow_nonneg pp.le m) (by positivity : 0≤(512:ℝ)^N)
    rwa [←mul_pow,show (512:ℝ)*2=1024 by norm_num] at mul
  have pow':=pow_le_pow_left₀ rp ru N
  rw [div_pow,one_pow] at pow'
  have scaled:=(le_div_iff₀ (by positivity : 0<(1024:ℝ)^N)).mp pow'
  apply (le_div_iff₀ (pow_pos pp m)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left enough (pow_nonneg rp N),scaled]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Envelope

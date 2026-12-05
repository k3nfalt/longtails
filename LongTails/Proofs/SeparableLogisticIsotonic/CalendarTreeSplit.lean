import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTree
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarSplit
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource.PriceTree
noncomputable section
open CutTree CalendarSplit

lemma relax {d:ℕ} (T:PriceTree d) {P Q:ℝ→Prop} (pq:∀c,P c→Q c)
    (ok:T.admissible P):T.admissible Q:=by
  induction T with
  | atom c=>exact pq c ok
  | branch l r il ir=>exact ⟨il ok.1,ir ok.2⟩

lemma extract {K:ℝ} (k1:1≤K) (A fee:ℕ→ℝ) (d:ℕ) {v C:ℝ} (v1:1≤v) (room:v+5*d≤C)
    (steps:∀j<d,∀p:ℝ,1≤p→p+5≤C→fee (j+1)<W (A (j+1)) p→
      ∃a b:ℝ,1≤a ∧ 1≤b ∧ a+b=p+9 ∧ a≤p+5 ∧ b≤p+5 ∧
        fee j<W (A j) a ∧ fee j<W (A j) b ∧ W (A (j+1)) p≤K*W (A j) a*W (A j) b)
    (strong:fee d<W (A d) v):
    ∃T:PriceTree d,T.admissible (fun c=>1≤c ∧ c≤C) ∧
      T.sumWith id=v+9*((2^d:ℕ)-1:ℝ) ∧ W (A d) v≤K^(2^d-1:ℕ)*(T.lengthAt (A 0):ℝ):=by
  induction d generalizing v with
  | zero=>
    refine ⟨.atom v,⟨v1,by simpa using room⟩,by simp [sumWith],?_⟩
    simp [lengthAt,W]
  | succ j ih=>
    have jj:0≤(j:ℝ):=Nat.cast_nonneg _
    push_cast at room
    obtain ⟨a,b,ap,bp,eq,al,bl,ha,hb,root⟩:=steps j (Nat.lt_succ_self _) v v1 (by linarith only [room,jj]) strong
    have step:=fun i (hi:i<j)=>steps i (Nat.lt_succ_of_lt hi)
    obtain ⟨L,lc,ls,ll⟩:=ih ap (by linarith only [room,al]) step ha
    obtain ⟨R,rc,rs,rl⟩:=ih bp (by linarith only [room,bl]) step hb
    refine ⟨.branch L R,⟨lc,rc⟩,?_,?_⟩
    · change L.sumWith id+R.sumWith id=_
      rw [ls,rs,pow_succ];push_cast;linarith only [eq]
    · have prod:=mul_le_mul ll rl (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (zero_le_one.trans k1) _) (Nat.cast_nonneg _))
      have kp:0≤K:=zero_le_one.trans k1
      have add:1+(2^j-1)+(2^j-1)=2^(j+1)-1:=by
        rw [pow_succ];have pos:0<2^j:=by positivity
        omega
      have pow:K*K^(2^j-1:ℕ)*K^(2^j-1:ℕ)=K^(2^(j+1)-1:ℕ):=by
        conv_lhs=>lhs;lhs;rw [←pow_one K]
        rw [←pow_add,←pow_add,add]
      calc
        _ ≤ K*(W (A j) a*W (A j) b):=by simpa only [mul_assoc] using root
        _ ≤ K*((K^(2^j-1:ℕ)*(L.lengthAt (A 0):ℝ))*(K^(2^j-1:ℕ)*(R.lengthAt (A 0):ℝ))):=mul_le_mul_of_nonneg_left prod kp
        _ = _:=by simp only [lengthAt,Nat.cast_mul,←pow];ring

lemma strongSplit {Y X Z K V t e t':ℝ} (kp:0≤K) (xp:0≤X) (zp:0≤Z)
    (xc:X≤V) (zc:Z≤V) (tp:0≤t)
    (bound:Y≤K*X*Z+e) (price:K*t*V+e≤t') (half:2*e≤t') (hit:t'<Y):
    t<X ∧ t<Z ∧ Y≤2*K*X*Z:=by
  have y:e<Y/2:=by linarith only [half,hit]
  refine ⟨?_,?_,by nlinarith only [bound,y]⟩
  · by_contra! low
    have capped:=mul_le_mul low zc zp tp
    nlinarith only [mul_le_mul_of_nonneg_left capped kp,price,bound,hit]
  · by_contra! low
    have capped:=mul_le_mul low xc xp tp
    nlinarith only [mul_le_mul_of_nonneg_left capped kp,price,bound,hit]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource.PriceTree

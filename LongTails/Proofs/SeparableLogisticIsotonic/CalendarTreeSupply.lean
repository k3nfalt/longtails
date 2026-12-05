import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreePrice
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep LogisticRenewal.Thermal CalendarSource CalendarSource.PriceTree CalendarPrice CutTree
variable {n C ε z Z:ℝ} {d:ℕ} (X:Window n C ε z Z d)
local notation "s" => ((2:ℝ)^d)
local notation "powerCost" => ((10:ℝ)^d)
local notation "J" => levels Z
local notation "K" => (Z^8)
local notation "h" => scale (Real.exp Z) C ε
local notation "q" => pitch h Z d
local notation "v" => sourcePrice Z C d
local notation "V" => width K q 0

include X in
lemma long {src:ℝ} (c:C/2≤src):threshold K q d<W (width K q d) src:=by
  obtain ⟨low,lg,zz,_,_,_,_,_⟩:=basic X
  obtain ⟨s1,ds,s2,s3⟩:=exponents d
  obtain ⟨q1,qlog,big,top,_,_,_⟩:=scaleFacts X
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have Z1:=z1.trans zz
  have Zp:=zp.trans_le zz
  have sp:=zero_lt_one.trans_le s1
  have lf:Real.log 4≤2*Real.log Z:=by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num;linarith only [Real.log_two_lt_d9,lg]
  have le:Real.log 8≤3*Real.log Z:=by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow];norm_num;linarith only [Real.log_two_lt_d9,lg]
  apply PriceTree.heavy d (one_le_pow₀ Z1) q1 qlog
  · apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le q1)).mp
    rw [Real.log_pow,Real.log_mul (by norm_num:(8:ℝ)≠0) (by positivity),Real.log_pow,Real.log_mul (by norm_num:(4:ℝ)≠0) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    have a:=mul_le_mul_of_nonneg_right ds (show 0≤Real.log Z by linarith only [lg])
    have b:=mul_le_mul_of_nonneg_left lf (show 0≤(d:ℝ)+1 by positivity)
    nlinarith only [big,a,b,le,lg,le_mul_of_one_le_left (zero_le_one.trans lg) s1]
  · have cap:1+32*s≤33*s:=by linarith only [s1]
    have bd:=mul_le_mul top (pow_le_pow_left₀ (by positivity) cap 2) (sq_nonneg _) Zp.le
    have sz:Z*s^2≤s^3*z/32:=by nlinarith only [mul_le_mul_of_nonneg_right X.width (sq_nonneg s)]
    have cost:=mul_le_mul_of_nonneg_right s3 zp.le
    have fit:1125899906842624*powerCost≤z:=by
      nlinarith only [X.size,mul_le_mul_of_nonneg_left lg (pow_nonneg (by norm_num:(0:ℝ)≤10) d)]
    nlinarith only [bd,X.floor,c,mul_nonneg (sq_nonneg s) Zp.le]

attribute [local instance] Piece.ng Piece.ip Realization.ft Realization.di Realization.ng Realization.ip Realization.fd
include X in
lemma bankFor {src P extra:ℝ} (phys:C≤P) (twice:P≤2*C) (topP:P≤2*z^4) (half:C/2≤src)
    (room:src+5*d≤P-5) (charge:16+src+s*(extra+9)≤P)
    (make:∀u,1≤u→u+5≤P→1≤V→6*((P+1)*V)≤(2:ℝ)^J→
      ∃B:Piece V u (Z^32) (Z^7),‖B.trace.axis‖^2≤u+extra):
    ∃B:Realization V (V^(2^d:ℕ)) ((Z^32)^(10^d:ℕ)) (1-4/Z^7+d/(Z^8)),
      W (width K q d) src≤(2*K)^(2^d-1:ℕ)*(B.trace.length:ℝ) ∧ 16+‖B.trace.axis‖^2≤P:=by
  obtain ⟨low,lg,zz,_,_,cf,_,virt⟩:=basic X
  obtain ⟨q1,_,_,_,_,raw,_⟩:=scaleFacts X
  have Y:Window n P ε z Z d:={X with floor:=X.floor.trans phys,top:=topP}
  have z1:1≤z:=by linarith only [X.large]
  have Z1:=z1.trans zz
  have Zp:=zero_lt_one.trans_le Z1
  have k1:1≤K:=one_le_pow₀ Z1
  have j0:0≤(J:ℝ):=Nat.cast_nonneg _
  obtain ⟨major,cost,_,_,_⟩:=CalendarNumbers.widths (basic Y).2.2.2.2.2.2.2
  have c1:1≤C:=by linarith only [cf,low]
  have v1:1≤src:=by linarith only [cf,half,low]
  have A1:1≤width K q d:=one_le_pow₀ (one_le_mul_of_one_le_of_one_le k1 (one_le_pow₀ q1))
  have V1:1≤V:=one_le_pow₀ (one_le_mul_of_one_le_of_one_le k1 (one_le_pow₀ q1))
  have Vh:V≤width K q d:=by dsimp [width,span];gcongr;exact Nat.one_le_pow _ _ (by decide)
  have high:width K q d≤h:=(le_mul_of_one_le_left (zero_le_one.trans A1) (one_le_pow₀ Z1)).trans raw.le
  obtain ⟨_,_,_,_,_,fit,_⟩:=CalendarNumbers.roots virt
  have ceiling:=fit 0 (by push_cast;linarith only [low])
  simp only [pow_zero,one_mul] at ceiling
  have y:1≤K*span q d:=one_le_mul_of_one_le_of_one_le k1 (one_le_pow₀ q1)
  have sqle:(K*span q d)^2≤h:=(pow_le_pow_right₀ y (by decide:2≤4)).trans high
  have hp:0<h:=(zero_lt_one.trans_le A1).trans_le high
  have product:=le_mul_of_one_le_right hp.le c1
  have bound:max (width K q d) ((P-5)*(K*span q d)^2)<(2:ℝ)^(J+1):=by
    apply lt_of_le_of_lt _ (ceiling.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)))
    apply max_le
    · nlinarith only [high,product,hp.le]
    · nlinarith only [mul_le_mul (show P-5≤2*C by linarith only [twice]) sqle (sq_nonneg _) (by linarith only [c1]:0≤2*C),product,hp.le]
  have leafArea:6*((P+1)*V)≤(2:ℝ)^J:=by
    apply le_trans _ ceiling.le
    have val:=(Vh.trans high)
    nlinarith only [val,mul_le_mul twice val (zero_le_one.trans V1) (by linarith only [c1]:0≤2*C),product,hp.le]
  have dZ:(d:ℝ)≤Z:=by linarith only [(exponents d).2.1,(basic X).2.2.2.2.1,zz,z1]
  have stages:(d:ℝ)/Z^8≤4/Z^7:=by
    rw [div_le_div_iff₀ (pow_pos Zp _) (pow_pos Zp _)]
    nlinarith only [mul_le_mul_of_nonneg_right dZ (pow_nonneg Zp.le 7),pow_nonneg Zp.le 8]
  obtain ⟨B,len,price⟩:=PriceTree.build d J k1 q1 v1 room
    (le_trans (by gcongr;linarith : 8*((⌈P-5⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤8*((⌈P⌉₊:ℝ)+1)*((J:ℝ)+2)^2) cost)
    (by linarith only [major]:64*(P-5)≤K) bound (long X half)
    (show 64≤Z^32 by linarith only [low,show Z≤Z^32 by simpa using pow_le_pow_right₀ Z1 (by decide:1≤32)])
    k1 (pow_le_pow_right₀ Z1 (by decide:8≤32)) stages
    (fun u hu=>make u hu.1 (by linarith only [hu.2]) V1 leafArea)
  exact ⟨B,len,by linarith only [price,charge]⟩

include X in
lemma bank :
    ∃B:Realization V (V^(2^d:ℕ)) ((Z^32)^(10^d:ℕ)) (1-4/Z^7+d/(Z^8)),
      W (width K q d) v≤(2*K)^(2^d-1:ℕ)*(B.trace.length:ℝ) ∧ 16+‖B.trace.axis‖^2≤C:=by
  obtain ⟨half,room,charge,_,_⟩:=reserve X
  have cn:0≤C:=by linarith only [(basic X).2.2.2.2.2.1,(basic X).1]
  exact bankFor X le_rfl (by linarith only [cn]) X.top half room charge (fun _=>leaf X)

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth

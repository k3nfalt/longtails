import LongTails.Proofs.SeparableLogisticIsotonic.CalendarFour
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarWindow
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarPrice
noncomputable section
open CalendarTrace CalendarSource LogisticRenewal.Motif

def levels (z:ℝ):ℕ:=⌈6*z⌉₊
def rounds:ℕ:=262144
def donor (z C:ℝ):ℝ:=C-rounds*(C/(256*levels z))

lemma index {z:ℝ} (z1:1≤z):6*z≤(levels z:ℝ) ∧ (levels z:ℝ)≤7*z:=by
  have zp:=zero_lt_one.trans_le z1
  exact ⟨Nat.le_ceil _,by have hi:=Nat.ceil_lt_add_one (show 0≤6*z by positivity);change (⌈6*z⌉₊:ℝ)≤_;linarith only [hi,z1]⟩

lemma reserve {z C:ℝ} (large:10000000000≤z) (cc:z^2≤C):
    let J:=levels z
    let c:=donor z C
    0<J ∧ C/2≤c ∧ c+16*Real.sqrt C+16*J+160≤C ∧
      16777216*(J:ℝ)≤C ∧ (rounds:ℝ)≤128*J :=by
  intro J c
  have z1:1≤z:=by linarith only [large]
  have zp:=zero_lt_one.trans_le z1
  have cp:= (sq_pos_of_pos zp).trans_le cc
  have lim:=index z1
  change 6*z≤(J:ℝ) ∧ (J:ℝ)≤7*z at lim
  have jp:0<(J:ℝ):=by linarith only [lim.1,zp]
  have size:(rounds:ℝ)≤128*J:=by unfold rounds;norm_num;linarith only [lim.1,large]
  have d:0<C/(256*J):=by positivity
  have prod:128*(J:ℝ)*(C/(256*J))=C/2:=by field_simp;ring
  have cost: (16*Real.sqrt C+16*(J:ℝ)+160)*(256*(J:ℝ))≤(rounds:ℝ)*C:=by
    have r:=Real.sqrt_nonneg C
    have hz:z≤Real.sqrt C:=by nlinarith only [Real.sq_sqrt cp.le,cc,zp,r]
    have zz:z≤C:=by nlinarith only [cc,mul_nonneg zp.le (sub_nonneg.mpr z1)]
    have one:160*(J:ℝ)≤C:=by nlinarith only [lim.2,cc,mul_nonneg zp.le (show 0≤z-1120 by linarith only [large])]
    have sq:=pow_le_pow_left₀ jp.le lim.2 2
    have bound:=mul_le_mul_of_nonneg_right lim.2 r
    have zr:=mul_le_mul_of_nonneg_right hz r
    unfold rounds;norm_num
    nlinarith only [sq,cc,Real.sq_sqrt cp.le,bound,zr,one,cp.le]
  have paid:16*Real.sqrt C+16*(J:ℝ)+160≤(rounds:ℝ)*(C/(256*J)):=by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)];exact cost
  change 0<J ∧ C/2≤C-(rounds:ℝ)*(C/(256*J)) ∧ C-(rounds:ℝ)*(C/(256*J))+16*Real.sqrt C+16*J+160≤C ∧ _
  exact ⟨Nat.cast_pos.mp jp,by linarith only [mul_le_mul_of_nonneg_right size d.le,prod],by linarith only [paid],
    by nlinarith only [lim.2,cc,mul_nonneg zp.le (show 0≤z-117440512 by linarith only [large])],size⟩

def fee (C:ℝ) (J:ℕ) :=C+1+4+cheapestRadix (C+1+4) J
lemma fee_bound {c C:ℝ} (J:ℕ) (le:c+5≤C):
    fee c J≤c+13+4*Real.sqrt C+4*J:=by
  have base:=cheapestRadix_le (C:=c+1+4) (J:=J) (k:=0) (Nat.zero_le J)
  simp only [radixCost,zero_add,pow_one,Nat.add_zero,Nat.div_one] at base
  have root:=Real.sqrt_le_sqrt (show c+1+4≤C by linarith only [le])
  change _≤Real.sqrt C at root
  dsimp only [fee];nlinarith only [base,root,show c+1+4=c+5 by ring]

lemma shield {z C x:ℝ} (large:10000000000≤z) (cp:16≤C) (cap:C≤2*z^4) (raw:x≤C-32):
    let α:=1-8/z^7
    16+x/α^2≤C:=by
  intro α
  have z1:1≤z:=by linarith only [large]
  have zp:=zero_lt_one.trans_le z1
  have r0:0<z^7:=pow_pos zp _
  have r64:64≤z^7:=le_trans (by linarith only [large]:64≤z) (by simpa only [pow_one] using pow_le_pow_right₀ z1 (by decide:1≤7))
  have ap:0<α:=by change 0<1-8/z^7;have lt:8/z^7<1:=(div_lt_one r0).mpr (by linarith only [r64]);linarith only [lt]
  have cscale:C≤z^7:=by
    have fall:=pow_le_pow_right₀ z1 (by decide:5≤7)
    nlinarith only [fall,cap,mul_le_mul_of_nonneg_right (show 2≤z by linarith only [large]) (pow_nonneg zp.le 4)]
  have fee0:8/z^7*C≤8:=by
    have m:=mul_le_mul_of_nonneg_left cscale (show 0≤8/z^7 by positivity)
    rwa [div_mul_cancel₀ _ r0.ne'] at m
  have al:1-2*(8/z^7)≤α^2:=by dsimp only [α];nlinarith only [sq_nonneg (8/z^7)]
  have lower:C-32≤(C-16)*α^2:=by
    nlinarith only [mul_le_mul_of_nonneg_left al (sub_nonneg.mpr cp),fee0,div_nonneg (by norm_num:(0:ℝ)≤8) r0.le]
  have bnd: x/α^2≤C-16:=(div_le_iff₀ (sq_pos_of_pos ap)).mpr (raw.trans lower)
  linarith only [bnd]

lemma paid {z C a b e f:ℝ} (large:10000000000≤z) (floor:z^2≤C) (cap:C≤2*z^4)
    (a1:1≤a) (b1:1≤b) (e1:1≤e) (f1:1≤f) (sum:a+b+e+f=donor z C+27):
    let J:=levels z
    let α:=1-8/z^7
    (∀v∈({a,b,e,f}:Set ℝ),v+5≤C) ∧
      16+(fee a J+fee b J+fee e J+fee f J)/α^2≤C:=by
  intro J α
  obtain ⟨_,_,cash,_,_⟩:=reserve large floor
  have jp:0≤(levels z:ℝ):=Nat.cast_nonneg _
  have rc:=Real.sqrt_nonneg C
  have all:∀v∈({a,b,e,f}:Set ℝ),v+5≤C:=by
    intro v h;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h;rcases h with eq|eq|eq|eq <;> rw [eq] <;>
      linarith only [sum,cash,a1,b1,e1,f1,jp,rc]
  refine ⟨all,?_⟩
  have raw:fee a J+fee b J+fee e J+fee f J≤C-32:=by
    change _+16*Real.sqrt C+16*(J:ℝ)+160≤C at cash
    linarith only [cash,sum,fee_bound J (all a (by simp)),fee_bound J (all b (by simp)),fee_bound J (all e (by simp)),fee_bound J (all f (by simp))]
  exact shield large (by nlinarith only [floor,large,sq_nonneg (z-2)]) cap raw
end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarPrice

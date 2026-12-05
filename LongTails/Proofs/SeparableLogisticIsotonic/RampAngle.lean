import LongTails.Proofs.SeparableLogisticIsotonic.PoolOrbit
namespace LogisticRenewal.RampAngle
open Motif Weighted
noncomputable section

lemma taper {P b a C D H e v r:ℝ} (cp:0≤C) (rp:1≤r) (dc:128*r^2≤D)
    (pn:0≤P) (bp:0<b) (ap:0<a) (vn:0≤v) (prev:P≤C*H)
    (budget:P^2≤C*v) (last:b^2≤4*e) (slope:v+e≤H*(P+b))
    (mono:a≤r*b) (ex:D*H≤a) :P+b+a≤(C+D)*H:=by
  have d1:128≤D:=by nlinarith only [rp,dc,sq_nonneg (r-1)]
  have dr:64*r≤D:=by nlinarith only [rp,dc,mul_nonneg (sub_nonneg.mpr rp) (zero_le_one.trans rp)]
  have d0:0<D:=by linarith only [d1]
  have k:C+D≥64:=by linarith only [cp,d1]
  have linear:64*(P+a)≤(C+D)*b:=by
    have small:64*P≤C*b:=by
      apply le_of_mul_le_mul_left (a:=D) _ d0
      nlinarith only [mul_le_mul_of_nonneg_left prev d0.le,mul_le_mul_of_nonneg_left ex cp,
        mul_le_mul_of_nonneg_left mono cp,mul_le_mul_of_nonneg_right dr (mul_nonneg cp bp.le)]
    nlinarith only [small,mono,mul_le_mul_of_nonneg_right dr bp.le]
  have prod:16*P*a≤(C+D)*b^2:=by
    have bound:=pow_le_pow_left₀ ap.le mono 2
    apply le_of_mul_le_mul_left (a:=D) _ d0
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right prev ap.le) d0.le,
      mul_le_mul_of_nonneg_right ex (mul_nonneg cp ap.le),
      mul_le_mul_of_nonneg_right bound cp,
      mul_le_mul_of_nonneg_right dc (mul_nonneg cp (sq_nonneg b)),
      mul_nonneg (sq_nonneg D) (sq_nonneg b),mul_nonneg cp (mul_nonneg (sq_nonneg r) (sq_nonneg b))]
  have core:(P+b)*(P+b+a)≤(C+D)*(v+e):=by
    nlinarith only [budget,mul_le_mul_of_nonneg_right linear bp.le,prod,
      mul_le_mul_of_nonneg_left last (show 0≤C+D by linarith only [k]),
      mul_le_mul_of_nonneg_right k (sq_nonneg b),mul_nonneg pn bp.le,mul_nonneg ap.le bp.le,mul_nonneg d0.le vn]
  apply le_of_mul_le_mul_right (a:=P+b) _ (add_pos_of_nonneg_of_pos pn bp)
  nlinarith only [core,mul_le_mul_of_nonneg_left slope (show 0≤C+D by linarith only [k])]
end
end LogisticRenewal.RampAngle

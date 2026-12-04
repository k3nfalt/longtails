import LongTails.Proofs.SeparableLogisticCornerBoxes

namespace LongTails.Proofs.SeparableLogisticCornerBounds

open SeparableLogisticCornerTest SeparableLogisticCornerBoxes

structure Facts (v : Values) (badZ : Bool) : Prop where
  x : 0<v.x
  y : 0<v.y
  t : 0≤v.t
  a : 0≤v.a
  b : 0≤v.b
  z : 0≤v.z
  radius : v.z≤1
  mass : v.a+v.b≤2
  first : if badZ then v.z≤v.a*v.x+v.b*v.y-(v.a+v.b)*v.t+100*tol
    else v.x-v.a*v.x-v.t+v.b*v.t≤100*tol
  last : (1-2*min v.a v.b)*v.z≤v.a*max 0 (v.a*v.x-v.b*v.t)+v.b*max 0 (v.b*v.y-v.a*v.t)+100*tol
  conic : test (33/4) (v.x+5*tol) (v.y+5*tol) v.t
    (v.z-max 0 (v.a^2*v.x+v.b^2*v.y-2*v.a*v.b*v.t)+32*tol) (1+v.a+v.b)

def neighborhood (v : Values) : Prop :=
  19/20≤v.x ∧ 19/20≤v.y ∧ v.t≤1/40 ∧ 3/10≤v.a ∧ 3/10≤v.b ∧ v.a≤11/30 ∧ v.b≤11/30

def Positive (B : Box) := 0≤B.x.lo ∧ 0≤B.y.lo ∧ 0≤B.t.lo ∧ 0≤B.a.lo ∧ 0≤B.b.lo

lemma box_bounds {v : Values} {badZ : Bool} {B : Box} (h : Facts v badZ) (hB : Fits v B) (hp : Positive B) :
    v.z≤(zmax B badZ : ℝ) ∧
    v.z-max 0 (v.a^2*v.x+v.b^2*v.y-2*v.a*v.b*v.t)+32*tol≤(dmax B badZ : ℝ) := by
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,⟨tl,tu⟩,⟨al,au⟩,bl,bu⟩ := hB
  obtain ⟨hx,hy,ht,ha,hb⟩ := hp
  have hx' : 0≤(B.x.lo:ℝ) := by exact_mod_cast hx
  have hy' : 0≤(B.y.lo:ℝ) := by exact_mod_cast hy
  have ht' : 0≤(B.t.lo:ℝ) := by exact_mod_cast ht
  have ha' : 0≤(B.a.lo:ℝ) := by exact_mod_cast ha
  have hb' : 0≤(B.b.lo:ℝ) := by exact_mod_cast hb
  have ax := mul_le_mul au xu h.x.le (h.a.trans au)
  have byy := mul_le_mul bu yu h.y.le (h.b.trans bu)
  have at' := mul_le_mul al tl ht' h.a
  have bt := mul_le_mul bl tl ht' h.b
  have az := sub_le_sub ax bt
  have bz := sub_le_sub byy at'
  have aa := mul_le_mul au (max_le_max_left 0 az) (le_max_left _ _) (h.a.trans au)
  have bb := mul_le_mul bu (max_le_max_left 0 bz) (le_max_left _ _) (h.b.trans bu)
  have den := min_le_min au bu
  have last := h.last
  have hz : v.z≤(zmax B badZ:ℝ) := by
    unfold zmax
    dsimp only
    have hzi : v.z≤((if badZ then min 1 (B.a.hi*B.x.hi+B.b.hi*B.y.hi-(B.a.lo+B.b.lo)*B.t.lo+100*tol) else 1 : ℚ):ℝ) := by
      cases badZ with
      | false => simpa using h.radius
      | true =>
        simp only [↓reduceIte]
        push_cast
        apply le_min h.radius
        have hh := h.first
        change v.z≤v.a*v.x+v.b*v.y-(v.a+v.b)*v.t+100*tol at hh
        nlinarith only [hh,ax,byy,at',bt]
    split
    next hd =>
      push_cast
      apply le_min _ _
      · simpa using hzi
      · have hd' : 0<1-2*min (B.a.hi:ℝ) (B.b.hi:ℝ) := by exact_mod_cast hd
        rw [le_div_iff₀ hd']
        nlinarith only [last,aa,bb,mul_le_mul_of_nonneg_right den h.z]
    next _ => exact hzi
  refine ⟨hz,?_⟩
  unfold dmax
  push_cast
  apply add_le_add_left
  apply sub_le_sub hz
  apply max_le_max_left
  have hax := mul_le_mul (pow_le_pow_left₀ ha' al 2) xl hx' (sq_nonneg _)
  have hby := mul_le_mul (pow_le_pow_left₀ hb' bl 2) yl hy' (sq_nonneg _)
  have hab := mul_le_mul au bu h.b (h.a.trans au)
  have hbt := mul_le_mul hab tu h.t (mul_nonneg (h.a.trans au) (h.b.trans bu))
  nlinarith only [hax,hby,hbt]

end LongTails.Proofs.SeparableLogisticCornerBounds

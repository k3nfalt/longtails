import LongTails.Proofs.SeparableLogisticCornerBounds

namespace LongTails.Proofs.SeparableLogisticCornerProof

open SeparableLogisticCornerTest SeparableLogisticCornerBoxes SeparableLogisticCornerBounds

lemma enlarge {c X Y t D s X' Y' t' D' s' : ℝ}
    (h : test c X Y t D s) (hc : 0≤c) (hs₀ : 0≤s') (hs : s'≤s) (hx : X≤X') (hy : Y≤Y')
    (ht : t'≤t) (hd : D≤D') : test c X' Y' t' D' s' := by
  intro u v w hu hv hw
  have hsq : (u+v+s'*w)^2≤(u+v+s*w)^2 := pow_le_pow_left₀ (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_right hs hw) _) 2
  apply (hsq.trans (h u v w hu hv hw)).trans
  apply mul_le_mul_of_nonneg_left _ hc
  nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg u),mul_le_mul_of_nonneg_right hy (sq_nonneg v),
    mul_le_mul_of_nonneg_right hd (sq_nonneg w),mul_le_mul_of_nonneg_right ht (mul_nonneg hu hv)]

lemma resolve {v : Values} {badZ : Bool} {B : Box} (h : Facts v badZ) (hB : Fits v B)
    (hp : Positive B) (hclosed : closed B badZ=true) : badZ=true ∧ neighborhood v := by
  obtain ⟨_,hd⟩ := box_bounds h hB hp
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,⟨tl,tu⟩,⟨al,au⟩,bl,bu⟩ := hB
  obtain ⟨hx,hy,ht,ha,hb⟩ := hp
  have ht' : 0≤(B.t.lo:ℝ) := by exact_mod_cast ht
  have ha' : 0≤(B.a.lo:ℝ) := by exact_mod_cast ha
  have hb' : 0≤(B.b.lo:ℝ) := by exact_mod_cast hb
  have hs₀ : 0<(1+(B.a.lo:ℝ)+B.b.lo) := by linarith
  have hot : 0≤(tol:ℝ) := by norm_num [tol]
  have hc := enlarge h.conic (by norm_num) hs₀.le (show 1+(B.a.lo:ℝ)+B.b.lo≤1+v.a+v.b by linarith only [al,bl])
    (add_le_add_left xu _) (add_le_add_left yu _) tl hd
  obtain ⟨hD,hK,hval⟩ := bounded (by norm_num)
    (show 0<(B.x.hi:ℝ)+5*tol by linarith only [h.x,xu,hot])
    (show 0<(B.y.hi:ℝ)+5*tol by linarith only [h.y,yu,hot]) ht' hs₀ hc
  unfold closed at hclosed
  dsimp only at hclosed
  rw [decide_eq_true_eq] at hclosed
  rcases hclosed with hh|⟨hmode,hh⟩|⟨hmode,hh⟩|hh|hh|hh
  · have hh' : (2:ℝ)<B.a.lo+B.b.lo := by exact_mod_cast hh
    exfalso; linarith only [al,bl,h.mass,hh']
  · obtain ⟨x,y,t,a,b,A,B'⟩ := hh
    refine ⟨hmode,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (show (19/20:ℝ)≤B.x.lo by simpa using (Rat.cast_le (K:=ℝ)).mpr x).trans xl
    · exact (show (19/20:ℝ)≤B.y.lo by simpa using (Rat.cast_le (K:=ℝ)).mpr y).trans yl
    · exact tu.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr t)
    · exact (show (3/10:ℝ)≤B.a.lo by simpa using (Rat.cast_le (K:=ℝ)).mpr a).trans al
    · exact (show (3/10:ℝ)≤B.b.lo by simpa using (Rat.cast_le (K:=ℝ)).mpr b).trans bl
    · exact au.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr A)
    · exact bu.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr B')
  · subst badZ
    have hf := h.first
    change v.x-v.a*v.x-v.t+v.b*v.t≤100*tol at hf
    have ax := mul_le_mul au xu h.x.le (h.a.trans au)
    have bt := mul_le_mul bl tl ht' h.b
    have hh' : (100*(tol:ℝ))<(B.x.lo:ℝ)-B.a.hi*B.x.hi-B.t.hi+B.b.lo*B.t.lo := by exact_mod_cast hh
    exfalso; linarith only [hh',hf,ax,bt,xl,tu]
  · have hh' : (((B.x.hi:ℝ)+5*tol)*(B.y.hi+5*(tol:ℝ))-(B.t.lo:ℝ)^2)≤0 := by exact_mod_cast hh
    exact (hK.not_ge hh').elim
  · exact (hD.not_ge (by exact_mod_cast hh)).elim
  · apply False.elim
    exact hval.not_gt (by simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat, Rat.cast_one,add_assoc] using (Rat.cast_lt (K:=ℝ)).mpr hh)

lemma positive_half {v : ℝ} {I : Interval} (hp : 0≤I.lo) (h : fits v I) (o : Bool) :
    0≤(half I o).lo := by
  have hlo : (I.lo:ℝ)≤I.hi := h.1.trans h.2
  have hi := hp.trans (show I.lo≤I.hi by exact_mod_cast hlo)
  cases o <;> simp [half,hp]
  positivity

lemma positive_branch {v : Values} {B : Box} (h : Fits v B) (hp : Positive B) (o : Bool) :
    Positive (branch B o) := by
  obtain ⟨hx,hy,ht,ha,hb⟩ := h
  obtain ⟨px,py,pt,pa,pb⟩ := hp
  unfold branch
  dsimp only
  split
  · exact ⟨positive_half px hx o,py,pt,pa,pb⟩
  split
  · exact ⟨px,positive_half py hy o,pt,pa,pb⟩
  split
  · exact ⟨px,py,positive_half pt ht o,pa,pb⟩
  split
  · exact ⟨px,py,pt,positive_half pa ha o,pb⟩
  · exact ⟨px,py,pt,pa,positive_half pb hb o⟩

lemma verified {v : Values} {badZ : Bool} (h : Facts v badZ) {B : Box} (hB : Fits v B)
    (hp : Positive B) (n : ℕ) (hv : verify badZ n B=true) : badZ=true ∧ neighborhood v := by
  induction n generalizing B with
  | zero => exact resolve h hB hp hv
  | succ n ih =>
    change (closed B badZ || (verify badZ n (branch B false) && verify badZ n (branch B true)))=true at hv
    rw [Bool.or_eq_true,Bool.and_eq_true] at hv
    obtain hh|he := hv
    · exact resolve h hB hp hh
    · obtain ⟨o,ho⟩ := subdivide hB
      exact ih ho (positive_branch hB hp o) (by cases o; exact he.1; exact he.2)

end LongTails.Proofs.SeparableLogisticCornerProof

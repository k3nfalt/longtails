import LongTails.Proofs.SeparableLogisticGridRejection

namespace LongTails.Proofs.SeparableLogisticGridScaling

open SeparableLogisticCornerBoxes SeparableLogisticCornerGrid SeparableLogisticGridRejection

private lemma vscale (a b x y A B t : ℤ) :
    ((max 0 (a^2*x+b^2*y-2*A*B*t):ℤ):ℚ)/(M:ℚ)^3 =
    max 0 (((a:ℚ)/M)^2*(x/M)+((b:ℚ)/M)^2*(y/M)-2*(A/M)*(B/M)*(t/M)) := by
  push_cast
  have hm : 0<(M:ℚ)^3 := by norm_num [M]
  rw [←max_div_div_right hm.le,zero_div]
  congr 1
  ring

private lemma pscale (a x b t : ℤ) :
    ((max 0 (a*x-b*t):ℤ):ℚ)/(M:ℚ)^2=max 0 (((a:ℚ)/M)*(x/M)-(b/M)*(t/M)) := by
  push_cast
  have hm : 0<(M:ℚ)^2 := by norm_num [M]
  rw [←max_div_div_right hm.le,zero_div]
  congr 1
  ring

private lemma mscale (a b : ℤ) :
    ((min a b:ℤ):ℚ)/M=min ((a:ℚ)/M) ((b:ℚ)/M) := by
  push_cast
  rw [min_div_div_right (by norm_num [M] : 0≤(M:ℚ))]

lemma equivalent (g : Grid) (mode : Bool) (h : closed (box g) mode=false) : classify g mode=false := by
  let s := g.a.l+g.b.l
  let X := g.x.h+5*E
  let Y := g.y.h+5*E
  let t := g.t.l
  let K := X*Y-t^2
  let v := max 0 (g.a.l^2*g.x.l+g.b.l^2*g.y.l-2*g.a.h*g.b.h*g.t.h)
  let d := M-2*min g.a.h g.b.h
  let Z := g.a.h*max 0 (g.a.h*g.x.h-g.b.l*g.t.l)+g.b.h*max 0 (g.b.h*g.y.h-g.a.l*g.t.l)+100*E*M^2
  let I := g.a.h*g.x.h+g.b.h*g.y.h-s*t+100*E*M
  let z := zmax (box g) mode
  have et : (E:ℚ)/M=tol := by norm_num [M,E,tol]
  have hm : 0<(M:ℚ) := by norm_num [M]
  have eqX : (X:ℚ)/M=(actual g.x).hi+5*tol := by dsimp [X,actual]; push_cast; rw [←et]; ring
  have eqY : (Y:ℚ)/M=(actual g.y).hi+5*tol := by dsimp [Y,actual]; push_cast; rw [←et]; ring
  have eqK : (K:ℚ)/(M:ℚ)^2=((actual g.x).hi+5*tol)*((actual g.y).hi+5*tol)-(actual g.t).lo^2 := by
    dsimp only [K]; push_cast; rw [←eqX,←eqY]; dsimp [actual,t]; ring
  have eqS : ((M+s:ℤ):ℚ)/M=1+((actual g.a).lo+(actual g.b).lo) := by
    dsimp [s,actual]; push_cast; field_simp [hm.ne']
  have eqF : ((X+Y+2*t:ℤ):ℚ)/M=((actual g.x).hi+5*tol)+((actual g.y).hi+5*tol)+2*(actual g.t).lo := by
    rw [←eqX,←eqY]; push_cast; dsimp only [t,actual]; ring
  have eqD : z-(v:ℚ)/(M:ℚ)^3+32*(E:ℚ)/M=dmax (box g) mode := by
    dsimp only [v,dmax,box,z]; rw [vscale,←et]; dsimp only [actual]; ring
  unfold closed at h
  dsimp only at h
  rw [decide_eq_false_iff_not] at h
  push Not at h
  rcases h with ⟨hs,hl,hfirst,hK,hD,hval⟩
  change 0<((actual g.x).hi+5*tol)*((actual g.y).hi+5*tol)-(actual g.t).lo^2 at hK
  have hKi : 0<K := by
    rw [←eqK] at hK
    rw [lt_div_iff₀ (sq_pos_of_pos hm),zero_mul] at hK
    exact_mod_cast hK
  have hr (num den : ℤ) (hd : 0<den) (hz : z≤(num:ℚ)/den) := keep X Y t s K v num den hd hKi z hz
    (eqD.trans_gt hD) (by rw [eqF,eqS,eqK,eqD]; exact hval)
  have hden : (d:ℚ)/M=1-2*min (actual g.a).hi (actual g.b).hi := by
    dsimp only [d,actual]; push_cast
    rw [←mscale]; push_cast; field_simp [hm.ne']
  let zi : ℚ := if mode then min 1 ((actual g.a).hi*(actual g.x).hi+(actual g.b).hi*(actual g.y).hi-
    ((actual g.a).lo+(actual g.b).lo)*(actual g.t).lo+100*tol) else 1
  have hz₀ : z≤zi := by dsimp only [z,zmax,box,zi]; split <;> simp
  have hr₁ := hr 1 1 (by decide) (show z≤(1:ℚ)/1 by
    rw [div_one]; apply hz₀.trans; cases mode <;> simp [zi])
  have hr₂ (hh : mode=true) : reject X Y t s K v I (M^2)=false := by
    apply hr _ _ (by norm_num [M])
    apply hz₀.trans
    dsimp only [zi]; rw [hh,ite_eq_left rfl]
    apply (min_le_right _ _).trans_eq
    dsimp only [I,s,t,actual]; push_cast; rw [←et]; field_simp [hm.ne']
  have hr₃ (hh : 0<d) : reject X Y t s K v Z (d*M^2)=false := by
    have hdp : (0:ℚ)<d := by exact_mod_cast hh
    have he : 0<1-2*min (actual g.a).hi (actual g.b).hi := hden ▸ div_pos hdp hm
    apply hr _ _ (mul_pos hh (by norm_num [M]))
    dsimp only [z,zmax,box]; rw [ite_eq_left he]
    apply (min_le_right _ _).trans_eq
    rw [←hden]
    dsimp only [actual]
    rw [←pscale,←pscale,←et]
    dsimp only [Z,actual]; push_cast
    field_simp [hm.ne',hdp.ne']
  have hsmall : ¬(2*M<s) := by
    change (actual g.a).lo+(actual g.b).lo≤2 at hs
    dsimp only [actual] at hs
    dsimp only [s]
    exact not_lt.mpr (by exact_mod_cast (show (g.a.l:ℚ)+g.b.l≤2*M by
      rw [← add_div,div_le_iff₀ hm] at hs; exact hs))
  have hloc : ¬(mode=true ∧ 19*M≤20*g.x.l ∧ 19*M≤20*g.y.l ∧ 40*g.t.h≤M ∧ 3*M≤10*g.a.l ∧
      3*M≤10*g.b.l ∧ 30*g.a.h≤11*M ∧ 30*g.b.h≤11*M) := by
    rintro ⟨hh,hx,hy,ht,ha,hb,hA,hB⟩
    apply hl hh
    dsimp [localBox,box,actual]
    exact ⟨by exact_mod_cast (show (19:ℚ)/20≤g.x.l/M by field_simp [hm]; exact_mod_cast hx),
      by field_simp [hm]; exact_mod_cast hy,by field_simp [hm]; exact_mod_cast (by simpa [mul_comm] using ht : g.t.h*40≤M),
      by field_simp [hm]; exact_mod_cast ha,by field_simp [hm]; exact_mod_cast hb,
      by field_simp [hm]; exact_mod_cast (by simpa [mul_comm] using hA : g.a.h*30≤M*11),by field_simp [hm]; exact_mod_cast (by simpa [mul_comm] using hB : g.b.h*30≤M*11)⟩
  have hfst : ¬(mode=false ∧ 100*E*M<g.x.l*M-g.a.h*g.x.h-g.t.h*M+g.b.l*g.t.l) := by
    rintro ⟨hh,hf⟩
    have hh' := hfirst hh
    change (actual g.x).lo-(actual g.a).hi*(actual g.x).hi-(actual g.t).hi+(actual g.b).lo*(actual g.t).lo≤100*tol at hh'
    dsimp only [actual] at hh'
    rw [←et] at hh'
    field_simp [hm] at hh'
    apply hf.not_ge
    apply (Int.cast_le (R:=ℚ)).mp
    push_cast
    linarith only [hh']
  change ((decide (_ ∨ _ ∨ _ ∨ K≤0) || reject X Y t s K v 1 1 || (mode && reject X Y t s K v I (M^2))) ||
    (decide (0<d) && reject X Y t s K v Z (d*M^2)))=false
  simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,Bool.and_eq_false_imp]
  exact ⟨⟨⟨not_or_intro hsmall (not_or_intro hloc (not_or_intro hfst hKi.not_ge)),hr₁⟩,hr₂⟩,
    fun h => hr₃ (of_decide_eq_true h)⟩

end LongTails.Proofs.SeparableLogisticGridScaling

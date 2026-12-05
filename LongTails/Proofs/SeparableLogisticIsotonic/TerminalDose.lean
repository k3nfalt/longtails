import Mathlib.Tactic

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma finance {S E a h b V:ℝ} (sp:0<S) (en:0≤E)
    (bn:0≤b) (bs:b≤S) (source:2*b*E≤S*V) (endp:V≤b*(a*h)) :
    ∃ ξ ρ:ℝ, 0≤ξ ∧ ξ≤b ∧ 0≤ρ ∧ ρ≤1 ∧ ρ=1-(b-ξ)/S ∧
      S*ρ+b=S+ξ ∧ ρ^2*E+V=E+ξ*(a*h) ∧ ξ*(a*h)≤V:=by
  let f(x:ℝ):ℝ:=(1-(b-x)/S)^2*E+V-E-x*(a*h)
  have cont:Continuous f:=by unfold f;fun_prop
  have rb:0≤b/S:=div_nonneg bn sp.le
  have shrink:b/S≤1:=(div_le_iff₀ sp).mpr (by linarith only [bs])
  have enough:2*(b/S)*E≤V:=by
    calc _=(2*b*E)/S:=by ring
         _≤V:=(div_le_iff₀ sp).mpr (by linarith only [source,mul_comm V S])
  have x0:0≤f 0:=by
    dsimp only [f];simp only [sub_zero,zero_mul];nlinarith only [enough,mul_nonneg (sq_nonneg (b/S)) en]
  have xb:f b≤0:=by simpa [f] using sub_nonpos.mpr endp
  obtain ⟨ξ,hξ,eq⟩:=intermediate_value_Icc' bn cont.continuousOn (show 0∈Set.Icc (f b) (f 0) from ⟨xb,x0⟩)
  let ρ:=1-(b-ξ)/S
  have lo:0≤ρ:=by dsimp only [ρ];rw [sub_nonneg,div_le_iff₀ sp];linarith only [hξ.1,bs]
  have hi:ρ≤1:=by dsimp only [ρ]; linarith only [div_nonneg (sub_nonneg.mpr hξ.2) sp.le]
  have mass:S*ρ+b=S+ξ:=by dsimp [ρ];field_simp [sp.ne'];ring
  have energy:ρ^2*E+V=E+ξ*(a*h):=by change ρ^2*E+V-E-ξ*(a*h)=0 at eq;linarith only [eq]
  have limit:ξ*(a*h)≤V:=by
    nlinarith only [energy,mul_le_mul_of_nonneg_right (pow_le_one₀ lo hi (n:=2)) en]
  exact ⟨ξ,ρ,hξ.1,hξ.2,lo,hi,rfl,mass,energy,limit⟩

lemma final_radius {a h ξ V θ:ℝ} (ap:0<a) (hp:0<h) (xn:0≤ξ) (head:θ+h≤1)
    (size:ξ*(a*h)≤V) (volume:V≤θ*a^2*h) :
    0<a-ξ ∧ ξ≤θ*a ∧
      ∃d:ℝ,0<d ∧ d≤1 ∧ h≤d^2 ∧ (a-ξ)*d^2=a*h ∧ ((a-ξ)*d)^2=(a-ξ)*(a*h):=by
  have lim:ξ≤θ*a:=by apply le_of_mul_le_mul_right _ (mul_pos ap hp);nlinarith only [size,volume]
  have endp:a*h≤a-ξ:=by nlinarith only [lim,mul_le_mul_of_nonneg_left head ap.le]
  have left:0<a-ξ:=(mul_pos ap hp).trans_le endp
  let d:=Real.sqrt (a*h/(a-ξ))
  have dpos:0<d:=Real.sqrt_pos.mpr (div_pos (mul_pos ap hp) left)
  have ds:d^2=a*h/(a-ξ):=Real.sq_sqrt (div_nonneg (mul_nonneg ap.le hp.le) left.le)
  have paid:(a-ξ)*d^2=a*h:=by rw [ds,mul_div_cancel₀ _ left.ne']
  have du:d≤1:=by apply le_of_sq_le_sq _ zero_le_one;rw [ds,one_pow,div_le_iff₀ left];linarith only [endp]
  have dl:h≤d^2:=by rw [ds,le_div_iff₀ left];nlinarith only [mul_nonneg xn hp.le]
  exact ⟨left,lim,d,dpos,du,dl,paid,by nlinarith only [congrArg (fun z:ℝ=>(a-ξ)*z) paid]⟩

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma direct {E a h b V:ℝ} (ap:0<a) (hp:0<h) (bn:0≤b) (ba:b<a)
    (nn:0≤V) (volume:V≤b*(a*h)) (slack:2*b≤a*(1-h)) :
    ∃ d:ℝ, 0<d ∧ d≤1 ∧ h≤d^2 ∧
      E+V+((a-b)*d)^2=E+a^2*h ∧ E+V≤E+b*(a*h):=by
  have positive:0<a^2*h-V:=by nlinarith only [volume,mul_pos (sub_pos.mpr ba) (mul_pos ap hp)]
  have left:0<a-b:=sub_pos.mpr ba
  let d:=Real.sqrt ((a^2*h-V)/(a-b)^2)
  have ds:d^2=(a^2*h-V)/(a-b)^2:=Real.sq_sqrt (div_nonneg positive.le (sq_nonneg _))
  have dp:0<d:=Real.sqrt_pos.mpr (div_pos positive (sq_pos_of_pos left))
  have du:d≤1:=by
    apply le_of_sq_le_sq _ zero_le_one
    rw [ds,one_pow,div_le_iff₀ (sq_pos_of_pos left)]
    nlinarith only [mul_le_mul_of_nonneg_left slack ap.le,sq_nonneg b,nn]
  have dl:h≤d^2:=by
    rw [ds,le_div_iff₀ (sq_pos_of_pos left)]
    nlinarith only [volume,mul_nonneg (mul_nonneg bn hp.le) left.le]
  refine ⟨d,dp,du,dl,?_,by linarith only [volume]⟩
  rw [mul_pow,ds,mul_div_cancel₀ _ (sq_pos_of_pos left).ne'];ring

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section

def raw (v:ℝ) (i:ℕ):ℝ:=v*2^i
def mass (v:ℝ) (j:ℕ):ℝ:=∑i∈Finset.range j,raw v i
def work (v:ℝ) (j:ℕ):ℝ:=∑i∈Finset.range j,(raw v i)^2

lemma totals (v:ℝ) (j:ℕ):mass v j+v=raw v j ∧ 3*work v j=mass v j*(mass v j+2*v):=by
  induction j with
  | zero=>simp [mass,work,raw]
  | succ j ih=>
    have m:mass v (j+1)=mass v j+raw v j:=Finset.sum_range_succ ..
    have e:work v (j+1)=work v j+(raw v j)^2:=Finset.sum_range_succ ..
    have r:raw v (j+1)=2*raw v j:=by dsimp [raw];rw [pow_succ];ring
    rw [m,e,r,←ih.1]
    constructor <;> nlinarith only [ih.2]

lemma nonnegative {v:ℝ} (vn:0≤v) (j:ℕ):0≤mass v j:=Finset.sum_nonneg fun i _=>mul_nonneg vn (by positivity)
lemma mono {v:ℝ} (vn:0≤v):Monotone (mass v):=by
  apply monotone_nat_of_le_succ;intro i;rw [show mass v (i+1)=mass v i+raw v i from Finset.sum_range_succ ..]
  exact le_add_of_nonneg_right (mul_nonneg vn (by positivity))
lemma prices {v:ℝ} (vp:0<v) {k n:ℕ} (kn:k≤n) (np:0<n):
    0<mass v n ∧ (mass v n)^2≤3*work v n ∧ work v n≤(mass v n)^2 ∧
      mass v n*work v k≤mass v k*work v n:=by
  have a:=totals v n;have b:=totals v k
  have ge:v≤mass v n:=by simpa [mass,raw] using mono vp.le (show 1≤n by omega)
  have dn:=nonnegative vp.le n;have dk:=nonnegative vp.le k;have le:=mono vp.le kn
  refine ⟨vp.trans_le ge,?_,?_,?_⟩
  · nlinarith only [a.2,mul_nonneg dn vp.le]
  · nlinarith only [a.2,mul_le_mul_of_nonneg_left ge dn]
  · nlinarith only [congrArg (fun x:ℝ=>mass v n*x) b.2,congrArg (fun x:ℝ=>mass v k*x) a.2,
      mul_nonneg (mul_nonneg dn dk) (sub_nonneg.mpr le)]

lemma partial_test {v:ℝ} (vp:0<v) (f:ℕ→ℝ) (nn:∀i,0≤f i) (fm:Monotone f) (j:ℕ):
    ∑i∈Finset.range (j+1),(2*raw v i*f i-(raw v i)^2*(f i)^2)≤4:=by
  have small:=Finset.sum_le_sum (s:=Finset.range (j+1)) (f:=fun i=>2*raw v i*f i)
    (g:=fun i=>2*raw v i*f j) (fun i hi=>mul_le_mul_of_nonneg_left (fm (by have:=Finset.mem_range.mp hi;omega))
      (by dsimp [raw]; positivity))
  have big:=Finset.single_le_sum (s:=Finset.range (j+1)) (f:=fun i=>(raw v i)^2*(f i)^2)
    (fun i _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self j))
  rw [←Finset.sum_mul,←Finset.mul_sum] at small
  have cap:mass v (j+1)≤2*raw v j:=by
    rw [show mass v (j+1)=mass v j+raw v j from Finset.sum_range_succ ..,←(totals v j).1]
    linarith only [vp.le]
  change _≤(2*mass v (j+1))*f j at small
  rw [Finset.sum_sub_distrib]
  nlinarith only [small,big,mul_le_mul_of_nonneg_right cap (nn j),sq_nonneg (raw v j*f j-2)]

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section

structure Repaired (S E a h b V:ℝ) where
  cut : ℝ
  factor : ℝ
  radius : ℝ
  cut0 : 0≤cut
  cut1 : cut≤b
  mark : cut<a
  factor0 : 0≤factor
  factor1 : factor≤1
  positive : 0<radius
  unit : radius≤1
  lower : h≤radius^2
  mass : S*factor+b=S+cut
  cap : factor^2*E+V≤E+cut*(a*h)
  energy : factor^2*E+V+((a-cut)*radius)^2=E+a^2*h
  tilt : V≤b*((a-cut)*radius^2)

lemma flexible {S E a h b V:ℝ} (sp:0<S) (en:0≤E) (ap:0<a) (hp:0<h) (bp:0<b) (ba:b<a)
    (vn:0≤V) (vb:V≤b*(a*h))
    (room:V≤(1-h)*a^2*h)
    (mode:2*b≤a*(1-h) ∨ b≤S ∧ 2*b*E≤S*V):
    ∃X:Repaired S E a h b V, X.factor=1 ∨ X.factor=1-(b-X.cut)/S:=by
  rcases mode with self|crop
  · obtain ⟨d,dp,du,dl,pe,pre⟩:=direct (E:=E) ap hp bp.le ba vn vb self
    have sa:0<a-b:=sub_pos.mpr ba
    have comb:a*h≤(a-b)*d^2:=by
      apply le_of_mul_le_mul_left (a:=a-b) _ sa
      nlinarith only [pe,vb]
    refine ⟨⟨b,1,d,bp.le,le_rfl,ba,zero_le_one,le_rfl,dp,du,dl,by ring,by simpa using pre,
      by simpa using pe,vb.trans (mul_le_mul_of_nonneg_left comb bp.le)⟩,Or.inl rfl⟩
  · obtain ⟨ξ,ρ,x0,xb,r0,r1,f,ms,pe,pr⟩:=finance sp en bp.le crop.1 crop.2 vb
    obtain ⟨ax,_,d,dp,du,dl,nd,full⟩:=final_radius ap hp x0 (by linarith only []:(1-h)+h≤1) pr room
    exact ⟨⟨ξ,ρ,d,x0,xb,sub_pos.mp ax,r0,r1,dp,du,dl,ms,pe.le,by rw [pe,full];ring,by rwa [nd]⟩,Or.inr f⟩

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section

def demand (S a H Q:ℝ):ℝ:=max (256*H) (max (32*Real.sqrt (S*a/Q)) (64*((S+a)/Q)))

structure Dose (S a H Q b:ℝ) : Prop where
  base:256*H≤b
  square:1024*S*a≤Q*b^2
  linear:64*(S+a)≤Q*b
  upper:Q*b^2≤65536*S*a ∨ Q*b≤2048*(S+a)

lemma dose {S a H Q b:ℝ} (sp:0<S) (ap:0<a) (qp:0<Q) (bad:Q*H≤S+a)
    (lo:demand S a H Q≤b) (hi:b≤2*demand S a H Q):Dose S a H Q b:=by
  have div0:0≤S*a/Q:=div_nonneg (mul_nonneg sp.le ap.le) qp.le
  let t:=Real.sqrt (S*a/Q)
  have t0:0≤t:=Real.sqrt_nonneg _
  have sq:t^2=S*a/Q:=Real.sq_sqrt div0
  have eq:Q*t^2=S*a:=by rw [sq,mul_comm,div_mul_cancel₀ _ qp.ne']
  have h1:256*H≤b:=(le_max_left ..).trans lo
  have h2:32*t≤b:=(le_max_left ..).trans ((le_max_right ..).trans lo)
  have h3:64*((S+a)/Q)≤b:=(le_max_right ..).trans ((le_max_right ..).trans lo)
  refine ⟨h1,?_,?_,?_⟩
  · have bound:=pow_le_pow_left₀ (show 0≤32*t by positivity) h2 2
    nlinarith only [mul_le_mul_of_nonneg_left bound qp.le,eq]
  · have help:=mul_le_mul_of_nonneg_right h3 qp.le
    have f:((S+a)/Q)*Q=S+a:=div_mul_cancel₀ _ qp.ne'
    nlinarith only [help,f]
  · have bu:0≤b:=by linarith only [t0,h2]
    by_cases one:256*H≥max (32*t) (64*((S+a)/Q))
    · right;have short:b≤512*H:=by unfold demand at hi;change b≤2*max (256*H) (max (32*t) (64*((S+a)/Q))) at hi;rw [max_eq_left one] at hi;linarith only [hi]
      nlinarith only [mul_le_mul_of_nonneg_left short qp.le,bad,sp,ap]
    rw [demand,max_eq_right (le_of_not_ge one)] at hi
    by_cases two:32*t≥64*((S+a)/Q)
    · left;change b≤2*max (32*t) (64*((S+a)/Q)) at hi;rw [max_eq_left two] at hi
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bu hi 2) qp.le,eq,mul_nonneg sp.le ap.le]
    · right;change b≤2*max (32*t) (64*((S+a)/Q)) at hi;rw [max_eq_right (le_of_not_ge two)] at hi
      have f:((S+a)/Q)*Q=S+a:=div_mul_cancel₀ _ qp.ne'
      nlinarith only [mul_le_mul_of_nonneg_right hi qp.le,f,sp,ap]

lemma smallDose {S a Q D H b α:ℝ} (ap:0<a) (hp:0<H) (bd:D≤Q)
    (big:2^40≤D) (head:2^30≤α*D)
    (old:S≤Q*H) (strong:D*H≤a) (X:Dose S a H Q b):
    0<b ∧ D*b^2≤65536*a^2 ∧ 32*b≤a ∧ b^2≤α*a^2/2:=by
  have bp:0<b:=by linarith only [X.base,hp]
  have dp:0<D:=by linarith only [big]
  have qp:0<Q:=dp.trans_le bd
  have rel:D*S≤Q*a:=by
    nlinarith only [mul_le_mul_of_nonneg_left old dp.le,mul_le_mul_of_nonneg_left strong qp.le]
  have sq:D*b^2≤65536*a^2:=by
    rcases X.upper with x|x
    · apply le_of_mul_le_mul_left (a:=Q) _ qp
      nlinarith only [mul_le_mul_of_nonneg_left x dp.le,mul_le_mul_of_nonneg_right rel ap.le]
    · have linear:D*b≤4096*a:=by
        apply le_of_mul_le_mul_left (a:=Q) _ qp
        nlinarith only [mul_le_mul_of_nonneg_left x dp.le,rel,mul_le_mul_of_nonneg_right bd ap.le]
      have bsmall:b≤a:=by
        apply le_of_mul_le_mul_left (a:=D) _ dp
        nlinarith only [linear,mul_le_mul_of_nonneg_right big ap.le,ap]
      nlinarith only [mul_le_mul_of_nonneg_right linear bp.le,mul_le_mul_of_nonneg_right bsmall ap.le,sq_nonneg a]
  refine ⟨bp,sq,?_,?_⟩
  · apply le_of_sq_le_sq _ ap.le
    nlinarith only [sq,mul_le_mul_of_nonneg_right big (sq_nonneg b)]
  · apply le_of_mul_le_mul_left (a:=D) _ dp
    nlinarith only [sq,mul_le_mul_of_nonneg_right head (sq_nonneg a),sq_nonneg a]

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma normalized {S a Q H b:ℝ} (sp:0<S) (X:Dose S a H Q b):
    Q*(b/S)^2≤65536*(a/S) ∨ Q*(b/S)≤2048*(1+a/S):=by
  rcases X.upper with upper|upper
  · left; rw [div_pow,←mul_div_assoc,←mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos sp) sp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right upper sp.le]
  · right;rw [←mul_div_assoc,div_le_iff₀ sp]
    have pay:(a/S)*S=a:=div_mul_cancel₀ _ sp.ne'
    nlinarith only [upper,pay]

lemma cutoff {u y Q α:ℝ} (up:0<u) (yp:0<y) (hn:0<α) (big:2^40≤Q)
    (head:2^30≤α*Q) (bad:α*u<2*y)
    (upper:Q*y^2≤65536*u ∨ Q*y≤2048*(1+u)):
    (u≤1 ∨ α^2*Q*(1+u)≤524288) ∧ 2^30*(1+u)≤Q ∧
      64*y≤1 ∧ Q*y^2≤65536*(1+u):=by
  have qp:0<Q:=by linarith only [big]
  have alternative:u≤1 ∨ α^2*Q*(1+u)≤524288:=by
    by_cases small:u≤1
    · exact Or.inl small
    have wide:1<u:=lt_of_not_ge small
    right
    rcases upper with sq|lin
    · have au:α^2*Q*u≤262144:=by
        apply le_of_mul_le_mul_right (a:=u) _ up
        have double:=pow_le_pow_left₀ (mul_nonneg hn.le up.le) bad.le 2
        nlinarith only [mul_le_mul_of_nonneg_left double qp.le,sq]
      nlinarith only [au,mul_le_mul_of_nonneg_left wide.le (mul_nonneg (sq_nonneg α) qp.le)]
    · exfalso
      nlinarith only [mul_lt_mul_of_pos_right bad qp,mul_le_mul_of_nonneg_right head up.le,lin,wide]
  have low:2^30*(1+u)≤Q:=by
    rcases alternative with case1|case2
    · nlinarith only [big,case1]
    · have quad:=pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)^30) head 2
      have cap:2^60*(1+u)≤524288*Q:=by
        nlinarith only [mul_le_mul_of_nonneg_right quad (by linarith only [up]:0≤1+u),
          mul_le_mul_of_nonneg_right case2 qp.le]
      linarith only [cap,qp]
  have tiny:64*y≤1:=by
    rcases upper with sq|lin
    · apply le_of_sq_le_sq _ zero_le_one
      apply le_of_mul_le_mul_left (a:=Q) _ qp
      nlinarith only [sq,low,up]
    · apply le_of_mul_le_mul_left (a:=Q) _ qp
      nlinarith only [lin,low,up]
  refine ⟨alternative,low,tiny,?_⟩
  rcases upper with sq|lin
  · linarith only [sq]
  · nlinarith only [mul_le_mul_of_nonneg_right lin yp.le,
      mul_le_mul_of_nonneg_right tiny (by linarith only [up]:0≤1+u),up]

lemma cropGuard {S a Q D H b α:ℝ} (sp:0<S) (ap:0<a) (bp:0<b) (hn:0<α)
    (bd:D≤Q) (big:2^40≤D) (head:2^30≤α*D) (bad:α*a<2*b) (X:Dose S a H Q b):
    (a/S≤1 ∨ α^2*Q*(1+a/S)≤524288) ∧ 2^30*(1+a/S)≤Q ∧ 64*b≤S ∧
    Q*(b/S)^2≤65536*(1+a/S):=by
  have t:α*(a/S)<2*(b/S):=by
    rw [←mul_div_assoc,←mul_div_assoc];exact div_lt_div_of_pos_right bad sp
  obtain ⟨one,two,three,four⟩:=cutoff (div_pos ap sp) (div_pos bp sp) hn (big.trans bd)
    (head.trans (mul_le_mul_of_nonneg_left bd hn.le)) t (normalized sp X)
  rw [←mul_div_assoc,div_le_iff₀ sp] at three
  exact ⟨one,two,by linarith only [three],four⟩

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma roomGain {S a E Q b H V Sd Ed : ℝ} (sp:0<S) (ap:0<a) (qp:0<Q)
    (bp:0<b) (hp:0<H) (donor:S≤2*Sd) (full:E≤H*S) (hold:Ed≤H*S)
    (en:0≤Ed) (old:S^2≤Q*E) (volume:b^2≤16*V)
    (ceiling:V≤b^2) (whole:Q*H≤S+a) (gen:Dose S a H Q b) (ba:32*b≤a)
    {h:ℝ} (X:Repaired Sd Ed a h b V)
    (mode:X.factor=1 ∨ b≤S):
    let Δ:=X.factor^2*Ed+V-Ed
    b^2≤32*Δ ∧ Δ≤b^2 ∧ (S+X.cut)*(S+a)≤Q*(E+Δ) ∧
      H*(S+X.cut)≤E+Δ ∧ E+Δ≤(S+X.cut)*(a/4):=by
  let Δ:=X.factor^2*Ed+V-Ed
  have fn:0≤1-X.factor:=sub_nonneg.mpr X.factor1
  have budget:(1-X.factor)*Sd≤b:=by nlinarith only [X.mass,X.cut0]
  have spill:(1-X.factor^2)*Ed≤4*b*H:=by
    have less:1-X.factor^2≤2*(1-X.factor):=by nlinarith only [sq_nonneg (1-X.factor)]
    nlinarith only [mul_le_mul_of_nonneg_right less en,mul_le_mul_of_nonneg_right hold fn,
      mul_le_mul_of_nonneg_left donor (mul_nonneg hp.le fn),mul_le_mul_of_nonneg_right budget hp.le]
  have earn:b^2≤32*Δ:=by
    dsimp only [Δ]
    nlinarith only [spill,volume,mul_le_mul_of_nonneg_right gen.base bp.le]
  have small:Δ≤b^2:=by
    dsimp only [Δ]
    nlinarith only [ceiling,mul_le_mul_of_nonneg_right (pow_le_one₀ X.factor0 X.factor1 (n:=2)) en]
  have funded:(S+X.cut)*(S+a)≤Q*(E+Δ):=by
    nlinarith only [old,mul_le_mul_of_nonneg_left earn qp.le,gen.square,
      mul_le_mul_of_nonneg_right gen.linear bp.le,
      mul_le_mul_of_nonneg_right X.cut1 (add_pos sp ap).le,mul_pos sp ap]
  have hs:H*(S+X.cut)≤E+Δ:=by
    apply le_of_mul_le_mul_left (a:=Q) _ qp
    nlinarith only [funded,mul_le_mul_of_nonneg_right whole (add_pos_of_pos_of_nonneg sp X.cut0).le]
  refine ⟨earn,small,funded,hs,?_⟩
  have endb:b≤S+X.cut:=by
    rcases mode with direct|crop
    · have same:=X.mass;rw [direct,mul_one] at same;linarith only [same,sp]
    · linarith only [crop,X.cut0]
  have chan:H+b ≤ a/4:=by linarith only [gen.base,ba,hp]
  nlinarith only [full,small,mul_nonneg hp.le X.cut0,mul_le_mul_of_nonneg_left endb bp.le,
    mul_le_mul_of_nonneg_left chan (add_pos_of_pos_of_nonneg sp X.cut0).le]

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma selected {S a Q D H b V α h Sd Ed E:ℝ} (sp:0<S) (ap:0<a) (hp:0<H)
    (bd:D≤Q) (big:2^40≤D) (an:0<α) (head:2^30≤α*D)
    (rlo:1/2≤h) (rhi:α+h≤1) (old:S≤Q*H) (strong:D*H≤a)
    (bad:Q*H≤S+a) (src:S^2≤Q*E) (ceiling:E≤H*S)
    (half:S≤2*Sd) (dn:0≤Ed) (part:Ed≤E) (flo:b^2≤16*V) (fhi:V≤b^2)
    (X:Dose S a H Q b):
    ∃Y:Repaired Sd Ed a h b V, (2*b≤α*a → Y.factor=1) ∧
      (Y.factor=1 ∨ (a/S≤1 ∨ α^2*Q*(1+a/S)≤524288) ∧ 64*b≤S) ∧
      31/32≤Y.factor ∧ (1-Y.factor)^2*Q≤262144*(1+a/S) ∧
      let Δ:=Y.factor^2*Ed+V-Ed
      b^2≤32*Δ ∧ Δ≤b^2 ∧ (S+Y.cut)*(S+a)≤Q*(E+Δ) ∧
      H*(S+Y.cut)≤E+Δ ∧ E+Δ≤(S+Y.cut)*(a/4):=by
  obtain ⟨bp,bill,price,room⟩:=smallDose ap hp bd big head old strong X
  have qp:0<Q:=by linarith only [bd,big]
  have ep:0<Sd:=by linarith only [half,sp]
  have pos:0<h:=by linarith only [rlo]
  have vn:0≤V:=by nlinarith only [flo,sq_nonneg b]
  have ba:b<a:=by linarith only [bp,price]
  have vb:V≤b*(a*h):=by nlinarith only [fhi,mul_le_mul_of_nonneg_right price bp.le,
    mul_le_mul_of_nonneg_right rlo (mul_nonneg ap.le bp.le),mul_nonneg ap.le bp.le]
  have ins:V≤(1-h)*a^2*h:=by
    nlinarith only [fhi,room,mul_le_mul_of_nonneg_right rhi (mul_nonneg (sq_nonneg a) pos.le),
      mul_le_mul_of_nonneg_right rlo (mul_nonneg an.le (sq_nonneg a))]
  have rt:=roomGain (h:=h) sp ap qp bp hp half ceiling (part.trans ceiling) dn src flo fhi bad X price
  by_cases pure:2*b≤α*a
  · have pure':2*b≤a*(1-h):=by nlinarith only [pure,mul_le_mul_of_nonneg_right rhi ap.le]
    obtain ⟨d,dp,du,dl,pe,pre⟩:=direct (E:=Ed) ap pos bp.le ba vn vb pure'
    have sa:0<a-b:=sub_pos.mpr ba
    have comb:a*h≤(a-b)*d^2:=by
      apply le_of_mul_le_mul_left (a:=a-b) _ sa
      nlinarith only [pe,vb]
    let Y:Repaired Sd Ed a h b V:=⟨b,1,d,bp.le,le_rfl,ba,zero_le_one,le_rfl,dp,du,dl,
      by ring,by simpa using pre,by simpa using pe,vb.trans (mul_le_mul_of_nonneg_left comb bp.le)⟩
    refine ⟨Y,(fun _ => rfl),Or.inl rfl,by change 31/32≤(1:ℝ);norm_num,?_,rt Y (Or.inl rfl)⟩
    dsimp only [Y];norm_num;positivity
  · have guard:=cropGuard sp ap bp an bd big head (lt_of_not_ge pure) X
    have bs:b≤Sd:=by linarith only [guard.2.2.1,half,bp]
    have cv:2*b*Ed≤Sd*V:=by
      have hcap:=mul_le_mul_of_nonneg_left (part.trans ceiling) bp.le
      nlinarith only [hcap,mul_le_mul_of_nonneg_right X.base (mul_nonneg bp.le sp.le),
        mul_le_mul_of_nonneg_left flo sp.le,mul_le_mul_of_nonneg_right half vn,mul_nonneg hp.le (mul_nonneg bp.le sp.le)]
    obtain ⟨Y,_⟩:=flexible ep dn ap pos bp ba vn vb ins (Or.inr ⟨bs,cv⟩)
    have limit:(1-Y.factor)*Sd≤b:=by nlinarith only [Y.mass,Y.cut0]
    have nn:0≤1-Y.factor:=sub_nonneg.mpr Y.factor1
    have cut:(1-Y.factor)*S≤2*b:=by nlinarith only [mul_le_mul_of_nonneg_left half nn,limit]
    have f:1-Y.factor≤2*(b/S):=by rw [←mul_div_assoc,le_div_iff₀ sp];exact cut
    refine ⟨Y,(fun h => False.elim (pure h)),Or.inr ⟨guard.1,guard.2.2.1⟩,?_,?_,rt Y (Or.inr (by linarith only [guard.2.2.1,bp]))⟩
    · apply le_of_mul_le_mul_right (a:=S) _ sp
      nlinarith only [cut,guard.2.2.1]
    · nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn f 2) qp.le,guard.2.2.2]

end
end LogisticRenewal.MixedPilot

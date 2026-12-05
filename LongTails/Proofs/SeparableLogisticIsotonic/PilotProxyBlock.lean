import LongTails.Proofs.SeparableLogisticIsotonic.TerminalReconstruction

namespace LogisticRenewal.MixedPilot
open Motif Weighted PilotFrontier
noncomputable section

lemma proxyRamp {x:ℝ} (xp:0<x) {t:ℕ} (tp:0<t):
    ∃ Y:Recipe,Y.Valid ∧ Y.word=Motif.word (raw x) (fun _=>1) 0 t ∧
      Y.mass=mass x t ∧ Y.energy=work x t ∧ Y.height=work x t / mass x t ∧ Y.fee≤520:=by
  let d:ℕ→ℝ:=fun _=>1
  let p:=raw x
  let e:=pulseEnergy p d
  have m (j):roll p 0 j=mass x j:=by simp [roll,mass,p]
  have w (j):roll e 0 j=work x j:=by simp [roll,work,e,pulseEnergy,d,p]
  have pos i:0<p i:=mul_pos xp (by positivity)
  have price:tests p e 0 t 4:=by
    intro j _ v vp vm
    cases j with
    | zero=>norm_num
    | succ j=>simpa [p,e,value,pulseEnergy,d] using partial_test xp v (fun i=>(vp i).le) vm j
  obtain ⟨Y,bill⟩:=RampGrain.make p d pos (fun _=>by norm_num [d]) (r:=2) (D:=512)
    (by norm_num) (by norm_num) (fun _=>by dsimp [p,raw];rw [pow_succ];ring_nf;exact le_rfl)
    t tp 0 4 (by norm_num) price
  have mp:0<mass x t:=(prices xp le_rfl tp).1
  have ident:height p e 0 t=work x t/mass x t:=by rw [height,m,w]
  have top:=grain_complete pos tp Y (fun j le=>by
    change roll e 0 j≤height p e 0 t*roll p 0 j
    rw [ident,m,w,div_mul_eq_mul_div,le_div_iff₀ mp]
    linarith only [(prices xp le tp).2.2.2])
  exact ⟨Y.R,Y.valid,Y.chronological,Y.mass.trans (m _),Y.energy.trans (w _),top.trans ident,by linarith only [bill]⟩

lemma proxyBlock {M E b x:ℝ} {t:ℕ} (xp:0<x) (tp:0<t) (eqb:mass x t=b)
    (mp:0<M) (ep:0<E) (small:2*b*M≤E) (space:2*b*M≤M^2-E):
    ∃ (B:Block) (d:ℝ), 0<d ∧ d≤1 ∧
      B.tree.word=Motif.word (raw x) (fun _=>1) 0 t++[(M-b,d)] ∧
      B.tree.mass=M ∧ B.tree.energy=E ∧ B.tree.height=E/M ∧ B.tree.fee≤M^2/E+520:=by
  obtain ⟨Y,ok,word,sm,em,ht,fee⟩:=proxyRamp xp tp
  set V:=work x t
  have bp:0<b:=eqb ▸ (prices xp le_rfl tp).1
  have vn:0≤V:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have vu:V≤b^2:=by simpa only [eqb] using (prices xp le_rfl tp).2.2.1
  have tiny:4*b≤M:=by
    apply le_of_mul_le_mul_right (a:=M) _ mp
    nlinarith only [small,space]
  have bm:0<M-b:=by linarith only [tiny,bp]
  have ve:V<E:=by nlinarith only [vu,small,mul_le_mul_of_nonneg_right tiny bp.le,sq_pos_of_pos bp]
  let d:=Real.sqrt ((E-V)/(M-b)^2)
  have dp:0<d:=Real.sqrt_pos.mpr (div_pos (sub_pos.mpr ve) (sq_pos_of_pos bm))
  have ds:d^2=(E-V)/(M-b)^2:=Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ve.le) (sq_nonneg _))
  have energy:((M-b)*d)^2=E-V:=by rw [mul_pow,ds,mul_comm ((M-b)^2),div_mul_cancel₀ _ (sq_pos_of_pos bm).ne']
  have du:d≤1:=by
    apply le_of_sq_le_sq _ zero_le_one
    rw [ds,one_pow,div_le_iff₀ (sq_pos_of_pos bm)]
    nlinarith only [space,vn,sq_nonneg b]
  have budget:(1/d)^2≤M^2/E:=by
    rw [div_pow,one_pow,div_le_div_iff₀ (sq_pos_of_pos dp) ep,one_mul,ds,←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos bm)]
    have lim:=mul_le_mul_of_nonneg_right small (mul_nonneg mp.le bp.le)
    have t:=mul_le_mul_of_nonneg_right tiny (mul_nonneg ep.le bp.le)
    nlinarith only [lim,t,mul_le_mul_of_nonneg_right vu (sq_nonneg M),mul_nonneg (sq_nonneg b) ep.le]
  have cap:Y.height≤E/M:=by
    rw [ht,eqb,div_le_div_iff₀ bp mp]
    nlinarith only [mul_le_mul_of_nonneg_right vu mp.le,mul_le_mul_of_nonneg_right small bp.le,mul_nonneg (sq_nonneg b) mp.le]
  obtain ⟨B,wordB,smB,emB,htB,feeB⟩:=Seal.markBlock Y zero_lt_one bm dp du mp ep ok (Seal.fnon _)
    (by rw [one_mul,sm,eqb];ring) (by rw [em,energy];ring)
    (by simpa using cap)
  refine ⟨B,d,dp,du,?_,smB,emB,htB,by linarith only [feeB,fee,budget]⟩
  simpa only [one_mul,List.map_id_fun',id_eq,word] using wordB

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma sponsorSpace {a S E R:ℝ} (sp:0<S) (ap:0<a) (rp:0≤R) (rise:a≤R*S) (pre:E≤a*S):
    (S+a)^2≤(R+1)*((S+a)^2-(E+a^2)):=by
  nlinarith only [mul_le_mul_of_nonneg_left pre (by linarith only [rp]:0≤R+1),
    mul_le_mul_of_nonneg_right rise (add_pos sp ap).le]

lemma joinedSpace {M N E V σ K P:ℝ} (mp:0<M) (np:0<N) (ns:N≤M) (vn:V≤N^2)
    (small:4*σ≤N) (sn:0≤σ) (kn:0≤K) (pp:0≤P) (room:M^2≤P*(M^2-E)):
    (M+N-σ)^2≤4*P*((M+N-σ)^2-(E+V-K)):=by
  have gain:M^2-E+M*N≤(M+N-σ)^2-(E+V-K):=by
    nlinarith only [vn,mul_le_mul_of_nonneg_right small mp.le,mul_le_mul_of_nonneg_right ns sn,
      kn,sq_nonneg σ]
  have pn:0≤M+N-σ:=by linarith only [mp,np,small]
  have bound:=pow_le_pow_left₀ pn (show M+N-σ≤2*M by linarith only [ns,sn]) 2
  nlinarith only [bound,room,mul_le_mul_of_nonneg_left gain pp,mul_nonneg pp (mul_nonneg mp.le np.le)]

lemma pricedProxy {M E P previous:ℝ} {J:ℕ} (mp:0<M) (ep:0<E) (pp:1≤P)
    (pv:0<previous) (rent:M^2≤P*E) (space:M^2≤P*(M^2-E))
    (steps:M/(2*P)≤previous*((2:ℝ)^(J+1)-1)):
    ∃ (B:PilotFrontier.Block) (x d:ℝ) (t:ℕ), 0<t ∧ t≤J+1 ∧ 0<x ∧ x≤previous ∧
      min previous (M/(2*P))/3≤x ∧ 0<d ∧ d≤1 ∧
      B.tree.word=Motif.word (raw x) (fun _=>1) 0 t++[(M-M/(2*P),d)] ∧
      M-M/(2*P)≤4*P*raw x (t-1) ∧ M/2≤M-M/(2*P) ∧
      B.tree.mass=M ∧ B.tree.energy=E ∧ B.tree.height=E/M ∧ B.tree.fee≤M^2/E+520:=by
  let b:=M/(2*P)
  have pos:0<P:=zero_lt_one.trans_le pp
  have bp:0<b:=div_pos mp (by positivity)
  have eq:2*P*b=M:=by dsimp [b];field_simp
  have upper:2*b*M≤E:=by
    apply le_of_mul_le_mul_left (a:=P) _ pos
    nlinarith only [congrArg (fun v:ℝ=>v*M) eq,rent]
  have reserve:2*b*M≤M^2-E:=by
    apply le_of_mul_le_mul_left (a:=P) _ pos
    nlinarith only [congrArg (fun v:ℝ=>v*M) eq,space]
  obtain ⟨x,t,tp,tu,xp,lim,low,total⟩:=chooseDyad bp pv steps
  obtain ⟨B,d,dp,du,w,m,e,h,fee⟩:=proxyBlock xp tp total mp ep upper reserve
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero tp.ne'
  have slope:b≤2*raw x k:=by
    rw [←total,show mass x (k+1)=mass x k+raw x k from Finset.sum_range_succ ..,←(totals x k).1]
    linarith only [xp]
  refine ⟨B,x,d,k+1,tp,tu,xp,lim,low,dp,du,w,?_,?_,m,e,h,fee⟩
  · change M-b≤4*P*raw x k
    nlinarith only [mul_le_mul_of_nonneg_left slope pos.le,eq,bp]
  · change M/2≤M-b
    nlinarith only [eq,mul_le_mul_of_nonneg_right pp bp.le]

end
end LogisticRenewal.MixedPilot

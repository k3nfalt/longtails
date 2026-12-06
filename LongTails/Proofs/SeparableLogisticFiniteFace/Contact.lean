import LongTails.Proofs.SeparableLogisticFiniteFace.Five.Payment
import LongTails.Proofs.SeparableLogisticFirstCollision

section
open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticFiniteFace
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
lemma physical {n:ℕ}(x:Fin n→E)(U:E){c m B h κ:ℝ}(bp:0<B)(sz:∀i,‖x i‖≤1)
    (cc:‖U‖^2≤c)(cu:c≤23/5)(sep:∀i,1≤⟪U,x i⟫)(nr:6≤n)(nu:n≤24)
    (nB:(n:ℝ)/B≤1/100)(heatB:(n:ℝ)/B≤m/1000)
    {t:ℕ}(ht:1≤t)(live:∀s,1≤s→s<t→m≤∑i,weight x B s i)(cap:total x B t≤250)
    {i j:Fin n}(ij:i≠j)(weak:⟪x i,x j⟫≤κ)(kp:0≤κ)(ku:κ≤1/100)
    (hp:0≤h)(hu:h≤1/100000)(pi:⟪point x B t,x i⟫≤h)(pj:⟪point x B t,x j⟫≤h):
    let e:=(1/2:ℝ) • (x i+x j)
    let b:=((n:ℝ)-2)/2
    let A:=b^2-‖point x B 1-e‖^2
    let C:=2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)
    (total x B t-n/2)/100+A/2+max 0 (-⟪x i,x j⟫)+max 0 (1/2-‖e‖^2)
      ≤(b^2-1/2)*(c-C)+3000*(κ+h) := by
  intro e b A C
  let P:=point x B t
  let M:=total x B t
  have us:1≤⟪U,e⟫ := by dsimp only [e];rw [real_inner_smul_right,inner_add_right];linarith only [sep i,sep j]
  have hot:⟪P,e⟫≤h := by dsimp only [e];rw [real_inner_smul_right,inner_add_right];linarith only [pi,pj]
  have sp:M≤⟪U,P⟫ := by
    have z:=mixRead x U (coeff x B t) (coeff_nonneg x B t) sep
    dsimp only [mix] at z;rw [←point_eq] at z;exact z
  have nr':6≤(n:ℝ):=by exact_mod_cast nr
  have nu':(n:ℝ)≤24:=by exact_mod_cast nu
  have initial:=SeparableLogisticFirstFaceEnergy.initial x B
  simp only [Fintype.card_fin] at initial
  have M0 : (n:ℝ)/2≤M:=initial ▸ total_mono x B ht
  have ap:0<‖e‖^2 := by
    apply sq_pos_of_pos;apply norm_pos_iff.mpr;intro z;rw [z,inner_zero_right] at us;norm_num at us
  have ang:‖e‖^2≤(1+⟪x i,x j⟫)/2 := by
    dsimp only [e];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ)),mul_pow,norm_add_sq_real]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (sz i) 2,pow_le_pow_left₀ (norm_nonneg _) (sz j) 2]
  have a51:‖e‖^2≤51/100:=by linarith only [ang,weak,ku]
  have z:=tangent U P e (by linarith only [M0,nr']:0≤M) ap rfl cc us sp hot hp
    (by nlinarith only [M0,nr',mul_le_mul_of_nonneg_right cu hp,hu] : 0≤M-c*h)
  have w:‖P‖^2≤‖P-e‖^2-‖e‖^2+2*h := by rw [norm_sub_sq_real];linarith only [hot]
  have A0:0≤A := by dsimp only [A,b,e];linarith only [SeparableLogisticFirstCollision.initial x sz B ij]
  have led:=ledger x U e bp (cc.trans cu) sz sep us a51 (by simpa using nr)
    (by simpa using nB) (by simpa using heatB) ht live
  rw [initial] at led
  have f:=payment nr' nu' ((sq_nonneg _).trans cc) cu M0 cap ap a51 ang weak kp hp hu A0 z.1
    (z.2.trans (mul_le_mul_of_nonneg_left w z.1))
    (by dsimp only [A,b,M,P];linarith only [led] :
      (8/3)*(‖P-e‖^2-((((n:ℝ)-2)/2)^2-A))+(M-(n:ℝ)/2)/10≤M^2-((n:ℝ)/2)^2)
  dsimp only at f
  convert f using 1; dsimp only [C,b,M]; ring
lemma physicalAll (rule : Five.ExactFee) {n : ℕ} (x : Fin n → E) (U : E) {c m B h κ : ℝ}
    (bp : 0 < B) (sz : ∀ i, ‖x i‖ ≤ 1) (cc : ‖U‖^2 ≤ c)
    (band : c - (2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)) ≤ 1/10^15)
    (older : 6 ≤ n → c ≤ 23/5) (sep : ∀ i, 1 ≤ ⟪U,x i⟫) (nr : 5 ≤ n) (nu : n ≤ 24)
    (nB : (n:ℝ)/B ≤ 1/10000) (heatB : (n:ℝ)/B ≤ m/100000)
    {t : ℕ} (ht : 1 ≤ t) (live : ∀ s, 1 ≤ s → s < t → m ≤ ∑ i,weight x B s i)
    (cap : total x B t ≤ 250) {i j : Fin n} (ij : i ≠ j) (weak : ⟪x i,x j⟫ ≤ κ)
    (kp : 0 ≤ κ) (ku : κ ≤ 1/10^15) (hp : 0 ≤ h) (hu : h ≤ 1/100000)
    (pi : ⟪point x B t,x i⟫ ≤ h) (pj : ⟪point x B t,x j⟫ ≤ h) :
    let e := (1/2:ℝ) • (x i+x j)
    let b := ((n:ℝ)-2)/2
    let A := b^2-‖point x B 1-e‖^2
    let C := 2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)
    (total x B t-n/2)/4000+A/8+max 0 (-⟪x i,x j⟫)+max 0 (1/2-‖e‖^2) ≤
      (b^2-1/2)*(c-C)+3000*(κ+h) := by
  rcases Nat.eq_or_lt_of_le nr with eq|large
  · subst n
    have bnd := (div_le_iff₀ bp).1 nB
    have temp := (div_le_iff₀ bp).1 heatB
    have price : c ≤ 39/7+1/10^15 := by norm_num at band; linarith only [band]
    have pay := Five.contact rule x U t ht (by norm_num at bnd;linarith only [bnd])
      (by norm_num at temp; nlinarith only [temp]) cc price sz sep i j ij weak kp ku hp hu pi pj cap live
    norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at pay ⊢
    convert pay using 1
  · have six : 6 ≤ n := by omega
    have mp : 0 ≤ m := by
      have z : 0 ≤ (n:ℝ)/B := by positivity
      linarith only [heatB,z]
    have h := physical x U bp sz cc (older six) sep six nu (by linarith only [nB])
      (by linarith only [heatB,mp]) ht live cap ij weak kp (by linarith only [ku]) hp hu pi pj
    dsimp only at h ⊢
    have a := SeparableLogisticFirstCollision.initial x sz B ij
    have b := SeparableLogisticFirstFaceEnergy.initial x B
    rw [Fintype.card_fin] at b
    linarith only [h,a,total_mono x B ht,b]

end LongTails.Proofs.SeparableLogisticFiniteFace
end

section
open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticFiniteFace
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
lemma helpers {n:ℕ}(x:Fin n→E)(B:ℝ)(sz:∀i,‖x i‖≤1){i j:Fin n}(ij:i≠j)(nr:5≤n)
    (weak:⟪x i,x j⟫≤1/100)
    {t:ℕ}(_ht:1≤t)
    (dr:total x B t-(n:ℝ)/2≤1/10)
    (loss:(((n:ℝ)-2)/2)^2-‖point x B 1-(1/2:ℝ) • (x i+x j)‖^2≤1/100):
    ∀ k,i≠k→j≠k→1/4≤‖x k‖^2 ∧ ∀ s,1≤s→s≤t→1/10≤⟪point x B s,x k⟫ := by
  intro k ik jk
  let F:=(Finset.univ.erase i).erase j
  let e:=(1/2:ℝ) • (x i+x j)
  let H:=point x B 1-e
  let b:=((n:ℝ)-2)/2
  obtain ⟨_,card,split⟩:=SeparableLogisticFirstFaceTail.separate ij
  have fc:(F.card:ℝ)+2=n:=by exact_mod_cast card
  have mem:k∈F:=by simp [F,ik.symm,jk.symm]
  have first l:coeff x B 1 l=1/2:=by simp [coeff,weight,point]
  have eq:H=∑ l∈F,(1/2:ℝ) • x l:=by
    dsimp only [H,e];rw [point_eq,split];simp_rw [first];rw [smul_add];abel
  have each l:‖(1/2:ℝ) • x l‖≤1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))];linarith only [sz l]
  have sumcap (G:Finset (Fin n)) : ‖∑ l∈G,(1/2:ℝ) • x l‖≤(G.card:ℝ)/2 := by
    have bd:=(norm_sum_le G _).trans (Finset.sum_le_sum (s:=G) (fun l _=>each l))
    rw [Finset.sum_const,nsmul_eq_mul] at bd;linarith only [bd]
  have Hcap:‖H‖≤b := by rw [eq];have z:=sumcap F;dsimp only [b];linarith only [fc,z]
  have bn:3/2≤b:=by
    have nn:5≤(n:ℝ):=by exact_mod_cast nr
    dsimp only [b];linarith only [nn]
  have one:(F.erase k).card+1=F.card:=Finset.card_erase_add_one mem
  have one':((F.erase k).card:ℝ)+1=F.card:=by exact_mod_cast one
  have cut:‖H-(1/2:ℝ) • x k‖≤b-1/2 := by
    rw [eq,←Finset.sum_erase_add F _ mem,add_sub_cancel_right]
    have z:=sumcap (F.erase k);dsimp only [b];linarith only [fc,one',z]
  have sq:=pow_le_pow_left₀ (norm_nonneg _) cut 2
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))] at sq
  change b^2-‖H‖^2≤1/100 at loss
  have read:b-26/100≤⟪H,x k⟫:=by nlinarith only [sq,loss,sq_nonneg ‖x k‖]
  have hi:=real_inner_le_norm H (x k)
  have lx:1/2≤‖x k‖:=by
    by_contra! low
    have lim:=mul_le_mul Hcap low.le (norm_nonneg _) (by linarith only [bn])
    nlinarith only [lim,hi,read,bn]
  refine ⟨by nlinarith only [pow_le_pow_left₀ (by norm_num:0≤(1/2:ℝ)) lx 2],?_⟩
  intro s hs st
  have eo:‖e‖≤4/5:=by
    have sq : ‖e‖^2 ≤ 51/100 := by
      dsimp only [e];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ)),mul_pow,norm_add_sq_real]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (sz i) 2,pow_le_pow_left₀ (norm_nonneg _) (sz j) 2,weak]
    nlinarith only [sq,sq_nonneg (‖e‖-4/5)]

  have eL: -(4/5:ℝ)≤⟪e,x k⟫ := by
    have zz:=(abs_le.mp (abs_real_inner_le_norm e (x k))).1
    linarith only [zz,mul_le_mul eo (sz k) (norm_nonneg _) (by norm_num)]
  have h0:=read
  dsimp only [H] at h0;rw [inner_sub_left] at h0
  have mv:=(abs_le.mp (margin_move x B sz hs k)).1
  have initial:=SeparableLogisticFirstFaceEnergy.initial x B
  simp only [Fintype.card_fin] at initial
  rw [initial] at mv
  linarith only [mv,total_mono x B st,dr,h0,eL,bn]
end LongTails.Proofs.SeparableLogisticFiniteFace
end

section
open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticFiniteFace
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
lemma arrival {n:ℕ}(x:Fin n→E)(sz:∀i,‖x i‖≤1){B θ:ℝ}(bp:0<B)(tp:0<θ)
    {i j:Fin n}(ij:i≠j){t:ℕ}(hit:θ≤weight x B (t+1) i)
    (cold:∀ k,i≠k→j≠k→weight x B t k≤θ):
    let b:=max 0 (-⟪x i,x j⟫)
    ⟪point x B t,x i⟫≤b*weight x B t j+n*θ+1/(B*θ) := by
  intro b
  let F:=(Finset.univ.erase i).erase j
  obtain ⟨_,card,split⟩:=SeparableLogisticFirstFaceTail.separate ij
  have fc:(F.card:ℝ)+2=n:=by exact_mod_cast card
  have q k:0≤weight x B t k:=Real.sigmoid_nonneg _
  have xy : -b≤⟪x j,x i⟫ := by dsimp only [b];linarith only [le_max_right 0 (-⟪x i,x j⟫),real_inner_comm (x i) (x j)]
  have cl: ∀k∈F,-θ≤weight x B t k*⟪x k,x i⟫:=by
    intro k mem
    have cs:=cold k (Finset.mem_erase.mp (Finset.mem_erase.mp mem).2).1.symm (Finset.mem_erase.mp mem).1.symm
    have unit:‖x k‖*‖x i‖≤1:=by simpa using mul_le_mul (sz k) (sz i) (norm_nonneg _) zero_le_one
    have inc:-(1:ℝ)≤⟪x k,x i⟫ := by linarith only [(abs_le.mp (abs_real_inner_le_norm (x k) (x i))).1,unit]
    nlinarith only [mul_le_mul_of_nonneg_left inc (q k),cs]
  have ds:=Finset.sum_le_sum cl
  simp only [Finset.sum_const,nsmul_eq_mul] at ds
  have score:=margin_touched x bp tp (t+1) i hit
  change ⟪point x B t+∑k,weight x B t k • x k,x i⟫≤_ at score
  rw [inner_add_left,sum_inner] at score
  simp only [real_inner_smul_left] at score
  rw [split _,real_inner_self_eq_norm_sq] at score
  nlinarith only [score,ds,mul_le_mul_of_nonneg_left xy (q j),mul_nonneg (q i) (sq_nonneg ‖x i‖),
    mul_le_mul_of_nonneg_right (show (F.card:ℝ)≤n by linarith only [fc]) tp.le]
end LongTails.Proofs.SeparableLogisticFiniteFace
end

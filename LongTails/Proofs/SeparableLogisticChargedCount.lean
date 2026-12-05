import LongTails.Proofs.SeparableLogisticChainCount
import LongTails.Proofs.SeparableLogisticChargedChain
import LongTails.Proofs.SeparableLogisticFourthPulseChronology

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticReferenceChain
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.SeparableLogisticBinomialCount
open LongTails.Proofs.SeparableLogisticWeakPairs
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticChargedCount

lemma leaf {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ) (x : Fin p.n → Point p)
    (hrow : x=row D.val) {B θ m loss e κ : ℝ} (T F : ℕ) (hx : ∀ i,‖x i‖≤1)
    (hθ : 0<θ) (hB : 0<B) (hm : 0<m) (he : 0≤e) (hk : 0<κ) (hk' : κ≤1)
    (hsize : (p.n:ℝ)*θ≤κ*m/8) (htau : 1/(B*θ)≤κ*m/4)
    (hsmall : (p.n:ℝ)*θ≤e*m) (hτ : 1/(B*θ)≤e*m)
    (hmass : ∀ t<T,m≤∑ i,weight x B t i) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hT : σ F≤T) (hfeas : ∀ k≤F,∀ i,0≤⟪point x B (σ k),x i⟫)
    (q s l : ℕ) (P : Chain x B m loss e (σ s) q)
    (hterm : (q:ℝ)+2-loss+(q+6)*e+2*κ≤((q:ℝ)+2)^2*(p.γ/p.R)^2)
    (hend : s+l≤F) (hslow : total x B (σ (s+l))-total x B (σ s)≤P.H) : l≤1 := by
  by_contra! h
  have hn := hσ (show s<s+1 by omega)
  have h2 := hσ (show s+1<s+l by omega)
  have ht := (hσ.monotone hend).trans hT
  have hinc : (∑ i,weight x B (σ s) i) ≤ P.H := by
    have hh := total_mono x B (show σ s+1≤σ (s+l) by omega)
    rw [total_succ] at hh; linarith only [hh,hslow]
  apply acute_step x (σ s) hx hB hθ hm hk hk' (by simpa using hsize) htau
    (hfeas s (by omega)) (hmass _ (by omega)) (hmass _ (by omega))
  intro i hi j hj
  subst x
  exact SeparableLogisticChainPair.pair D hR hγ P hm hB hθ he hsmall hτ hinc hterm hk i j hi hj

lemma depth {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ) (x : Fin p.n → Point p)
    (hrow : x=row D.val) {B θ m e κ : ℝ} (T F : ℕ) (hx : ∀ i,‖x i‖≤1)
    (hθ : 0<θ) (hB : 0<B) (hm : 0<m) (he : 0≤e) (hk : 0<κ) (hk' : κ≤1)
    (hsize : (p.n:ℝ)*θ≤κ*m/8) (htau : 1/(B*θ)≤κ*m/4)
    (hsmall : (p.n:ℝ)*θ≤e*m) (hτ : 1/(B*θ)≤e*m) (hwork : 2*(p.n:ℝ)*T/B≤e*m^2)
    (hmass : ∀ t<T,m≤∑ i,weight x B t i) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hT : σ F≤T) (hfeas : ∀ k≤F,∀ i,0≤⟪point x B (σ k),x i⟫)
    (j0 n0 : ℕ) {δ ϑ α τ R : ℝ} (dp : 0<δ) (dj : δ*2^j0≤1) (dh : δ≤1/2) (nd : ϑ≤n0*δ)
    (j1 : 1≤j0) (ha : 1≤α) (ht : 1≤τ) (t2 : 2≤R) (hp : τ^n0≤R) (h1 : 1≤(α-1)*R*τ)
    (h2 : R+1+α^(j0-1)≤α^j0*R) :
    ∀ (k r q s l i : ℕ) (loss lam : ℝ) (P : Chain x B m loss e (σ s) q), i<n0 →
      lam+i*δ≤loss →
      ((q+r:ℕ):ℝ)+2-lam+(((q+r:ℕ):ℝ)+6)*e+2*κ≤(((q+r:ℕ):ℝ)+2)^2*(p.γ/p.R)^2 →
      (2*((q+r:ℕ):ℝ)+5)*(p.γ/p.R)^2≤1+e+ϑ →
      s+l≤F → total x B (σ (s+l))-total x B (σ s)≤P.H →
      total x B (σ (s+l))-total x B (σ s)<2^k*m →
      (l:ℝ)+1≤3*α^k*(R^r*τ^(n0-i)) := by
  let S := fun a => total x B (σ a)
  have hmono : Monotone S := fun i j hij => total_mono x B (hσ.monotone hij)
  have first (s : ℕ) (hs : s<F) : m≤S (s+1)-S s := by
    have hst := hσ (show s<s+1 by omega)
    have hh := total_mono x B (Nat.succ_le_of_lt hst)
    rw [total_succ] at hh
    have hl := (hσ.monotone (show s+1≤F by omega)).trans hT
    dsimp only [S]; linarith only [hh,hmass _ (hst.trans_le hl)]
  have nu : 0≤(p.γ/p.R)^2 := sq_nonneg _
  have tp : ∀ n : ℕ,1≤τ^n := fun n=>one_le_pow₀ ht
  have ap : ∀ n : ℕ,1≤α^n := fun n=>one_le_pow₀ ha
  have R1 : 1≤R := by linarith only [t2]
  have rp : ∀ n : ℕ,1≤R^n := fun n=>one_le_pow₀ R1
  have a0 : 0≤α-1 := by linarith only [ha]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro r q s l i loss lam P hi hlam hterm hbuy hend hslow hcap
  have Epos : 1≤R^r*τ^(n0-i) := one_le_mul_of_one_le_of_one_le (rp r) (tp _)
  rcases Nat.eq_zero_or_pos k with k0 | kpos
  · subst k0
    have hzero : l=0 := by
      by_contra! h
      have hstep := first s (by omega)
      have hs := hmono (show s+1≤s+l by omega)
      change S (s+l)-S s<2^0*m at hcap
      linarith only [hstep,hs,hcap]
    subst hzero
    simp only [Nat.cast_zero,zero_add,pow_zero,mul_one]
    linarith only [Epos]
  obtain ⟨k,rfl⟩ : ∃ k',k=k'+1 := ⟨k-1,by omega⟩
  cases r with
  | zero =>
    have small : l≤1 := leaf D hR hγ x hrow T F hx hθ hB hm he hk hk' hsize htau hsmall hτ hmass σ hσ
      hT hfeas q s l P (by
        simp only [Nat.add_zero] at hterm
        have : 0≤(i:ℝ)*δ := by positivity
        linarith only [hterm,hlam,this]) hend hslow
    have l1 : (l:ℝ)≤1 := by exact_mod_cast small
    have x1 := one_le_mul_of_one_le_of_one_le (ap (k+1)) Epos
    linarith only [l1,x1]
  | succ r =>
    let A := 2^k*m
    have hA : 0<A := by dsimp only [A]; positivity
    have hcap' : S (s+l)-S s < 2*A := by
      change S (s+l)-S s<2^(k+1)*m at hcap
      dsimp only [A]; rw [pow_succ] at hcap; linarith only [hcap]
    set W := τ^(n0-i) with Wdef
    have Wp : 1≤W := tp _
    set Gs := R^r*W with Gsdef
    have Gsp : 1≤Gs := one_le_mul_of_one_le_of_one_le (rp r) Wp
    have GG : R^(r+1)*W=R*Gs := by rw [Gsdef,pow_succ]; ring
    rw [GG]
    have step : α^(k+1)=α^k*α := pow_succ _ _
    have Ak := ap k
    by_cases hcut : A≤S (s+l)-S s
    swap
    · have hleft := ih k (by omega) (r+1) q s l i loss lam P hi hlam hterm hbuy hend hslow
        (lt_of_not_ge hcut)
      rw [←Wdef,GG] at hleft
      have pos : 0≤3*α^k*(R*Gs) := by positivity
      rw [step]
      nlinarith only [hleft,pos,ha]
    obtain ⟨j,hj,hleft,hright⟩ := crossing S s l hA hcut
    let u := s+(j+1)
    let v := l-(j+1)
    have huv : u+v=s+l := by dsimp only [u,v]; omega
    have hsu : s<u := by dsimp only [u]; omega
    have hue : u≤s+l := by dsimp only [u]; omega
    have hprefix := hmono hue
    let M := S u-S s
    have MA : A≤M := hright
    have M2 : M<2*A := by dsimp only [M]; linarith only [hprefix,hcap']
    have MH : M≤P.H := by
      change S (s+l)-S s≤P.H at hslow
      dsimp only [M]; linarith only [hprefix,hslow]
    have hM := first s (by omega)
    have hgrow := hmono (show s+1≤u by omega)
    have Mm : m≤M := by dsimp only [M]; linarith only [hM,hgrow]
    have uT : σ u≤T := (hσ.monotone (hue.trans hend)).trans hT
    have sufH : S (u+v)-S u≤M := by
      rw [huv]; dsimp only [M]; linarith only [hcap',hright]
    have sufA : S (u+v)-S u<2^k*m := by
      rw [huv]; change S (s+l)-S u<A; linarith only [hcap',hright]
    have cast1 : ((q+1+r:ℕ):ℝ)=((q+(r+1):ℕ):ℝ) := by congr 1; omega
    have lv : (l:ℝ)+1=((j:ℝ)+1)+((v:ℝ)+1) := by
      have : l=j+1+v := by dsimp only [v]; omega
      rw [this]; push_cast; ring
    by_cases flat : ∀ w, s≤w → w<u → S (w+1)-S w≤(1-δ)*M
    · have capped (c : ℕ) (lo : σ s≤c) (hi' : c<σ u) :
          SeparableLogisticIntervalEnergy.mass x B c≤(1-δ)*(total x B (σ u)-total x B (σ s)) := by
        obtain ⟨a,au,alo,ahi⟩ := SeparableLogisticFourthPulseChronology.clock_interval
          (fun w=>σ (s+w)) (j+1) c (by simpa using lo) (by simpa [u] using hi')
        have left := total_mono x B alo
        have right := total_mono x B ahi
        rw [total_succ] at right
        have h := flat (s+a) (by omega) (by dsimp only [u]; omega)
        change (∑ w,weight x B c w)≤_
        dsimp only [S,M] at h
        rw [show s+a+1=s+(a+1) by omega] at h
        linarith only [left,right,h]
      let P' := SeparableLogisticChargedChain.extend x P hB hm he hx (hfeas s (by omega))
        (hσ.monotone hsu.le) uT Mm MH hwork capped
      have hleft' := ih k (by omega) (r+1) q s j i loss lam P hi hlam hterm hbuy (by omega) (by
        have hle := hmono (show s+j≤s+l by omega)
        change S (s+j)-S s≤P.H
        change S (s+l)-S s≤P.H at hslow
        linarith only [hslow,hle]) hleft
      rw [←Wdef,GG] at hleft'
      have We : n0-i=(n0-(i+1))+1 := by omega
      set Wm := τ^(n0-(i+1)) with Wmdef
      have Wmp : 1≤Wm := tp _
      have WW : W=Wm*τ := by rw [Wdef,We,pow_succ]
      have c3 : 0≤3*α^k := by positivity
      have suffix : (v:ℝ)+1≤3*α^k*(R*Gs)*(α-1) := by
        by_cases room : i+1<n0
        · have hr := ih k (by omega) r (q+1) u v (i+1) (loss+δ) lam P' room (by
            push_cast; linarith only [hlam]) (by rw [cast1]; exact hterm) (by rw [cast1]; exact hbuy)
            (huv ▸ hend) sufH sufA
          rw [←Wmdef] at hr
          have base : 0≤R^r*Wm := by positivity
          have key := mul_le_mul_of_nonneg_left h1 base
          have id : 3*α^k*(R*Gs)*(α-1)=3*α^k*(R^r*Wm*((α-1)*R*τ)) := by rw [Gsdef,WW]; ring
          rw [id]
          nlinarith only [hr,mul_le_mul_of_nonneg_left key c3]
        · have last : i+1=n0 := by omega
          have W1 : W=τ := by rw [Wdef,show n0-i=1 by omega,pow_one]
          cases r with
          | zero =>
            have small : v≤1 := leaf D hR hγ x hrow T F hx hθ hB hm he hk hk' hsize htau hsmall hτ
              hmass σ hσ hT hfeas (q+1) u v P' (by
                have c0 : ((q+(0+1):ℕ):ℝ)=(q:ℝ)+1 := by push_cast; ring
                rw [c0] at hterm
                have : 0≤(i:ℝ)*δ := by positivity
                push_cast
                linarith only [hterm,hlam,this,dp]) (huv ▸ hend) sufH
            have v1 : (v:ℝ)≤1 := by exact_mod_cast small
            have id : 3*α^k*(R*Gs)*(α-1)=3*α^k*((α-1)*R*τ) := by rw [Gsdef,W1]; ring
            rw [id]
            nlinarith only [v1,h1,Ak,mul_le_mul Ak h1 zero_le_one (by linarith only [Ak])]
          | succ r' =>
            have cz : ((q+1+r':ℕ):ℝ)+1=((q+(r'+1+1):ℕ):ℝ) := by push_cast; ring
            have bought : ((q+1+r':ℕ):ℝ)+2-(lam+ϑ)+(((q+1+r':ℕ):ℝ)+6)*e+2*κ≤
                (((q+1+r':ℕ):ℝ)+2)^2*(p.γ/p.R)^2 := by
              rw [←cz] at hterm hbuy
              nlinarith only [hterm,hbuy,nu]
            have buy' : (2*((q+1+r':ℕ):ℝ)+5)*(p.γ/p.R)^2≤1+e+ϑ := by
              rw [←cz] at hbuy
              nlinarith only [hbuy,nu]
            have hr := ih k (by omega) r' (q+1) u v 0 (loss+δ) (lam+ϑ) P' (by omega) (by
              have e1 : (n0:ℝ)=(i:ℝ)+1 := by exact_mod_cast last.symm
              rw [e1] at nd
              simp only [Nat.cast_zero,zero_mul,add_zero]
              linarith only [hlam,nd]) bought buy' (huv ▸ hend) sufH sufA
            rw [Nat.sub_zero] at hr
            have base : 0≤R^r' := by positivity
            have s1 := mul_le_mul_of_nonneg_left hp base
            have s2 := mul_le_mul_of_nonneg_left h1 (show 0≤R^r'*R by positivity)
            have id : 3*α^k*(R*Gs)*(α-1)=3*α^k*(R^r'*R*((α-1)*R*τ)) := by
              rw [Gsdef,W1,pow_succ]; ring
            rw [id]
            nlinarith only [hr,mul_le_mul_of_nonneg_left s1 c3,mul_le_mul_of_nonneg_left s2 c3]
      rw [lv,step]
      nlinarith only [hleft',suffix]
    · push Not at flat
      obtain ⟨w,sw,wu,big⟩ := flat
      have wj : w≤s+j := by dsimp only [u] at wu; omega
      have Sw1 : S (w+1)≤S u := hmono (by omega)
      have Ssw : S s≤S w := hmono sw
      have pre : S w-S s<δ*M := by dsimp only [M] at big ⊢; linarith only [big,Sw1]
      let P' := extend x P hB hm he hx (hfeas s (by omega)) (hσ.monotone hsu.le) uT Mm MH
        (by simpa using hwork)
      have hr := ih k (by omega) r (q+1) u v i loss lam P' hi hlam (by rw [cast1]; exact hterm)
        (by rw [cast1]; exact hbuy) (huv ▸ hend) sufH sufA
      rw [←Wdef,←Gsdef] at hr
      have c3 : 0≤3*α^k*Gs := by positivity
      by_cases deep : j0≤k+1
      · obtain ⟨k',hk'⟩ : ∃ k',k+1=k'+j0 := ⟨k+1-j0,by omega⟩
        have two : (2:ℝ)^(k+1)=2^k'*2^j0 := by rw [hk',pow_add]
        have capδ : δ*M<2^k'*m := by
          have e1 : 2*A=2^k'*2^j0*m := by dsimp only [A]; rw [←two,pow_succ]; ring
          have pos : 0<(2:ℝ)^k'*m := by positivity
          nlinarith only [M2,e1,dj,dp,pos,mul_le_mul_of_nonneg_left dj pos.le]
        have kk : k=k'+(j0-1) := by omega
        have ak : α^k=α^k'*α^(j0-1) := by rw [←pow_add,←kk]
        have ak1 : α^(k+1)=α^k'*α^j0 := by rw [hk',pow_add]
        obtain ⟨pl,hpl⟩ : ∃ pl,w=s+pl := ⟨w-s,by omega⟩
        have hpre := ih k' (by omega) (r+1) q s pl i loss lam P hi hlam hterm hbuy (by omega) (by
          rw [←hpl]; change S w-S s≤P.H
          have := hmono (show w≤s+l by omega)
          change S (s+l)-S s≤P.H at hslow
          linarith only [this,hslow]) (by
          rw [←hpl]; change S w-S s<_; linarith only [pre,capδ])
        rw [←Wdef,GG] at hpre
        have c4 : 0≤3*α^k'*Gs := by positivity
        have fin := mul_le_mul_of_nonneg_left h2 c4
        by_cases top : w=s+j
        · have jp : j=pl := by omega
          rw [lv,jp,ak1]
          rw [ak] at hr
          nlinarith only [hpre,hr,fin,c4]
        · have wlt : w<s+j := by omega
          let b := w+1
          obtain ⟨len,hlen⟩ : ∃ len,s+j=b+len := ⟨s+j-b,by dsimp only [b]; omega⟩
          have Sb : S b-S s≤M := by dsimp only [M,b]; linarith only [Sw1]
          have bm : m≤S b-S s := by
            have := hmono (show s+1≤b by dsimp only [b]; omega)
            linarith only [hM,this]
          let Pb := extend x P hB hm he hx (hfeas s (by omega))
            (hσ.monotone (show s≤b by dsimp only [b]; omega))
            ((hσ.monotone (show b≤F by dsimp only [b]; omega)).trans hT) bm (Sb.trans MH)
            (by simpa using hwork)
          have Sj : S (s+j)≤S u := hmono (by dsimp only [u]; omega)
          have btw : S (b+len)-S b<δ*M := by
            rw [←hlen]; dsimp only [M,b] at big ⊢; linarith only [big,Sj,Ssw]
          have hb := ih k' (by omega) r (q+1) b len i loss lam Pb hi hlam (by rw [cast1]; exact hterm)
            (by rw [cast1]; exact hbuy) (by omega) (by
              change S (b+len)-S b≤S b-S s
              dsimp only [M,b] at big btw ⊢
              nlinarith only [big,btw,dh,Ssw,mul_le_mul_of_nonneg_right dh (hm.le.trans Mm)]) (by
              change S (b+len)-S b<_; linarith only [btw,capδ])
          rw [←Wdef,←Gsdef] at hb
          have cnt : (l:ℝ)+1=((pl:ℝ)+1)+((len:ℝ)+1)+((v:ℝ)+1) := by
            have hb' : b=w+1 := rfl
            have hv : v=l-(j+1) := rfl
            have : l=pl+1+len+1+v := by omega
            rw [this]; push_cast; ring
          rw [cnt,ak1]
          rw [ak] at hr
          nlinarith only [hpre,hb,hr,fin]
      · have tiny : (2:ℝ)^(k+1)*2≤2^j0 := by
          rw [←pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have dm : δ*M<m := by
          have e1 : 2*A=2^(k+1)*m := by dsimp only [A]; rw [pow_succ]; ring
          have d1 : δ*2^(k+1)≤1/2 := by
            have := mul_le_mul_of_nonneg_left tiny dp.le
            linarith only [this,dj]
          have d2 := mul_le_mul_of_nonneg_right d1 hm.le
          have d3 := mul_lt_mul_of_pos_left M2 dp
          rw [e1] at d3
          nlinarith only [d2,d3,hm]
        have ws : w=s := by
          by_contra ne
          have := first s (by omega)
          have mono2 := hmono (show s+1≤w by omega)
          linarith only [this,mono2,pre,dm]
        have j1' : j≤1 := by
          by_contra far
          have Sj : S (s+j)≤S u := hmono (by dsimp only [u]; omega)
          have := first (w+1) (by omega)
          have mono2 := hmono (show w+1+1≤s+j by omega)
          have Mdef : M=S u-S s := rfl
          linarith only [this,mono2,big,Sj,Ssw,dm,Mdef]
        have jr : (j:ℝ)≤1 := by exact_mod_cast j1'
        rw [lv,step]
        have x1 : 1≤α^k*Gs := one_le_mul_of_one_le_of_one_le Ak Gsp
        have at2 : (1:ℝ)*2≤α*R := mul_le_mul ha t2 (by norm_num) (by linarith only [ha])
        have y := mul_le_mul_of_nonneg_left at2 c3
        have id : 3*(α^k*α)*(R*Gs)=3*α^k*Gs*(α*R) := by ring
        rw [id]
        linarith only [jr,hr,x1,y]

end LongTails.Proofs.SeparableLogisticChargedCount

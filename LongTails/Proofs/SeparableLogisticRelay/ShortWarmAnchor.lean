import LongTails.Proofs.SeparableLogisticRelay.ShortSeedMatch
import LongTails.Proofs.SeparableLogisticRelay.ShortSeedEntry
import LongTails.Proofs.SeparableLogisticRelay.ShortWarmPath
import LongTails.Proofs.SeparableLogisticRelay.ShortWarmReserve

namespace LogisticUniformCollision.ShortSeed

open Param Replay Warm Real Set

noncomputable def anchor (N δ:ℝ) (g:Frame):SlowPoint :=
  let E:= -3*δ*N
  ⟨E,N*g.s-(g.K+g.b/g.a)*E⟩

lemma anchor_data {N δ B:ℝ} {g:Frame} (np:0≤N) (dp:0<δ) (same:g.δ=δ) (G:LowGeometry g)
    (thin:N*δ≤1/10^8) (lg:1≤log B) (deep:100*log B≤B*(N*δ)) :
    let a:=anchor N δ g
    a.Y∈Icc (0:ℝ) (3/16) ∧ 0≤a.Y+(g.K+g.b/g.a)*a.E ∧ B*a.E< -(7/10)*log B :=by
  intro a
  let K:=g.K+g.b/g.a
  have t:0≤N*δ:=mul_nonneg np dp.le
  have ku:K≤10:=by dsimp only [K];linarith only [G.tilt.2]
  have kp:0≤K:=by dsimp only [K];linarith only [G.tilt.1]
  have sm:g.s≤δ/10000:=same ▸ G.scale.2
  have h:=mul_le_mul_of_nonneg_left sm np
  have ac: a.E= -3*δ*N:=rfl
  have ay:a.Y=N*g.s-K*a.E:=rfl
  have z:0≤N*g.s:=mul_nonneg np G.scale.1
  have pos:0≤K*(N*δ):=mul_nonneg kp t
  have cap:K*(N*δ)≤10*(N*δ):=mul_le_mul_of_nonneg_right ku t
  rw [ay,ac];change _ ∧ 0≤_+K*_ ∧ _
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith only [z,h,pos,cap,deep,lg,thin]

lemma anchor_error {B c δ x:ℝ} (J:ℕ) (nb:10^8≤V J) (dp:0<δ) (thin:V J*δ≤1/10^8)
    (b:2048*V J≤B) (margin:10^8≤c*δ) (site:|x|≤16)
    (cap:11*(3*(time J:ℝ)*exp (-(B*(1/(100*V J)))))≤1/(100*V J))
    (err:B*(3*(time J:ℝ)*exp (-(B*(1/(100*V J)))))≤1/8) :
    let f:=frame (V J) c δ B x;let g:=frame (V J) c δ B 0
    let a:=anchor (V J) δ g;let w:=run B f J
    |w.E-a.E|+|W w f-a.Y|≤errorBound B δ 0 :=by
  intro f g a w
  let N:=V J
  let e:=3*(time J:ℝ)*exp (-(B*(1/(100*V J))))
  have np:0<N:=by change 0<V J;linarith only [nb]
  have bp:0<B:=by linarith only [nb,b]
  have po:0≤1/B:=by positivity
  have sm:1000*V J*δ≤1:=by nlinarith only [thin]
  obtain ⟨F,C,_,sp,_⟩:=geometry nb dp sm b site margin
  change LowGeometry f at F;change Coeff f at C
  have md:=aligned nb dp sm b margin site
  change Matching f g (1/B) at md
  have ds:f.δ=δ:=rfl
  have ss:f.s∈Icc 0 f.δ:=⟨sp.le,by linarith only [F.scale.2,ds,dp]⟩
  obtain ⟨_,en,hw,_⟩:=burn C J (by linarith only [nb]) dp.le sm b site rfl rfl ss cap
  have E:|w.E-a.E|≤e:=by
    change |w.E+3*δ*N|≤e at en
    convert en using 2;dsimp [a,anchor,N];ring
  change |w.h-N*f.s|≤e at hw
  have hh:|w.h-N*g.s|≤e+(1/B):=by
    rw [show w.h-N*g.s=(w.h-N*f.s)+N*(f.s-g.s) by ring]
    apply (abs_add_le ..).trans;rw [abs_mul,abs_of_pos np]
    have bd:=mul_le_mul_of_nonneg_left md.height np.le
    rw [ds] at bd;change N*δ≤1/10^8 at thin
    nlinarith only [hw,bd,mul_le_mul_of_nonneg_right thin po,po]
  let K:=f.K+f.b/f.a;let K0:=g.K+g.b/g.a
  have ku:|K|≤10:=by rw [abs_le];dsimp only [K];constructor <;> linarith only [F.tilt.1,F.tilt.2]
  have kerr:|K*(w.E-a.E)|≤10*e:=by rw [abs_mul];exact mul_le_mul ku E (abs_nonneg _) (by norm_num)
  have eq:|a.E|≤1:=by
    change N*δ≤1/10^8 at thin
    change |(-3*δ*N)|≤1;rw [abs_le];constructor <;> nlinarith only [thin,mul_nonneg np.le dp.le]
  have cerr:|(K-K0)*a.E|≤3*(1/B):=by
    rw [abs_mul];apply (mul_le_mul md.tilt eq (abs_nonneg _) (mul_nonneg (by norm_num) po)).trans_eq;ring
  have Wdiff:W w f-a.Y=(w.h-N*g.s)-(K*(w.E-a.E)+(K-K0)*a.E):=by dsimp only [W,a,anchor,K,K0,N];ring
  have final:|W w f-a.Y|≤11*e+4*(1/B):=by
    rw [Wdiff];apply (abs_sub _ _).trans
    have both:=abs_add_le (K*(w.E-a.E)) ((K-K0)*a.E)
    linarith only [both,kerr,cerr,hh]
  have tol:e≤1/B:=(le_div_iff₀ bp).mpr (by change B*e≤1/8 at err;nlinarith only [err])
  dsimp [errorBound];simp only [div_eq_mul_inv,one_mul] at final tol po ⊢
  linarith only [E,final,tol,po]

end LogisticUniformCollision.ShortSeed

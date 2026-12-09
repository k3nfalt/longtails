import LongTails.Proofs.SeparableLogisticRelay.RelayIgnitionPitch
import LongTails.Proofs.SeparableLogisticRelay.RelayIgnitionOrbit
import LongTails.Proofs.SeparableLogisticRelay.RelayRouteSplice
namespace LogisticUniformCollision.Param.Route
open Replay Warm _root_.LogisticUniformCollision.Balanced Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting
lemma lit {B c:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c):
    ∃(j K:ℕ) (adr:ℕ→Bool),
    let f:=F B c;let p:=fun e k=>orbit B (f e) (P B c e j) k
    span (fun e=>(B*(p e K).lam+1)/2) (fun e=>
      past B c j adr e ∧ (∀ i < K,|B*(p e i).lam|≤1 ∧ B*(p e i).E≤41) ∧
      B*(p e K).E∈Icc (0:ℝ) 41 ∧ (p e K).h∈Icc (15/100:ℝ) (21/100)):=by
  obtain ⟨j,ref,adr,S⟩:=reaches_center large lg cp
  let f:=F B c
  let w:=fun e=>P B c e (j+1)
  let p:=fun e k=>orbit B (f e) (w e) k
  let X:=fun i e=>u (f e) (p e i) B
  let y0:=B*(P B c ref j).E
  let β:=B*(f ref).δ
  let K:ℕ:=⌈(40-y0)/β⌉₊
  let O:=fun e=>past B c (j+1) adr e ∧ |e-ref|≤1/B ∧ |B*(w e).E-y0|≤1/50 ∧
    -(68/100:ℝ)*Real.log B≤B*(w e).E ∧ B*(w e).E≤ -(64/100:ℝ)*Real.log B ∧ (w e).h∈Icc (16/100:ℝ) (20/100)
  have init:span (fun e=>(X 0 e+1)/(2*1)) O:=by simpa only [mul_one,X,u,p,orbit,Function.iterate_zero_apply] using S
  have bp:0<B:=by linarith only [large]
  have ready (e:ℝ) (o:O e):(K:ℝ)≤B/1000 ∧ (y (f e) (w e) B+(B*(f e).δ)*K)∈Icc (39:ℝ) 41:=by
    obtain ⟨br,cc⟩:=ignition_pitch large cp e ref o.2.1
    exact waiting_length large o.2.2.2.1 (by change B*(w e).E≤0;linarith only [o.2.2.2.2.1,lg]) o.2.2.1 br cc
  have coeff (e:ℝ):Control B η (f e):=(setup large cp (clamp e)).1
  have bounds (e:ℝ) (o:O e) (i:ℕ) (il:i≤K) (hist:∀ k < i,|X k e|≤1):=
    prepared large lg (coeff e).coef (coeff e).order (coeff e).delta.1 (coeff e).scale.1
      (by linarith only [o.2.2.2.2.2.1]:15/100≤(w e).h) o.2.2.2.1 K (ready e o).2.2 i il hist
  obtain ⟨cf,cw⟩:=functions large cp
  have CX (i:ℕ):Continuous (X i):=continuous_const.mul (iter f cf B w (cw _) i).1
  have flip (i:ℕ) (il:i<K) (e:ℝ) (o:O e) (hist:∀ k < i,|X k e|≤1):
      (X i e= -(1:ℝ)→1≤X (i+1) e) ∧ (X i e=1→X (i+1) e≤ -1):=by
    obtain ⟨_,ub,low,high,hh⟩:=bounds e o i il.le hist
    have top:y (f e) (p e i) B≤41:=by
      have le:(i:ℝ)≤K:=by exact_mod_cast il.le
      have bd:=mul_nonneg bp.le (coeff e).delta.1
      change y (f e) (p e i) B≤y (f e) (w e) B+(B*(f e).δ)*i at ub
      exact ub.trans ((add_le_add_right (mul_le_mul_of_nonneg_left le bd) _).trans (ready e o).2.2)
    have showEdges (raw:|X i e|≤1):=
      transverse (coeff e).coef (show (f e).θ∈Icc (0:ℝ) 1 from
        ⟨by linarith only [(coeff e).phase.1],by linarith only [(coeff e).phase.2]⟩)
        (by linarith only [large]:100≤B) low high (weak_cold (coeff e).coef large hh raw top)
    change (u (f e) (p e i) B= -1→1≤u (f e) (p e (i+1)) B) ∧ _
    have eq:p e (i+1)=realStep B (f e) (p e i):=at_step B (f e) (w e) i
    constructor
    · intro h;rw [eq];exact (showEdges (by change |u (f e) (p e i) B|≤1;rw [h];norm_num)).2 h
    · intro h;change u (f e) (p e (i+1)) B≤ -1;rw [eq];exact (showEdges (by rw [h];norm_num)).1 h
  obtain ⟨a,b,ab,en,z⟩:=finite_strip X CX (fun _=>1) (fun _=>by norm_num) init flip
  refine ⟨j+1,K,adr,a,b,ab,by simpa only [mul_one,X,u] using en,?_⟩
  intro e he;obtain ⟨⟨o,hist⟩,rr⟩:=z e he
  have lim:=ready e o
  have h0:15/100≤(w e).h:=by linarith only [o.2.2.2.2.2.1]
  have top (i:ℕ) (il:i≤K):y (f e) (p e i) B≤41:=by
    have l:=(bounds e o i il (fun k kl=>hist k (by omega))).2.1
    have le:(i:ℝ)≤K:=by exact_mod_cast il
    change y (f e) (p e i) B≤y (f e) (w e) B+(B*(f e).δ)*i at l
    exact l.trans ((add_le_add_right (mul_le_mul_of_nonneg_left le (mul_nonneg bp.le (coeff e).delta.1)) _).trans lim.2.2)
  have height (i:ℕ) (le:i≤K):(p e i).h≤(w e).h+(i:ℝ)*(f e).s/B:=by
    induction i with
    | zero=>simp [p,orbit]
    | succ i ih=>
      have il:i<K:=by omega
      obtain ⟨_,_,_,_,h⟩:=bounds e o i il.le (fun k kl=>hist k (by omega))
      have cold:=weak_cold (coeff e).coef large h (hist i il) (top i il.le)
      change B*weights B (f e) (p e i) 2≤1 at cold
      have small:weights B (f e) (p e i) 2≤1/B:=(le_div_iff₀ bp).mpr (by rwa [mul_comm])
      have step:(p e (i+1)).h=(p e i).h+(f e).s*weights B (f e) (p e i) 2:=(Reset.raw_step B (f e) (w e) i).2.2
      have ghost:=mul_le_mul_of_nonneg_left small (coeff e).scale.1
      have old:=ih il.le
      rw [step,Nat.cast_succ];simp only [div_eq_mul_inv,one_mul] at old ghost ⊢;nlinarith only [old,ghost]
  have dy:=Balanced.terminal large lg (coeff e).coef (coeff e).order (coeff e).delta.1 (coeff e).scale.1 h0 o.2.2.2.1 (coefficients large cp (clamp e)).1 K lim.1 lim.2 hist
  have h1:15/100≤(p e K).h:=h0.trans (Replay.height _ _ _ _ (coeff e).scale.1).1
  have upper:(p e K).h≤21/100:=by
    have small:(f e).s≤1:=(coeff e).scale.2.trans ((coeff e).delta.2.trans (by norm_num))
    have t:(K:ℝ)*(f e).s/B≤1/1000:=by rw [div_le_iff₀ bp];nlinarith only [lim.1,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) K)]
    linarith only [height K le_rfl,t,o.2.2.2.2.2.2]
  exact ⟨⟨o.1,fun i il=>⟨hist i il,top i il.le⟩,dy,⟨h1,upper⟩⟩,by simpa only [X,u,p,f,w,mul_one] using rr⟩
end LogisticUniformCollision.Param.Route

import LongTails.Proofs.SeparableLogisticRelay.ShortSeedPitch
import LongTails.Proofs.SeparableLogisticRelay.ShortSeedSigns
import LongTails.Proofs.SeparableLogisticRelay.ShortSeedTrack

namespace LogisticUniformCollision.ShortSeed

open Param Replay Real Set

lemma burn {f : Frame} (C : Coeff f) {B x : ℝ} (J : ℕ)
    (large : 1000 ≤ V J) (dp : 0 ≤ f.δ) (thin : 1000*V J*f.δ ≤ 1)
    (bp : 2048*V J ≤ B) (site : |x| ≤ 16)
    (θ : f.θ = angle (V J) f.δ B x) (k : f.k=4)
    (s : f.s∈Icc 0 f.δ) (budget : 11*(3*(time J:ℝ)*exp (-(B*(1/(100*V J))))) ≤ 1/(100*V J)) :
    let e:=3*(time J:ℝ)*exp (-(B*(1/(100*V J))))
    |(run B f J).X f B-x|≤2*B*e ∧ |(run B f J).E+3*f.δ*V J|≤e ∧
    |(run B f J).h-V J*f.s|≤e ∧ (∀t≤J,(run B f t).E≤e) := by
  intro e
  let N:=V J
  let m:=1/(100*N)
  have np : 0<N := by change 0<V J;linarith only [large]
  have b : 0<B := by linarith only [large,bp]
  have mp : 0≤m :=by dsimp only [m];positivity
  have tiny : 2*m≤1/1000 :=by
    dsimp only [m];rw [mul_one_div,div_le_iff₀ (by positivity)]
    change 1000≤N at large;linarith only [large]
  have lim : f.δ≤1/100000 :=by nlinarith only [mul_le_mul_of_nonneg_right large dp,thin]
  have sd : f.s∈Icc (0:ℝ) (1/100000) := ⟨s.1,s.2.trans lim⟩
  obtain ⟨po,_,dens,near⟩:=pitch large dp thin bp site
  rw [←θ] at po dens near
  have geo (t:ℕ) (before:t<J) (j:Fin 11) (i:Fin 3) :
      (prescribed (kind j) 0 0 i=0 ∧ 2*m≤margin (loc (State.nominal f t) f j.castSucc 0 0) f i) ∨
      (prescribed (kind j) 0 0 i=1 ∧ margin (loc (State.nominal f t) f j.castSucc 0 0) f i≤ -(2*m)) := by
    have lo : 0≤V t :=by unfold V;positivity
    have pre : V t+4≤V J :=by
      have h : (t:ℝ)+1≤J :=by exact_mod_cast before
      dsimp only [V];linarith only [h]
    obtain ⟨l0,l1,e0,e1,z⟩:=line large lo pre dp thin bp site po dens
    obtain ⟨l,E,h⟩:=State.position f t
    change (State.nominal f t).lam=(3/4-f.θ)*V t-1/8 at l
    change (State.nominal f t).E=V t*f.δ*(1-f.k) at E
    change (State.nominal f t).h=V t*f.s at h
    rw [k] at E
    have ee : (State.nominal f t).E= -3*f.δ*V t :=by linarith only [E]
    have h0 : 0≤(State.nominal f t).h :=h ▸ mul_nonneg lo s.1
    have h1 : (State.nominal f t).h≤1/1000 :=by
      nlinarith only [h,mul_le_mul_of_nonneg_left s.2 lo,mul_le_mul_of_nonneg_right (show V t≤V J by linarith only [pre]) dp,thin]
    rw [←l] at l0 l1 z
    rw [←ee] at e0 e1 z
    by_cases base:j=0
    · subst j
      have same : loc (State.nominal f t) f (0:Fin 11).castSucc 0 0=State.nominal f t :=by
        change (State.nominal f t).add f 0 (0+0) (0-0)=_
        cases State.nominal f t;simp [State.add]
      rw [same]
      have a : 4*m≤1/(5*V J) :=by dsimp only [m,N];field_simp [np.ne'];norm_num
      have b' : 2*m≤1/(4*V J) :=by dsimp only [m,N];field_simp [np.ne'];norm_num
      exact zero_slot C mp (by linarith only [a,l1]) e1 h0 (by change (1-f.δ)*_-_≤_;linarith only [b',z]) i
    · have neg : 0≤1/(5*V J) :=by change 0≤1/(5*N);positivity
      exact away C j base l0 (by linarith only [l1,neg]) e0 e1 h0 h1 near ⟨dp,lim⟩ k sd i m tiny
  have close:=track C b mp tiny near ⟨dp,lim⟩ k sd J budget geo J le_rfl
  obtain ⟨l,E,h⟩:=State.position f J
  change (State.nominal f J).lam=(3/4-f.θ)*N-1/8 at l
  change (State.nominal f J).E=N*f.δ*(1-f.k) at E
  change (State.nominal f J).h=N*f.s at h
  rw [k] at E
  have ee : (State.nominal f J).E= -3*f.δ*N :=by linarith only [E]
  have target : (State.nominal f J).X f B=x :=by
    dsimp only [State.X,State.second,Frame.a];rw [l,ee]
    change ((1-f.δ)*(3/4-f.θ)+3*f.δ)*N=(1-f.δ)/8+x/B at dens
    have eq := congrArg (fun z:ℝ=>B*z) dens
    field_simp [b.ne'] at eq
    nlinarith only [eq]
  have he : |(run B f J).E+3*f.δ*V J|≤e :=by
    have z:=close.e
    rw [ee] at z
    convert z using 2; dsimp only [N,m,e]; ring
  have hh : |(run B f J).h-V J*f.s|≤e :=by simpa only [h] using close.h
  have slow (t:ℕ) (le:t≤J) : (run B f t).E≤e:=by
    have rel:=(track C b mp tiny near ⟨dp,lim⟩ k sd J budget geo t le).e
    have pos:=(State.position f t).2.1
    rw [k] at pos
    have vv:0≤(1.5+4*(t:ℝ))*f.δ:=mul_nonneg (by positivity) dp
    have idx : (time t:ℝ)≤time J:=by exact_mod_cast (by unfold time;omega : time t≤time J)
    change (run B f t).E≤3*(time J:ℝ)*exp (-(B*m))
    nlinarith only [(abs_le.mp rel).2,pos,vv,mul_le_mul_of_nonneg_right idx (exp_pos (-(B*m))).le]
  refine ⟨?_,he,hh,slow⟩
  rw [←target]
  have geom : |f.a|≤1 :=by dsimp only [Frame.a];rw [abs_le];constructor <;> linarith only [dp,lim]
  have eql : (run B f J).X f B-(State.nominal f J).X f B =
      B*(f.a*((run B f J).lam-(State.nominal f J).lam)-((run B f J).E-(State.nominal f J).E)) :=by
    dsimp only [State.X,State.second];ring
  rw [eql,abs_mul,abs_of_pos b]
  have both:= abs_sub_le (f.a*((run B f J).lam-(State.nominal f J).lam)) 0 ((run B f J).E-(State.nominal f J).E)
  simp only [sub_zero,zero_sub,abs_neg,abs_mul] at both
  have a:=mul_le_mul geom close.x (abs_nonneg _) zero_le_one
  have ee' : |(run B f J).E-(State.nominal f J).E| ≤e :=close.e
  change |f.a| * |(run B f J).lam-(State.nominal f J).lam|≤1*e at a
  have upper := both.trans (show |f.a| * |(run B f J).lam-(State.nominal f J).lam| + |(run B f J).E-(State.nominal f J).E| ≤2*e by linarith only [a,ee'])
  nlinarith only [mul_le_mul_of_nonneg_left upper b.le]
end LogisticUniformCollision.ShortSeed

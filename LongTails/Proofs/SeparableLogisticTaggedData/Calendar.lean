import LongTails.Proofs.SeparableLogisticTaggedData.Moderate
import LongTails.Proofs.SeparableLogisticExactCalendar.Allowance

section
open LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRepeatedData
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTrajectory (point)
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticExactCalendar

lemma taggedPhysical {p:Params}{r m:ℕ}[NeZero r](index:(Fin r ⊕ Fin m) ≃ Fin p.n)
    (k:Fin m)(key:Fin r)(embed:Fin r ↪ Fin p.n)(free:Fin p.n)(fresh:∀i,embed i≠free)
    (G:Matrix (Fin r) (Fin r) ℝ){s f g B ζ δ M:ℝ}(net:Network G f s)(gap:0<s-r*g^2)
    (tagFit:(m:ℝ)*(g^2+r*(g^2+s/m)^2/(s-r*g^2))≤1)(C:Gates r f s ((p.n:ℝ)*g^2/2) B ζ δ M)(gp:0<g)(hr:0<p.R)(margin:p.R*g=p.γ)
    (v0:Fin r→ℝ)(vn:∀j,0≤v0 j)(mass:∑j,v0 j≤M)(T:ℕ)(act:ℕ→Fin r)
    (pivot:∀t<T,δ≤plan ζ G v0 act t (act t))(miss:(p.n:ℝ)*p.ε<δ/2)(start:p.ε<Real.log 2):
    ∃I:Instance p,LongTails.Proofs.SeparableLogisticTaggedData.obtuse I.val ∧ ∀j≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  obtain ⟨u,v,t,hu,perp,tn,unit,radius,off,cross,raw⟩:=
    physicalRows index k embed free fresh G net gap C gp.le hr v0 vn mass T act pivot miss start
  have mp:0<(m:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  obtain ⟨J,obt,replay⟩:=LongTails.Proofs.SeparableLogisticTaggedData.helperTag index mp key u v t gp hu perp tn unit hr margin
    ((mul_le_mul_of_nonneg_left radius mp.le).trans tagFit) off cross
  exact ⟨J,obt,LongTails.Proofs.SeparableLogisticTaggedData.failReplay _ _ replay raw⟩
end LongTails.Proofs.SeparableLogisticExactCalendar
end

section
open Real LongTails.Proofs.SeparableLogisticObtuse LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticPairedClock.Geometry (geometry)
namespace LongTails.Proofs.SeparableLogisticExactCalendar
lemma taggedPaid {p:Params}{r N:ℕ}(hn:r+N=(p.n:ℕ))(hr:2≤r)(hN:1≤N)
    {g c δ:ℝ}(hg:0<g)(price:c*g^2=1)(cc:64≤c)(space:3*(r:ℝ)-1≤c)
    (fit:1+(1+2*(r:ℝ)/(N:ℝ))^2≤c)(γ:p.R*g=p.γ)(rp:0<p.R)(ep:0<p.ε)(eu:p.ε<log 2)
    (G:Matrix (Fin r) (Fin r) ℝ)(net:Network G (1/c) (2*(r:ℝ)/c))
    (key:Fin r)(l:List (Fin r))(v:Fin r→ℝ)(vn:∀i,0≤v i)(mass:∑i,v i≤1/(128*c))
    (calendar:pivots (mild (1/c) G) δ l v)(dp:0<δ)(d1:δ≤1)(small:(p.n:ℝ)*p.ε≤1/8192)
    (cap:(l.length:ℝ)≤δ/(32768*((p.n:ℝ)*p.ε)*log (64*(p.n:ℝ)*c^2/δ)))
    (notEmpty:0<l.length)(short:64*((p.n:ℝ)-1)≤c) (tagged:(N:ℝ)*(1+(1+2*(r:ℝ)/(N:ℝ))^2)≤c)(B:ℝ)(bp:0<B):
    ∃D:Instance p,LongTails.Proofs.SeparableLogisticTaggedData.obtuse D.val ∧ ∀j≤l.length,p.ε<loss D.val ((stoppedStep D.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  classical
  let :NeZero r:=⟨by omega⟩
  let x:ℝ:=p.n
  let E:=x*p.ε
  have cp:0<c:=by linarith only [cc]
  have r2:(2:ℝ)≤r:=by exact_mod_cast hr
  have rn:(r:ℝ)≤x:=by dsimp only [x];exact_mod_cast (show r≤(p.n:ℕ) by omega)
  have g2:g^2=1/c:=by rw [eq_div_iff cp.ne'];linarith only [price,mul_comm c (g^2)]
  rcases temperatureCases (n:=(p.n:ℕ)) rn r2 (by omega : 0<l.length) cc space dp d1
      (mul_pos (by exact_mod_cast p.n.pos) ep) small cap with cost|⟨gate,miss⟩
  · have three:3≤(p.n:ℕ):=by omega
    have cast:(((p.n:ℕ)-1:ℕ):ℝ)=(p.n:ℝ)-1:=by rw [Nat.cast_sub (by omega),Nat.cast_one]
    have weak:(((p.n:ℕ)-1:ℕ):ℝ)*g^2≤1/64:=by
      rw [cast,g2,mul_one_div,div_le_div_iff₀ cp (by norm_num:0<(64:ℝ))]
      linarith only [short]
    apply LongTails.Proofs.SeparableLogisticTaggedData.anyOuter (k:=(p.n:ℕ)-1) (by omega) (by omega) hg weak rp γ bp ep eu l.length notEmpty
    rw [g2,show B*(1/c)=B/c by ring];exact cost
  · have gg := geometry r2 (by exact_mod_cast hN:(1:ℝ)≤N) price space fit d1
    let index:(Fin r ⊕ Fin N) ≃ Fin p.n:=Fintype.equivOfCardEq (by simp;omega)
    let emb:Fin r ↪ Fin p.n:=Fin.castLEEmb (by omega)
    let free:Fin p.n:=⟨r,by omega⟩
    have fresh(i:Fin r):emb i≠free:=by intro eq;have f:=congrArg Fin.val eq;exact i.isLt.ne (show i.val=r from f)
    obtain ⟨act,fire⟩:=program G (1/c) δ key l v calendar
    have Np:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
    have rp':0<(r:ℝ):=by linarith only [r2]
    have exactPrice:g^2+(r:ℝ)*(g^2+(2*(r:ℝ)/c)/N)^2/(2*(r:ℝ)/c-r*g^2)=(1+(1+2*(r:ℝ)/N)^2)/c:=by
      rw [g2,show 2*(r:ℝ)/c-r*(1/c)=r/c by ring];field_simp
    have bound:(N:ℝ)*(g^2+(r:ℝ)*(g^2+(2*(r:ℝ)/c)/N)^2/(2*(r:ℝ)/c-r*g^2))≤1:=by
      rw [exactPrice,←mul_div_assoc,div_le_one cp];exact tagged
    apply taggedPhysical index ⟨0,by omega⟩ key emb free fresh G net gg.2.1 bound ?_ hg rp γ v vn mass l.length act fire miss eu
    rw [show (p.n:ℝ)*g^2/2=(p.n:ℝ)/(2*c) by rw [g2];ring]
    exact gate
end LongTails.Proofs.SeparableLogisticExactCalendar
end

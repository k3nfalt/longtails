import LongTails.Proofs.SeparableLogisticRelay.RelaySeedLip
import LongTails.Proofs.SeparableLogisticRelay.RelayPhysicalWindows
import LongTails.Proofs.SeparableLogisticRelay.RelayPreparedWidth
namespace LogisticUniformCollision.Param
open Replay Warm Set LogisticUniformRelay RelayLip
lemma window_control {B c e v:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c) (ee:|e|≤μ) (vv:|v|≤μ)
    (T m:ℕ) (prep:B/200000≤(T:ℝ)) (width:|e-v|≤2/(2:ℝ)^(T+m)) (program:ℕ→Bool):
    let J:=rounds B;let N:=V J;let F:=frame N c e;let G:=frame N c v
    let left:=fun i:ℕ=>orbit B F (run B F (J+1)) (3*i);let right:=fun i:ℕ=>orbit B G (run B G (J+1)) (3*i)
    let K:=T+10*m
    (∀a:ℝ,a=e ∨ a=v→∀j≤J,danger B (frame N c a) j≤1/1000) →
    (∀i<K,Corridor B F (left i) ∧ Corridor B G (right i))→
    (∀i≤K,|(left i).X F B|≤8 ∧ |(right i).X G B|≤8)→
    (∀i<K,let l:ℝ:=if program i then 55/100 else 14/100
          let h:ℝ:=if program i then 86/100 else 37/100
          Warm.r B F (left i) 0 1∈Icc l h ∧ Warm.r B G (right i) 0 1∈Icc l h)→
    |(left K).E-(right K).E|+|(left K).h-(right K).h|≤F.δ/100000:=by
  intro J N F G left right K safe band raw sel
  have b:0<B:=by linarith only [large]
  obtain ⟨low,high,n,_,_,_,_,_,_⟩:=counts large
  have cv:10^24*N≤c:=by linarith only [high,large,cp]
  have np:0<N:=by linarith only [n]
  let ρ:=100*|e-v|/N
  have re:0≤ρ:=by dsimp only [ρ];positivity
  let Y:=fun j=>|(left j).E-(right j).E|+|(left j).h-(right j).h|
  let X:=fun j=>|(left j).X F B-(right j).X G B|
  have steps (i:ℕ):left (i+1)=orbit B F (left i) 3 ∧ right (i+1)=orbit B G (right i) 3:=by
    dsimp only [left,right];rw [show 3*(i+1)=3*i+3 by omega,orbit_add,orbit_add];exact ⟨rfl,rfl⟩
  have out:=windows n cv ee vv K program left right (by linarith only [large]) (fun i _=>steps i) band raw sel
  change Y K≤(1+4*(12000*F.δ))^K*(Y 0+|e-v|)+4*(12000*F.δ/B)*X K at out
  have Xk:X K≤16:=(abs_sub ..).trans (by linarith only [(raw K le_rfl).1,(raw K le_rfl).2])
  have initL:=seed_corridor large lg cp ee
  have initR:=seed_corridor large lg cp vv
  have cl:=parametric n cv ee vv
  have h:=seed_scores large lg cp ee vv safe
  have rs:|(run B G (J+1)).X G B|≤8:=(raw 0 (Nat.zero_le _)).2
  have seed:=read_slow initL initR cl rs h
  change Y 0≤40*(100*B*ρ*Real.exp (B/10^6))+20*ρ at seed
  have mag:ρ≤100*|e-v|/(8*B):=by dsimp only [ρ];apply div_le_div_of_nonneg_left (by positivity) (by positivity) low
  have ef:1≤Real.exp (B/10^6):=Real.one_le_exp_iff.mpr (by positivity)
  have pr:8*B*ρ≤100*|e-v|:=by nlinarith only [(le_div_iff₀ (show 0<8*B by positivity)).mp mag]
  have eρ:=mul_le_mul_of_nonneg_right pr (Real.exp_pos (B/10^6)).le
  have pρ:ρ≤100*|e-v|:=by nlinarith only [pr,mul_le_mul_of_nonneg_right (show 1≤8*B by linarith only [large]) re]
  have mρ:=mul_le_mul_of_nonneg_left ef (abs_nonneg (e-v))
  have s:Y 0≤10^6*|e-v| *Real.exp (B/10^6):=by nlinarith only [seed,eρ,pρ,mρ,abs_nonneg (e-v)]
  have fδ:=main n cv ee
  have pitch:= (coefficients large cp ee).1
  have size:(1/2000:ℝ)≤B*F.δ:=by nlinarith only [fδ.2.2.1,mul_le_mul_of_nonneg_right high fδ.1.le]
  apply narrow large fδ.1 pitch size prep (abs_nonneg (e-v)) width s
  have dd:0≤F.δ:=fδ.1.le
  have lu:=mul_le_mul_of_nonneg_left Xk (by positivity : 0≤4*(12000*F.δ/B))
  dsimp only [K] at out
  rw [show 4*(12000*F.δ)=48000*F.δ by ring] at out
  linarith only [out,lu]
end LogisticUniformCollision.Param

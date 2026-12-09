import LongTails.Proofs.SeparableLogisticRelay.RelayMarked
import LongTails.Proofs.SeparableLogisticRelay.RelayFreeCorridor
namespace LogisticUniformCollision.Param
open Replay Warm LogisticUniformRelay Set
lemma marked_prepare {B c:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c) (T:ℕ) (le:(T:ℝ)≤B/100000):
    let J:=rounds B
    let f:=fun v:ℝ=>frame (V J) c (clip v)
    let start:=fun v:ℝ=>run B (f v) (J+1)
    let p:=fun (j:ℕ) (v:ℝ)=>orbit B (f v) (start v) (3*j)
    let X:=fun j v=>(p j v).X (f v) B
    let ok:=fun (adr:ℕ→Bool) (j:ℕ) (v:ℝ)=> v∈Icc (-μ) μ ∧ (∀ j≤J,danger B (f v) j≤1/1000) ∧
      ∀i<j,|X i v|≤8 ∧ Warm.r B (f v) (p i v) 0 1∈Icc (if adr i then 55/100 else 14/100:ℝ) (if adr i then 86/100 else 37/100)
    ∃adr:ℕ→Bool,spanLength (fun v=>(X T v+8)/16) (ok adr T) (2*μ/(2:ℝ)^T):=by
  intro J f start p X ok
  obtain ⟨_,upper,n,_,_,_,_,_,_⟩:=counts large
  have cv:10^24*V J≤c:=by linarith only [upper,cp,large]
  have F:ContinuousFrame f:=cf n cv
  have origin:ContinuousState (fun v=>State.start (f v)):=by rcases F with ⟨d,t,k,s⟩;constructor <;> dsimp only [State.start] <;> fun_prop
  have base:ContinuousState start:=iter f F B _ origin _
  have Vj (j:ℕ):ContinuousState (p j):=iter f F B _ base _
  have go (j:ℕ) (limit:j≤T):∃adr:ℕ→Bool,spanLength (fun v=>(X j v+8)/16) (ok adr j) (2*μ/(2:ℝ)^j):=by
    induction j with
    | zero=>
      obtain ⟨a,b,ab,ends,h⟩:=terminal large cp
      have A: -μ≤a:=(h a (left_mem_Icc.mpr ab)).1.1.1
      have B:b≤μ:=(h b (right_mem_Icc.mpr ab)).1.1.2
      refine ⟨fun _=>false,a,b,ab,by simp only [pow_zero,div_one];linarith only [A,B],ends,?_⟩
      intro v hv;have all:=h v hv
      exact ⟨⟨all.1.1,all.1.2,fun i h=>by omega⟩,all.2⟩
    | succ j ih=>
      have atT:(j:ℝ)≤T:=by exact_mod_cast (show j≤T by omega)
      have count:((3*j:ℕ):ℝ)≤B/1000:=by push_cast;linarith only [atT,le,large]
      obtain ⟨adr,prev⟩:=ih (by omega)
      have corr (v:ℝ) (_good:ok adr j v):Corridor B (f v) (p j v):=free_corridor large lg cp (clamp v) _ count
      obtain ⟨bit,a,b,ab,len,ends,h⟩:=shorter_mark f (p j) F (Vj j) (ok adr j) corr prev
      have next (v:ℝ):p (j+1) v=orbit B (f v) (p j v) 3:=by dsimp only [p];rw [show 3*(j+1)=3*j+3 by omega,orbit_add]
      have equal:(fun v=>(X (j+1) v+8)/16)=(fun v=>((orbit B (f v) (p j v) 3).X (f v) B+8)/16):=by funext v;dsimp only [X];rw [next v]
      rw [show 2*μ/(2:ℝ)^(j+1)=2*μ/2^j/2 by rw [pow_succ,div_mul_eq_div_div],equal]
      refine ⟨Function.update adr j bit,a,b,ab,len,ends,?_⟩
      intro v hv;obtain ⟨⟨prev,rr,wt⟩,output⟩:=h v hv
      refine ⟨⟨prev.1,prev.2.1,?_⟩,output⟩
      intro i lt;by_cases eq:i=j
      · subst i;simpa using And.intro rr wt
      · simpa only [Function.update_of_ne eq] using prev.2.2 i (by omega)
  exact go T le_rfl
end LogisticUniformCollision.Param

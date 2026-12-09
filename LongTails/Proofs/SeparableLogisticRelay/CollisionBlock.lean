import LongTails.Proofs.SeparableLogisticRelay.CollisionReplay
namespace LogisticUniformCollision
namespace Replay
structure Close (δ:ℝ) (p q:State) : Prop where
  x : |p.lam-q.lam|≤δ
  e : |p.E-q.E|≤δ
  h : |p.h-q.h|≤δ
lemma self (p:State) : Close 0 p p := ⟨by simp,by simp,by simp⟩
lemma addClose {p q:State} {f:Frame} {e u:ℝ} (base:Close e p q) (_E:0≤u)
    (aa : |f.θ|≤1) (δ : |f.δ|≤1/2) (k:f.k=4) (s:|f.s|≤1)
    (a b:Fin 3→ℝ) (dif:∀ i,|a i-b i|≤u) :
    Close (e+3*u) (p.add f (a 0) (a 1) (a 2)) (q.add f (b 0) (b 1) (b 2)) := by
  have θz : |f.θ*(a 2-b 2)|≤u := by
    rw [abs_mul];exact (mul_le_mul aa (dif 2) (abs_nonneg _) zero_le_one).trans (by simp)
  have sz : |f.s*(a 2-b 2)|≤u := by
    rw [abs_mul];exact (mul_le_mul s (dif 2) (abs_nonneg _) zero_le_one).trans (by simp)
  have dxy : |(a 1-b 1)-4*(a 2-b 2)|≤5*u := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_pos (show (0:ℝ)<4 by norm_num)]
    linarith only [dif 1,dif 2]
  have dz : |f.δ*((a 1-b 1)-4*(a 2-b 2))|≤(1/2)*(5*u) := by
    rw [abs_mul];exact mul_le_mul δ dxy (abs_nonneg _) (by norm_num)
  obtain ⟨x0,x1⟩:=abs_le.mp base.x;obtain ⟨i0,i1⟩:=abs_le.mp base.e;obtain ⟨h0,h1⟩:=abs_le.mp base.h
  obtain ⟨a0,a1⟩:=abs_le.mp (dif 0);obtain ⟨b0,b1⟩:=abs_le.mp (dif 1)
  obtain ⟨z0,z1⟩:=abs_le.mp θz;obtain ⟨s0,s1⟩:=abs_le.mp sz;obtain ⟨d0,d1⟩:=abs_le.mp dz
  constructor <;> dsimp only [State.add] <;> rw [abs_le] <;> constructor <;> rw [k] at * <;>
    nlinarith only [x0,x1,i0,i1,h0,h1,a0,a1,b0,b1,z0,z1,s0,s1,d0,d1]
lemma loc_succ (q:State) (f:Frame) (j:Fin 11) (x d:ℝ) :
    loc q f j.succ x d=(loc q f j.castSucc x d).add f
      (prescribed (kind j) x d 0) (prescribed (kind j) x d 1) (prescribed (kind j) x d 2) := by
  unfold loc;rw [consecutive j x d 0,consecutive j x d 1,consecutive j x d 2]
  cases q;unfold State.add;congr 1 <;> ring
lemma localSigns {q p:State} {f:Frame} {e x d:ℝ} (U:Region q) (C:Coeff f)
    (j:Fin 11) (nz:j≠0) (close:Close e p (loc q f j.castSucc x d)) (bound:e≤1/1000)
    (th:|f.θ-3/4|≤1/1000) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (k:f.k=4)
    (s:f.s∈Set.Icc (0:ℝ) (1/100000)) (xp:x∈Set.Icc (0:ℝ) (1/1000)) (dp:d∈Set.Icc (0:ℝ) (1/1000)) :
    signs f (kind j) p := by
  obtain ⟨a,b,c⟩:=phases f q j x d th δ k s xp dp
  apply awaySigns C U j nz
  · have z:=abs_add_le (p.lam-(loc q f j.castSucc x d).lam) ((loc q f j.castSucc x d).lam-q.lam-shift j)
    rw [show p.lam-(loc q f j.castSucc x d).lam+((loc q f j.castSucc x d).lam-q.lam-shift j)=p.lam-q.lam-shift j by ring] at z
    linarith only [z,close.x,a,bound]
  · exact (abs_sub_le p.E (loc q f j.castSucc x d).E q.E).trans (by linarith only [close.e,b,bound])
  · exact (abs_sub_le p.h (loc q f j.castSucc x d).h q.h).trans (by linarith only [close.h,c,bound])
lemma secondIndex (t : Fin 11) (h:kind t=.second) : t=0 := by fin_cases t <;> simp_all [kind]
lemma thirdIndex (t : Fin 11) (h:kind t=.third) : t=3 := by fin_cases t <;> simp_all [kind]
lemma runs {q:State} {f:Frame} {B x d:ℝ} {K:ℕ} (U:Region q) (C:Coeff f)
    (len:K≤11) (b:0≤B) (th:|f.θ-3/4|≤1/1000) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (k:f.k=4)
    (s:f.s∈Set.Icc (0:ℝ) (1/100000)) (xp:x∈Set.Icc (0:ℝ) (1/1000)) (dp:d∈Set.Icc (0:ℝ) (1/1000))
    (X:weights B f q 1=x) (D:3<K→weights B f (orbit B f q 3) 2=1-d)
    (small:33*Real.exp (-B/1000)≤1/1000) :
    ∀ j (hj:j≤K),Close (3*j*Real.exp (-B/1000)) (orbit B f q j) (loc q f ⟨j,by omega⟩ x d) := by
  intro j
  induction j with
  | zero =>
    intro hj;simpa [orbit,loc,State.add,count,counts] using self q
  | succ j ih =>
    intro hj
    let t:Fin 11:=⟨j,by omega⟩
    let e:=Real.exp (-B/1000);let v:=orbit B f q j
    have h0:=ih (by omega)
    change Close (3*(j:ℝ)*e) v (loc q f t.castSucc x d) at h0
    have bd : (3*(j:ℝ))*e≤1/1000 := by
      have n : (j:ℝ)≤11 := by exact_mod_cast (show j≤11 by omega)
      nlinarith only [small,mul_le_mul_of_nonneg_right n (Real.exp_pos (-B/1000)).le]
    have hsign : signs f (kind t) v := by
      by_cases hz:t=0
      · have jj : j=0 := congrArg Fin.val hz
        subst j;exact initialSigns C U
      · exact localSigns U C t hz h0 bd th δ k s xp dp
    have x1 (hh:kind t=.second) : weights B f v 1=x := by
      have tt:t=0 := secondIndex t hh
      have jj : j=0 := congrArg Fin.val tt
      simpa [v,orbit,jj] using X
    have d2 (hh:kind t=.third) : weights B f v 2=1-d := by
      have tt:t=3 := thirdIndex t hh
      have jj : j=3 := congrArg Fin.val tt
      simpa [v,jj] using D (by omega)
    have tz:|f.θ|≤1 := by
      obtain ⟨l,u⟩:=abs_le.mp th;rw [abs_le];constructor <;> linarith
    have adj:=addClose h0 (Real.exp_pos _).le tz (by rw [abs_of_nonneg δ.1];linarith only [δ.2])
      k (by rw [abs_of_nonneg s.1];linarith only [s.2]) _ _ (approximate b hsign x1 d2)
    change Close _ ((realStep B f)^[j+1] q) (loc q f t.succ x d)
    rw [Function.iterate_succ_apply',loc_succ]
    convert adj using 1
    · dsimp only [e];push_cast;ring
    · rfl
end Replay
end LogisticUniformCollision

import LongTails.Proofs.SeparableLogisticRelay.CollisionBlock
namespace LogisticUniformCollision
namespace Replay
lemma linear {p q:State} {u:ℝ} (D:Close u p q) {a b:ℝ} (_u0:0≤u) (A:|a|≤1) (B:|b|≤9) :
    |(p.h-a*p.lam-b*p.E)-(q.h-a*q.lam-b*q.E)|≤11*u := by
  have m : |a*(p.lam-q.lam)|≤u := by rw [abs_mul];exact (mul_le_mul A D.x (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have n : |b*(p.E-q.E)|≤9*u := by rw [abs_mul];exact mul_le_mul B D.e (abs_nonneg _) (by norm_num)
  have z:=abs_sub (p.h-q.h) (a*(p.lam-q.lam))
  have y:=abs_sub ((p.h-q.h)-a*(p.lam-q.lam)) (b*(p.E-q.E))
  rw [show (p.h-a*p.lam-b*p.E)-(q.h-a*q.lam-b*q.E)=(p.h-q.h)-a*(p.lam-q.lam)-b*(p.E-q.E) by ring]
  linarith only [z,y,m,n,D.h]
lemma motion {p q:State} {f:Frame} {u:ℝ} (D:Close u p q) (C:Coeff f) (u0:0≤u) :
    |p.second f-q.second f|≤2*u ∧ |p.third f-q.third f|≤11*u ∧
      |(p.add f 2 1 1).third f-(q.add f 2 1 1).third f|≤11*u := by
  have ma : |f.a|≤1 := by rw [abs_of_nonneg (by linarith only [C.aa.1])];exact C.aa.2
  have mb : |f.b|≤1 := by rw [abs_of_nonneg (by linarith only [C.bb.1])];linarith only [C.bb.2]
  have mk : |f.K|≤9 := by rw [abs_of_nonneg C.kk.1];exact C.kk.2
  have one : |f.a*(p.lam-q.lam)|≤u := by rw [abs_mul];exact (mul_le_mul ma D.x (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have two:=abs_sub (p.E-q.E) (f.a*(p.lam-q.lam))
  have eq : p.second f-q.second f=p.E-q.E-f.a*(p.lam-q.lam) := by unfold State.second;ring
  have third : |p.third f-q.third f|≤11*u := linear D u0 mb mk
  have t : (p.add f 2 1 1).third f-(q.add f 2 1 1).third f=p.third f-q.third f := by unfold State.add State.third;ring
  refine ⟨?_,third,t ▸ third⟩
  rw [eq];linarith only [two,one,D.e]
structure Sweep (B:ℝ) (f:Frame) (w:State) (x d:ℝ) : Prop where
  first : |B*(orbit B f w 3).third f-(w.Z f B+B*f.d*x)|≤100*B*Real.exp (-B/1000)
  nextX : |(orbit B f w 11).X f B-(w.X f B+State.A f B-B*x+B*f.d*d)|≤70*B*Real.exp (-B/1000)
  nextZ : |(orbit B f w 11).Z f B-(w.Z f B+State.C f B+B*f.d*x-B*f.z*d)|≤370*B*Real.exp (-B/1000)
lemma sweep {q:State} {f:Frame} {B x d:ℝ} (U:Region q) (C:Coeff f)
    (b:0≤B) (th:|f.θ-3/4|≤1/1000) (δ:f.δ∈Set.Icc (0:ℝ) (1/100000)) (k:f.k=4)
    (s:f.s∈Set.Icc (0:ℝ) (1/100000)) (xp:x∈Set.Icc (0:ℝ) (1/1000)) (dp:d∈Set.Icc (0:ℝ) (1/1000))
    (X:weights B f q 1=x) (D:weights B f (orbit B f q 3) 2=1-d)
    (small:33*Real.exp (-B/1000)≤1/1000) : Sweep B f q x d := by
  let err:=Real.exp (-B/1000)
  have p:=runs U C (K:=11) le_rfl b th δ k s xp dp X (fun _=>D) small
  have f3:=p 3 (by norm_num)
  have f11:=p 11 le_rfl
  have to3 (w:State) : loc w f 3 x d=w.firstD f x := by change w.add f 2 (1+x) (1-0)=w.add f 2 (x+1) 1;rw [add_comm x,sub_zero]
  have to11 (w:State) : loc w f 11 x d=w.oldReturn f x d := by rfl
  change Close (3*(3:ℝ)*err) (orbit B f q 3) (loc q f 3 x d) at f3
  change Close (3*(11:ℝ)*err) (orbit B f q 11) (loc q f 11 x d) at f11
  rw [to3] at f3
  rw [to11] at f11
  have ep:0≤err := (Real.exp_pos _).le
  have near:=motion f3 C (by positivity)
  have endp:=motion f11 C (by positivity)
  obtain ⟨rx,rz⟩:=State.return_logits q f B x d
  have non : 0≤B*err := mul_nonneg b ep
  constructor
  · rw [←State.first_pivot q f B x,←mul_sub,abs_mul,abs_of_nonneg b]
    nlinarith only [mul_le_mul_of_nonneg_left near.2.1 b,non]
  · rw [←rx]
    change |-(B*(orbit B f q 11).second f)-(-(B*(q.oldReturn f x d).second f))|≤_
    rw [neg_sub_neg,←mul_sub,abs_mul,abs_of_nonneg b,abs_sub_comm]
    nlinarith only [mul_le_mul_of_nonneg_left endp.1 b,non]
  · rw [←rz]
    simp only [State.Z,←mul_sub,abs_mul,abs_of_nonneg b]
    nlinarith only [mul_le_mul_of_nonneg_left endp.2.2 b,non]
end Replay
end LogisticUniformCollision

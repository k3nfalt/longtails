import LongTails.Proofs.SeparableLogisticRelay.CollisionWarm

namespace LogisticUniformCollision.ShortSeed

open Replay Real Set

lemma away {f:Frame} {q:State} (C:Coeff f) (j:Fin 11) (nz:j≠0)
    (xl:-(1/8:ℝ)≤q.lam) (xu:q.lam≤0) (el:-(3/1000:ℝ)≤q.E) (eu:q.E≤0)
    (hl:0≤q.h) (hu:q.h≤1/1000) (th:|f.θ-3/4|≤1/1000) (δ:f.δ∈Icc (0:ℝ) (1/100000))
    (k:f.k=4) (s:f.s∈Icc (0:ℝ) (1/100000)) (i:Fin 3) (m:ℝ) (tiny:2*m≤1/1000) :
    let w:=loc q f j.castSucc 0 0
    (prescribed (kind j) 0 0 i=0 ∧ 2*m≤margin w f i) ∨
    (prescribed (kind j) 0 0 i=1 ∧ margin w f i≤ -(2*m)) := by
  intro w
  obtain ⟨l,e,h⟩:=phases f q j 0 0 th δ k s ⟨le_rfl,by norm_num⟩ ⟨le_rfl,by norm_num⟩
  change |w.lam-q.lam-shift j|≤1/100 at l
  change |w.E-q.E|≤1/1000 at e
  change |w.h-q.h|≤1/1000 at h
  have lo:-(4/1000:ℝ)≤w.E:=by linarith only [(abs_le.mp e).1,el]
  have up:w.E≤1/1000:=by linarith only [(abs_le.mp e).2,eu]
  have h0:-(1/1000:ℝ)≤w.h:=by linarith only [(abs_le.mp h).1,hl]
  have h1:w.h≤2/1000:=by linarith only [(abs_le.mp h).2,hu]
  have k1:f.K*w.E≤9/1000:=by nlinarith only [mul_le_mul_of_nonneg_left up C.kk.1,C.kk.2]
  have k0:-(36/1000:ℝ)≤f.K*w.E:=by nlinarith only [mul_le_mul_of_nonneg_left lo C.kk.1,C.kk.2]
  have sh : (kind j=Kind.first ∧ shift j≤ -1/4) ∨
      ((kind j=Kind.full ∨ kind j=Kind.third) ∧ 1/4≤shift j) := by
    fin_cases j <;> norm_num [kind,shift] at *
  rcases sh with ⟨kind,bound⟩|⟨cho,bound⟩
  · have ll:w.lam≤ -(1/10:ℝ):=by linarith only [(abs_le.mp l).2,bound,xu]
    have a:=mul_le_mul_of_nonneg_left ll (by linarith only [C.aa.1]:0≤f.a)
    have b:=mul_le_mul_of_nonneg_left ll (by linarith only [C.bb.1]:0≤f.b)
    rw [kind];fin_cases i <;> norm_num [prescribed,margin,State.first,State.second,State.third] <;>
      linarith only [ll,lo,up,h0,k1,tiny,a,b,C.aa.1,C.bb.1]
  · have ll:(1/10:ℝ)≤w.lam:=by linarith only [(abs_le.mp l).1,bound,xl]
    have a:=mul_le_mul_of_nonneg_left ll (by linarith only [C.aa.1]:0≤f.a)
    have b:=mul_le_mul_of_nonneg_left ll (by linarith only [C.bb.1]:0≤f.b)
    rcases cho with kind|kind <;> rw [kind] <;> fin_cases i <;>
      norm_num [prescribed,margin,State.first,State.second,State.third] <;>
      linarith only [ll,lo,up,h1,k0,tiny,a,b,C.aa.1,C.bb.1]

lemma zero_slot {f:Frame} {q:State} (C:Coeff f) {m:ℝ} (mp:0≤m)
    (lam:q.lam≤ -4*m) (e:q.E≤0) (z:0≤q.h) (score:f.a*q.lam-q.E≤ -(2*m)) (i:Fin 3) :
    (prescribed (kind 0) 0 0 i=0 ∧ 2*m≤margin q f i) ∨
    (prescribed (kind 0) 0 0 i=1 ∧ margin q f i≤ -(2*m)) := by
  have k0:=mul_nonpos_of_nonneg_of_nonpos C.kk.1 e
  have b:=mul_le_mul_of_nonneg_left lam (by linarith only [C.bb.1]:0≤f.b)
  have bm:=mul_le_mul_of_nonneg_right C.bb.1 mp
  fin_cases i <;> norm_num [kind,prescribed,margin,State.first,State.second,State.third] <;>
    nlinarith only [lam,e,score,z,k0,b,bm,mp]

end LogisticUniformCollision.ShortSeed

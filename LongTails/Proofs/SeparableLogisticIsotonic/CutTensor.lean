import LongTails.Proofs.SeparableLogisticIsotonic.CutSplit

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutTensor

open LogisticRenewal.Isotonic LogisticRenewal.Thermal LogisticRenewal.Motif

lemma end_fee (f:ℕ→ℝ) (m:ℕ) {M a:ℝ} (mp:0<M) (ap:0≤a) (nn:∀i<m,0≤f i)
    (v:ℕ→ℝ) (vm:Monotone v) :
    let S:=(∑i∈Finset.range m,f i)+M
    (∑i∈Finset.range m,contact ((f i*a)*v i))+contact ((M*a)*v m) ≤
       (S/M)^2*contact (a*(M^2/S*v m)) := by
  intro S
  have sp:0<S:=add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i hi=>nn i (Finset.mem_range.mp hi))) mp
  have lin:=Finset.sum_le_sum (s:=Finset.range m) (g:=fun i=>f i*(2*a*v m)) (fun i hi=>by
    have up:=mul_le_mul_of_nonneg_left (vm (Finset.mem_range.mp hi).le) (mul_nonneg (nn i (Finset.mem_range.mp hi)) ap)
    change contact ((f i*a)*v i) ≤ _
    unfold contact;nlinarith only [up,sq_nonneg (f i*a*v i)])
  rw [←Finset.sum_mul] at lin
  have id:(S/M)^2*contact (a*(M^2/S*v m))=2*S*a*v m-(M*a*v m)^2:=by unfold contact;field_simp;ring
  rw [id];dsimp only [S];unfold contact at lin ⊢;nlinarith only [lin]

def tape (g f:ℕ→ℝ) (m:ℕ) (M:ℝ) (i:ℕ):=
  (if i%(m+1)<m then f (i%(m+1)) else M)*g (i/(m+1))

lemma cell_position {g f:ℕ→ℝ} {m:ℕ} {M:ℝ} (k i:ℕ) (hi:i<m+1):
    tape g f m M ((m+1)*k+i)=(if i<m then f i else M)*g k := by
  simp [tape,Nat.mul_add_div (Nat.succ_pos m),Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi]

lemma total {g f:ℕ→ℝ} {m:ℕ} {M:ℝ} (mp:0<M) (gn:∀i,0≤g i)
    (nn:∀i<m,0≤f i) (v:ℕ→ℝ) (vm:Monotone v) (j:ℕ) :
    let S:=(∑i∈Finset.range m,f i)+M
    let R:=(S/M)^2
    let w:=(fun k:ℕ=>M^2/S*v ((m+1)*k+m))
    (∑i∈Finset.range ((m+1)*j),contact (tape g f m M i*v i))≤
    R*∑k∈Finset.range j,contact (g k*w k) := by
  intro S R w
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ (n:=j),mul_add]
    apply add_le_add ih
    rw [Finset.sum_range_succ]
    have ins:(∑i∈Finset.range m,contact (tape g f m M ((m+1)*j+i)*v ((m+1)*j+i)))=
        ∑i∈Finset.range m,contact ((f i*g j)*v ((m+1)*j+i)):=by
      apply Finset.sum_congr rfl
      intro i hi
      have small:=Finset.mem_range.mp hi
      rw [cell_position j i (show i<m+1 by omega),ite_eq_left small]
    rw [ins,cell_position j m (Nat.lt_succ_self m),ite_eq_right (Nat.lt_irrefl m)]
    exact end_fee f m mp (gn j) nn (fun i=>v ((m+1)*j+i)) (vm.comp (monotone_const.add monotone_id))

lemma stamp {A B U V K:ℝ} (a1:1≤A) (b1:1≤B) (u1:1≤U) (v1:1≤V) (k1:1≤K) :
    (envelope A U)*(envelope B V+1) ≤ envelope (A*(K*V*B)) ((1+1/K)^2*U+V) := by
  let n:=envelope A U
  let m:=envelope B V
  let M:=K*V*B
  have mp:0<M:=mul_pos (mul_pos (zero_lt_one.trans_le k1) (zero_lt_one.trans_le v1)) (zero_lt_one.trans_le b1)
  have ap:=zero_lt_one.trans_le a1
  obtain ⟨g,gb,gfee⟩:=Balance.extremum (A:=A) (zero_le_one.trans u1)
  obtain ⟨f,fb,ffee⟩:=Balance.extremum (A:=B) (zero_le_one.trans v1)
  let g' i:=max 1 (g i)
  have same (i:ℕ) (hi:i<n):g' i=g i:=max_eq_right (gb i hi).1
  have nw (i:ℕ):0≤g' i:=zero_le_one.trans (le_max_left ..)
  let S:=(∑i∈Finset.range m,f i)+M
  have fp i hi:0≤f i:=(zero_le_one.trans (fb i hi).1)
  have sp:0<S:=add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i hi=>fp i (Finset.mem_range.mp hi))) mp
  have cap:=Segments.Division.global V B (zero_lt_one.trans_le b1) (fun i hi=>⟨fp i hi,(fb i hi).2⟩) (ffee m le_rfl)
  have R:(S/M)^2≤(1+1/K)^2:=by
    apply pow_le_pow_left₀ (div_nonneg sp.le mp.le)
    rw [div_le_iff₀ mp]
    have id:(1+1/K)*M=M+V*B:=by dsimp only [M];field_simp
    rw [id];dsimp only [S];linarith only [cap]
  have mm:1≤M:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le k1 v1) b1
  have bm:B≤M:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le k1 v1) (zero_le_one.trans b1)
  apply maximum (mul_pos ap mp)
  refine ⟨tape g' f m M,?_,?_⟩
  · intro i hi
    have ii:i/(m+1)<n:=(Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr hi
    have u:g' (i/(m+1))≤A:=(same _ ii).trans_le (gb _ ii).2
    have w:1≤(if i%(m+1)<m then f (i%(m+1)) else M) ∧ (if i%(m+1)<m then f (i%(m+1)) else M)≤M:=by
      split <;> rename_i yes
      · exact ⟨(fb _ yes).1,(fb _ yes).2.trans bm⟩
      · exact ⟨mm,le_rfl⟩
    exact ⟨one_le_mul_of_one_le_of_one_le w.1 (le_max_left ..),(mul_le_mul w.2 u (nw _) mp.le).trans_eq (mul_comm M A)⟩
  · intro t ht v vp vm
    let j:=t/(m+1)
    let l:=t%(m+1)
    change t≤n*(m+1) at ht
    have ht':t≤(m+1)*n:=ht.trans_eq (Nat.mul_comm ..)
    have jt:j≤n:=by
      have de:t/(m+1)≤(n*(m+1))/(m+1):=Nat.div_le_div_right ht
      exact de.trans (le_of_eq (Nat.mul_div_cancel n (Nat.succ_pos m)))
    have lm:l≤m:=Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))
    have eq:t=(m+1)*j+l:=(Nat.div_add_mod ..).symm
    rw [eq,Finset.sum_range_add]
    have tot:=total mp nw (fun i hi=>fp i hi) v vm j
    let w k:=M^2/S*v ((m+1)*k+m)
    have wpos i:0<w i:=mul_pos (div_pos (sq_pos_of_pos mp) sp) (vp _)
    have wmon:Monotone w:=fun x y h=>mul_le_mul_of_nonneg_left (vm (by gcongr)) (div_nonneg (sq_nonneg M) sp.le)
    have old:=gfee j jt w wpos wmon
    have fs: (∑i∈Finset.range j,contact (g' i*w i))≤U:=by
      apply le_trans _ old
      exact (Finset.sum_congr rfl fun i hi=>by rw [same _ ((Finset.mem_range.mp hi).trans_le jt)]).le
    apply add_le_add (tot.trans ((mul_le_mul_of_nonneg_left fs (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right R (zero_le_one.trans u1))))
    have p:g' j>0:=zero_lt_one.trans_le (le_max_left ..)
    have post:=ffee l lm (fun i=>g' j*v ((m+1)*j+i)) (fun i=>mul_pos p (vp _))
      (fun x y h=>mul_le_mul_of_nonneg_left (vm (by omega)) p.le)
    apply le_trans _ post
    apply Finset.sum_le_sum;intro i hi
    have il: i<m:=(Finset.mem_range.mp hi).trans_le lm
    rw [cell_position j i (by omega),ite_eq_left il,mul_assoc]

end LongTails.Proofs.SeparableLogisticIsotonic.CutTensor

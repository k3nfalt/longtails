import LongTails.Proofs.SeparableLogisticRelay.RelaySweepFactor
import LongTails.Proofs.SeparableLogisticRelay.RelayChargedRanges
import LongTails.Proofs.SeparableLogisticRelay.RelayLiftCost
import LongTails.Proofs.SeparableLogisticRelay.RelayReadSlow
namespace LogisticUniformCollision.Param
open Replay RelayLip Set LogisticUniformRelay
lemma seed_scores {B c e v:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c) (ee:|e|≤μ) (vv:|v|≤μ):
    let J:=rounds B;let F:=frame (V J) c e;let G:=frame (V J) c v;let ρ:=100*|e-v|/V J
    (∀a:ℝ,a=e ∨ a=v→∀t≤J,danger B (frame (V J) c a) t≤1/1000) →
    ∀i,|scores F (run B F (J+1)) i-scores G (run B G (J+1)) i|≤100*B*ρ*Real.exp (B/10^6):=by
  intro J F G ρ safe
  obtain ⟨NN,VN,n,_,_,_,_,_,_⟩:=counts large
  have b:0<B:=by linarith only [large]
  have cv:10^24*V J≤c:=by linarith only [VN,large,cp]
  have geom:RelayLip.Close F G ρ:=parametric n cv ee vv
  have rp:0≤ρ:=(abs_nonneg _).trans (geom.matrix 0 0)
  have U:=unit_gram (seed_corridor large lg cp ee)
  let gap:=fun (w p:State) (A:ℝ)=>∀i,|scores F w i-scores G p i|≤A
  have mono {w p:State} {A Z:ℝ} (u:A≤Z) (h:gap w p A):gap w p Z:=fun i=>(h i).trans u
  have orig (f:Frame) (i:Fin 3):scores f (State.start f) i=(∑j,gram f i j)/2:=by
    fin_cases i <;> simp [State.start,scores,gram,State.first,State.second,State.third,Frame.a,Frame.b,Frame.d,Frame.z,Frame.K,Fin.sum_univ_succ] <;> ring
  have zero:gap (State.start F) (State.start G) (2*ρ):=by
    intro i;rw [orig,orig,diff_div (by norm_num : (0:ℝ)<2),←Finset.sum_sub_distrib]
    apply (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num:(0:ℝ)≤2)).trans
    have h:∑j:Fin 3,|gram F i j-gram G i j|≤∑_j:Fin 3,ρ:=Finset.sum_le_sum (fun j _=>geom.matrix i j)
    simp at h;linarith only [h,rp]
  have ln:0≤Real.log B+3:=by linarith only [lg]
  have exp:1+3*B≤Real.exp (Real.log B+3):=by
    rw [Real.exp_add,Real.exp_log b];have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) Real.exp_one_gt_two.le 3
    rw [←Real.exp_nat_mul] at h;norm_num at h
    nlinarith only [mul_le_mul_of_nonneg_right h b.le,large]
  have generic (w p:State) {A:ℝ} (au:0≤A) (h:gap w p A):
      gap (realStep B F w) (realStep B G p) (Real.exp (Real.log B+3)*A+3*ρ):=by
    intro i
    have h0:=score_step b.le au rp zero_le_one U geom.matrix h (fun j=>Or.inl ⟨(Reset.probabilities B F w j).2,(Reset.probabilities B G p j).2⟩) i
    nlinarith only [h0,mul_le_mul_of_nonneg_right exp au]
  let first:=fun (j:ℕ) (A:ℝ)=>gap (orbit B F (State.start F) j) (orbit B G (State.start G) j) A
  have p0:first 0 (2*ρ):=zero
  have pre0:=expand_count (P:=first) (u:=2*ρ) (ρ:=3*ρ) (a:=Real.log B+3) 3 ln (by positivity) (by positivity) p0 (fun _ _ _ h u=>mono h u)
    (fun j _ A a h=>by dsimp only [first,orbit];rw [Function.iterate_succ_apply',Function.iterate_succ_apply'];exact generic _ _ a h)
  have pre:gap (run B F 0) (run B G 0) (11*ρ*Real.exp (3*(Real.log B+3))):=by
    change first 3 _;convert pre0 using 1; norm_num; ring
  have pos (j:ℕ):0≤sweepLog B j:=by
    unfold sweepLog;split
    · norm_num
    · split
      · norm_num
      · linarith only [lg]
  let P:=fun j A=>gap (run B F j) (run B G j) A
  have epoch (j:ℕ) (jt:j<J+1) (A:ℝ) (ap:0≤A) (h:P j A):
      P (j+1) ((A+33*ρ)*Real.exp (11*sweepLog B j)):=by
    let Q:=fun (k:ℕ) (Z:ℝ)=>gap (orbit B F (run B F j) k) (orbit B G (run B G j) k) Z
    have q0:Q 0 A:=h
    have H:=expand_count (P:=Q) (u:=A) (ρ:=3*ρ) (a:=sweepLog B j) 11 (pos j) (by positivity) ap q0 (fun _ _ _ h u=>mono h u)
      (fun k lt Z z zz=>by dsimp only [Q,orbit];rw [Function.iterate_succ_apply',Function.iterate_succ_apply'];exact sweep_update large lg cp ee vv (by omega : j≤J) safe ⟨k,lt⟩ geom zz)
    dsimp only [P];rw [run_succ,run_succ];change Q 11 _;convert H using 1; norm_num; ring
  let t:=J+1
  have all:=expand_epochs (P:=P) (u:=11*ρ) (ρ:=33*ρ) (x:=3*(Real.log B+3)) t (fun j=>11*sweepLog B j) (by positivity) (by positivity) (by positivity) (fun j _=>mul_nonneg (by norm_num) (pos j)) pre (fun _ _ _ h u=>mono h u) epoch
  have term (j:ℕ) (hj:j≤J):sweepLog B j≤(1/10^20)+(if shell (rounds B)≤j then 23 else 0)+(if rounds B-⌈100*(Real.log B+11)⌉₊≤j then Real.log B+3 else 0):=by
    unfold sweepLog;split
    · split <;> split <;> linarith only [lg]
    · next h=>
        rw [ite_eq_left (not_le.mp h).le]
        split
        · split <;> linarith only [lg]
        · next u=>
            have g:((J:ℕ):ℝ)-(j:ℝ)<(⌈100*(Real.log B+11)⌉₊:ℕ):=lt_of_lt_of_le (lt_of_not_ge u) (Nat.le_ceil _)
            have cast:(↑(J-j:ℕ):ℝ)=(J:ℝ)-(j:ℝ):=Nat.cast_sub hj
            rw [←cast] at g
            have hh:J-j<⌈100*(Real.log B+11)⌉₊:=by exact_mod_cast g
            rw [ite_eq_left (show rounds B-⌈100*(Real.log B+11)⌉₊≤j by change J-_≤j;omega)]
            linarith only [lg]
  have ex:=Real.exp_le_exp.mpr (interleaved_charge large lg _ term)
  rw [Finset.mul_sum] at ex
  have len:(J:ℝ)<2*B+1:=Nat.ceil_lt_add_one (by positivity)
  have count:11+33*(t:ℝ)≤100*B:=by dsimp only [t];rw [Nat.cast_add,Nat.cast_one];linarith only [large,len]
  intro i;apply (all i).trans;apply mul_le_mul _ ex (Real.exp_pos _).le (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right count rp]
end LogisticUniformCollision.Param

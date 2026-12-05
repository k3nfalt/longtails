import LongTails.Proofs.SeparableLogisticIsotonic.CoarsePrice
namespace LogisticRenewal.Motif
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal

lemma coarse_boundary (a : ℕ→ℝ) (k m : ℕ→ℕ) (p e : ℕ→ℝ) {b c : ℝ}
    (bp : 0<b) (cn : 0≤c) (kp : ∀j,0<k j) (mp : ∀j,0<m j)
    (J:ℕ) (en : ∀j<J,0≤e j) (clip : ∀j<J,p j≤e j/(64*b))
    (linear : ∀j<J,(m j:ℝ)*p j=64*total a (ends k j) (k j))
    (quad : ∀j<J,64^2*(∑i∈Finset.range (k j),(a (ends k j+i))^2)≤(m j:ℝ)*e j)
    (cert : ∀v:ℕ→ℝ,(∀i,0<v i)→Monotone v→∑i∈Finset.range (ends k J),contact (a i*v i)≤c)
    (v : ℕ→ℝ) (vp:∀i,0<v i) (vm:Monotone v) :
    ∑j∈Finset.range J,∑i∈Finset.range (m j),value (p j) (e j) (v (ends m j+i))
      ≤past a (ends k J) (1/b):=by
  let U:ℝ:=1/(64*b)
  have up : 0<U:=by dsimp [U];positivity
  let w i:=min U (v i)
  let z j:=mean (fun i=>w (ends m j+i)) (m j)
  have wpos i : 0<w i:=lt_min up (vp i)
  have wmono : Monotone w:=monotone_const.min vm
  have zpos j : 0<z j:=div_pos (Finset.sum_pos (fun i _=>wpos (ends m j+i))
    ⟨0,Finset.mem_range.mpr (mp j)⟩) (by exact_mod_cast (mp j))
  have zcap j : z j≤U:=mean_le (mp _) (fun _ _=>min_le_left ..)
  have zmon : Monotone z:=by
    intro j l jl;rcases eq_or_lt_of_le jl with rfl|lt
    · exact le_rfl
    apply mean_le (mp _);intro i hi;apply le_mean (mp _);intro i' _
    apply wmono
    have x:ends m (j+1)≤ends m l:=(increasing m mp).monotone lt
    rw [next] at x;omega
  let t i:=64*z (owner (ends k) i)
  have tpos i : 0<t i:=mul_pos (by norm_num) (zpos _)
  have tmon:Monotone t:=by
    intro i j ij;exact mul_le_mul_of_nonneg_left (zmon (monotone_nat_of_le_succ (fun x=>(owner_succ (ends k) x).1) ij)) (by norm_num)
  have tc i : t i≤1/b:=by
    have zc:=mul_le_mul_of_nonneg_left (zcap (owner (ends k) i)) (show (0:ℝ)≤64 by norm_num)
    have exactU : (64:ℝ)*U=1/b:=by dsimp [U];ring
    simpa only [t,exactU] using zc
  have lower : ∀j<J,(∑i∈Finset.range (m j),value (p j) (e j) (v (ends m j+i)))≤
      ∑i∈Finset.range (k j),contact (a (ends k j+i)*t (ends k j+i)) :=by
    intro j jl
    have cost:=coarse_cell a (ends k j) (k j) (m j) (fun i=>w (ends m j+i)) (mp _) (en _ jl) (linear _ jl) (quad _ jl)
    apply le_trans _ (cost.trans_eq ?_)
    · apply Finset.sum_le_sum;intro i _;apply clamp (en _ jl);simpa only [U,←div_eq_mul_one_div] using clip _ jl
    · apply Finset.sum_congr rfl;intro i hi
      have id : owner (ends k) (ends k j+i)=j:=owner_at _ (empty _) (increasing k kp) (Nat.le_add_right ..)
        (by rw [next];have h:=Finset.mem_range.mp hi;omega)
      dsimp only [t];rw [id]
  have bound:=Finset.sum_le_sum (s:=Finset.range J) (fun j hj=>lower j (Finset.mem_range.mp hj))
  rw [join (fun i=>contact (a i*t i)) k J] at bound
  apply bound.trans (le_csSup ?_ (Set.mem_insert_of_mem _ ?_))
  · exact ⟨c,receipts_bound cn cert⟩
  · exact ⟨t,tpos,tmon,fun i _=>tc i,rfl⟩
end
end LogisticRenewal.Motif

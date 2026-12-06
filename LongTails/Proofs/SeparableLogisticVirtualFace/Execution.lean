import LongTails.Proofs.SeparableLogisticVirtualFace.Count
import LongTails.Proofs.SeparableLogisticIntervals.Public

open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution SeparableLogisticNormalization LongTails.Proofs.SeparableLogisticIntervals
open LongTails.Algorithms.SeparableLogisticIntervalChoice (level)
open scoped RealInnerProductSpace Classical
open LongTails.Algorithms.SeparableLogisticVirtualFace

namespace LongTails.Proofs.SeparableLogisticVirtualFace
noncomputable section

lemma executed {p:Params}(D:Instance p)(hγ:0<p.γ)(hε:0<p.ε)(hn:5≤(p.n:ℕ))
    (O:Oracle (Point p) (Point p × Bool))(hO:spec.admissible p D O):
    let η:=scale p*(p.n:ℝ)/p.R^2
    0<η ∧ ∀ (s:(gd p η).Seed)(ξ:(k:ℕ)→O.Seed k),
      loss D.val (execute O (gd p η) (fun _=>cap p) s ξ)≤p.ε:=by
  obtain ⟨hr,x,u,un,hx,sep,rowEq⟩:=rows_scaled D hγ
  intro η
  let n:ℕ:=p.n
  let c:=(p.R/p.γ)^2
  let g:=p.γ/(2*p.R)
  let m:=min (1/2) ((n:ℝ)*p.ε/2)
  let U:=2*(n:ℝ)/g^2
  let T:=cap p
  let B:=scale p
  let θ:=min (g^2*m/(8*(n:ℝ))) (g^2*m^2/(4*U*(n:ℝ)*T))
  have np:0<(n:ℝ):=by dsimp only [n];exact_mod_cast p.n.pos
  have gp:0<g:=by dsimp only [g];positivity
  have mp:0<m:=lt_min (by norm_num) (by positivity)
  have Up:0<U:=by dsimp only [U];positivity
  have Tp:0<(T:ℝ):=by exact_mod_cast (by dsimp only [T,cap,LongTails.Algorithms.SeparableLogisticVirtualFace.bound];omega:0<T)
  have tp:0<θ:=lt_min (by positivity) (by positivity)
  have b1:2/m≤B:=(le_max_left ..).trans (le_max_left ..)
  have b2:4/(θ*g^2*m)≤B:=(le_max_right ..).trans (le_max_left ..)
  have b3:(n:ℝ)/m^2≤B:=le_max_right ..
  have bp:0<B:=(div_pos (by norm_num) mp).trans_le b1
  have ghost : (n:ℝ)*T*θ*U≤g^2*m^2/4:=by
    have b:=(le_div_iff₀ (show 0<4*U*(n:ℝ)*T by positivity)).mp (show θ≤_ from min_le_right _ _)
    linarith only [b]
  have thermal:1/(B*θ)≤g^2*m/4:=(div_le_iff₀ (mul_pos bp tp)).mpr (by
    linarith only [(div_le_iff₀ (mul_pos (mul_pos tp (sq_pos_of_pos gp)) mp)).mp b2])
  refine ⟨by change 0<B*(n:ℝ)/p.R^2;positivity,fun s ξ=>?_⟩
  rw [execute_stopped p D η O hO]
  suffices hit:∃j<T,loss D.val ((step D.val η)^[j] 0)≤p.ε by
    obtain ⟨j,lo,ok⟩:=hit;exact stopped_reaches _ _ lo.le ok
  by_contra! fail
  have live (j:ℕ)(jt:j<T):m≤∑i,weight x B j i:=by
    have f:=fail j jt
    rw [path_scaled D.val x hr.ne' rowEq B j] at f
    unfold loss at f
    simp_rw [score_scaled D.val x hr.ne' rowEq B] at f
    rw [lt_div_iff₀ np] at f
    simpa [m,n,Fintype.card_fin] using mass_of_failure x B p.ε j (by simpa [mul_comm] using f)
  have cap:total x B T≤U:=by
    simpa [U,n] using total_bound x u B gp un sep hx mp ((div_le_iff₀ mp).mp b1) T live
  let R:Run (Point p) (Fin p.n):=⟨x,u,B,θ,m,g,T,bp,tp,mp,gp,un,hx,sep,live,
    fun j jt=>by
      rw [Fintype.card_fin]
      exact ((div_le_iff₀ (sq_pos_of_pos mp)).mp b3).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mp.le (live j jt) 2) bp.le),
    thermal,by
      rw [Fintype.card_fin]
      have v:=mul_le_mul_of_nonneg_right cap (show 0≤(n:ℝ)*T*θ by positivity)
      nlinarith only [v,ghost]⟩
  obtain ⟨v,vn,vsep⟩:=SeparableLogisticFirstFaceSeparator.exact_margin D hγ
  let V:Point p:=(p.R/p.γ) • v
  have vu:‖V‖^2≤c:=by dsimp only [V,c];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hγ),vn,mul_one]
  have strong i : 1≤⟪V,x i⟫:=by
    dsimp only [V];rw [real_inner_smul_left,div_mul_eq_mul_div,le_div_iff₀ hγ,one_mul]
    have q:=vsep i;rw [rowEq i,real_inner_smul_right] at q;exact q
  have C:1≤c:=price_one_of_instance D hγ
  have n1:1≤(n:ℝ):=by dsimp only [n];exact_mod_cast p.n.pos
  have Ueq:U=8*(n:ℝ)*c:=by dsimp only [U,g,c];field_simp;ring
  have mU:m≤U:=by
    rw [Ueq];nlinarith only [show m≤1/2 from min_le_left ..,
      mul_le_mul_of_nonneg_left C (Nat.cast_nonneg n : 0≤(n:ℝ)),n1]
  have cost:U/m≤16*c*max (n:ℝ) (1/p.ε):=by
    rw [Ueq];apply (div_le_iff₀ mp).mpr
    rcases le_total (1/2:ℝ) ((n:ℝ)*p.ε/2) with h|h
    · rw [show m=1/2 from min_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (n:ℝ) (1/p.ε)) (zero_le_one.trans C)]
    · rw [show m=(n:ℝ)*p.ε/2 from min_eq_right h]
      have h1:= (div_le_iff₀ hε).mp (le_max_right (n:ℝ) (1/p.ε))
      nlinarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg n) (zero_le_one.trans C))]
  have bins:= (level_mono mp cap).trans (level_le mp mU cost)
  have warm j (jt:j<T) : (n:ℝ)/B≤∑i,weight x B j i:=by
    have sq:= (div_le_iff₀ (sq_pos_of_pos mp)).mp b3
    have sm:m^2≤m:=by nlinarith only [mul_le_mul_of_nonneg_left (show m≤1 from (min_le_left ..).trans (by norm_num: (1:ℝ)/2≤1)) mp.le]
    exact ((div_le_iff₀ bp).mpr (by nlinarith only [sq,mul_le_mul_of_nonneg_left sm bp.le])).trans (live j jt)
  have out:=ledger R V C vu strong (by simpa only [Fintype.card_fin] using warm)
    (by rw [Fintype.card_fin];exact_mod_cast hn) (by rw [Fintype.card_fin];exact cap.trans_eq Ueq) bins
  rw [Fintype.card_fin] at out
  exact lt_irrefl T out

end

end LongTails.Proofs.SeparableLogisticVirtualFace

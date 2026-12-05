import LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarShape
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodScaledBank
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarLeaf
noncomputable section
open LogisticRenewal.Motif LogisticRenewal.Period LogisticRenewal.Rolling CalendarTrace
open scoped RealInnerProductSpace
variable {p d:ℕ→ℝ} {n:ℕ} {C:ℝ} (X:FiniteBank p d 0 (n+1) C) {α δ G:ℝ}

lemma threshold_value (gn:0≤G) (pp:∀i,0<p i) (j:Label n):
    ⟪pos X α δ G j,row X α δ G j⟫=if j=0 then 0 else -G:=by
  by_cases eq:j=0
  · subst j;simp [origin]
  rw [ite_eq_right eq,pos,row,dot_chart,time_val,real_inner_smul_right,real_inner_smul_left,X.contact _ j.isLt,mul_zero,mul_zero,
      private_own,zero_add,zero_add,real_inner_smul_right,inner_sub_left,flag_spend _ gn (fun i=>pp i) _ _ (next_diff j)]
  have nex: next j≠some 0:=by
    unfold next
    split
    · intro h
      have e:=congrArg Fin.val (Option.some.inj h)
      change j.val+1=0 at e;omega
    · intro h;cases h
  have off (t:Option (Label n)) (no:t≠some 0):
      ⟪flag (fun i:Label n=>p i) G (some 0),flag (fun i:Label n=>p i) G t⟫=0:=by
    cases t with
    | none=>rw [flag,inner_zero_right]
    | some t=>
      have neq:(0:Label n)≠t:=fun e=>no (congrArg some e.symm)
      rw [flag,flag,marker_read,ite_eq_right neq]
  rw [inner_sub_right,off _ nex,off _ (by simpa using eq),sub_self,sub_zero]
  field_simp [(pp j).ne']

lemma thermal_cost {r Q:ℝ} (r64:64≤r) (q:1≤Q) (dose:∀i,1≤p i)
    (nextBound:∀i,p (i+1)≤2*Q*p i) (unit:∀i≤n,d i=1)
    (j:Label n) :
    let α:=1-8/r
    let δ:=1/r
    let G:=1/(r^3*(1+Q))
    1/2≤‖row X α δ G j‖ ∧ ‖row X α δ G j‖≤1-4/r:=by
  intro α δ G
  have rp:0<r:=by linarith only [r64]
  have qp:0<Q:=zero_lt_one.trans_le q
  have gp:0<G:=by dsimp only [G];positivity
  have pp:=zero_lt_one.trans_le (dose j)
  have ord:(next j).elim 0 (fun i:Label n=>p i)≤2*Q*p j:=by
    simp only [next];split <;> first | exact nextBound j | exact mul_nonneg (by positivity) pp.le
  have non:0≤(next j).elim 0 (fun i:Label n=>p i):=by cases next j <;> simp [le_trans zero_le_one (dose _)]
  have resp:=radius X α δ G j (fun i=>zero_lt_one.trans_le (dose _)) gp.le
  rw [unit j (Nat.le_of_lt_succ j.isLt),one_pow,mul_one] at resp
  have unitp:p j≤(p j)^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr (dose j)) pp.le]
  have fee:G*(p j+(next j).elim 0 (fun i:Label n=>p i))/(p j)^2≤2/r^3:=by
    apply (div_le_iff₀ (sq_pos_of_pos pp)).mpr
    dsimp only [G]
    field_simp
    nlinarith only [ord,unitp,mul_le_mul_of_nonneg_left unitp qp.le,pp.le]
  have safe:0≤G*(p j+(next j).elim 0 (fun i:Label n=>p i))/(p j)^2:=by positivity
  have al:1/2≤α:=by dsimp only [α];field_simp;linarith only [r64]
  have r4:4/r≤1:= (div_le_one rp).mpr (by linarith only [r64])
  constructor
  · nlinarith only [resp,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) al 2,sq_nonneg δ,
      safe,norm_nonneg (row X α δ G j)]
  · apply (sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr r4)).mp
    apply resp.le.trans
    apply (add_le_add_right fee _).trans
    dsimp only [α,δ]
    field_simp
    nlinarith only [r64,mul_le_mul_of_nonneg_right r64 rp.le,sq_nonneg (r-1)]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarLeaf

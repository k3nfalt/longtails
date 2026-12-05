import LongTails.Proofs.SeparableLogisticIsotonic.PeriodTableLedger
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodOuterFlags
namespace LogisticRenewal.Motif.Segments.Choice
noncomputable section
open LogisticRenewal.Period
open scoped RealInnerProductSpace
variable {a:ℕ→ℝ} {T J:ℕ} {A b c Q:ℝ} (X:Choice a T J A b c Q)
variable (C:X.CoarseBank) (F:X.FineBank)
def physicalScale (L:ℝ):ℝ:=2*Size.gain L
lemma physicalScale_pos {L:ℝ} (ll:2≤L):0<physicalScale L:=mul_pos (by norm_num) (Size.gains ll).1
lemma scale_pos {L:ℝ} (ll:256≤L):0<physicalScale L:=physicalScale_pos (by linarith)
variable {L κ:ℝ} (ll:256≤L)
local notation "aa" => Size.a L
local notation "δ" => Size.d L
local notation "z" => physicalScale L
local notation "zp" => scale_pos ll
local notation "Z" => X.table C F aa δ κ z zp
local notation "Y" => C.scaled z (le_of_lt (scale_pos ll))
local notation "V" => F.scaled z (le_of_lt (scale_pos ll))

lemma unitRows (ql:2*Q≤L) (cs:64*(1+c)^2≤L) (b1:1≤b)
    (ba:b≤A) (bal:A=b^2) (kn:0≤κ) (kl:κ≤L) (bd:∀i<T,0≤a i ∧ a i≤A)
    (cap:(∑i∈Finset.range T,a i)≤c*A) : ∀i,‖(Z).vec i‖≤1:=by
  have lm:2≤L:=by linarith
  have sg:=Size.gains lm
  have anum:=sg.2.2.1
  have pos:=X.controls C F aa δ κ z zp b1 ba sg.2.1 kn bd cap
  have pulse:=X.G.pulseBounds (zero_lt_one.trans_le b1) ba (by linarith only [X.fp]) bd cap
  intro key;cases key with
  | inl i=>
    apply (Z).unit_fine kn pos.fp i (b:=δ)
    · change ‖(Z).ins i‖^2+δ^2+δ≤1
      have pay:=Build.fine_cost Y V (0:Fin (X.fine.N+1)) X.G.outerPick aa δ κ (X.heat κ z) (fun j=>z*X.G.r j) i
      change ‖(Z).ins i‖^2=aa^2*(1:ℝ)^2 at pay
      nlinarith only [pay,sg.2.2.2.2,sq_nonneg δ]
    · change κ*((Z).f i+(next i).elim 0 (Z).f)+((Z).finHeat i)^2≤δ*((Z).f i)^2
      have eq:((Z).finHeat i)^2=(if next i=none then κ*z*(256*X.F^2) else 0):=by
        unfold Table.finHeat;split
        · rw [neg_sq];exact X.heater κ z zp kn
        · norm_num
      rw [eq];exact X.fineFlags ll kn kl ql i
  | inr j=>
    apply (Z).unit_outer kn pos.ap pos.fp j (b:=δ) (α:=aa)
    · have main:=Build.outer_cost Y V (0:Fin (X.fine.N+1)) X.G.outerPick aa δ κ (X.heat κ z) (fun k=>z*X.G.r k) j
      change ‖(Z).out j‖^2=aa^2*(z*X.G.p j*X.G.d j)^2 at main
      rw [main]
      have budget:=(pulse j).2.2.2.2.1
      have tiny:=X.innerNorm C F aa δ κ z zp anum.le
      have iq:=pow_le_pow_left₀ (norm_nonneg _) tiny 2
      cases hit:X.G.outerPick j with
      | false=>
        have none:(Z).wipe j=0:=by simp [Table.wipe,table,build,hit]
        rw [none,norm_zero];simp only [hit,Bool.false_eq_true,↓reduceIte,add_zero] at budget
        have mult:=mul_le_mul_of_nonneg_left budget (mul_nonneg (sq_nonneg aa) (sq_nonneg z))
        change _≤aa^2*(z*X.G.r j)^2;nlinarith only [mult]
      | true=>
        have wipe:(Z).wipe j= -(Z).innerPos (X.fine.N+1):=by simp [Table.wipe,table,build,hit]
        rw [wipe,norm_neg];simp only [hit,↓reduceIte] at budget
        have mult:=mul_le_mul_of_nonneg_left budget (mul_nonneg (sq_nonneg aa) (sq_nonneg z))
        change _≤aa^2*(z*X.G.r j)^2;nlinarith only [mult,iq]
    · intro hit
      have rr:=(pulse j).2.2.2.2.2 hit
      have sum:=X.fineSquare C F aa δ κ z zp
      have ff:0≤4*X.F:=by linarith only [X.fp]
      have cmp:4*X.F≤X.G.r j:=by linarith only [rr,ff]
      exact sum.trans (pow_le_pow_left₀ (mul_nonneg (zp).le ff) (mul_le_mul_of_nonneg_left cmp (zp).le) 2)
    · let fo:=(Z).start (next j)
      let vf:=fo.elim 0 (fun i=>X.fine.f i)
      let vo:=(next j).elim 0 X.G.r
      have uf:0≤X.U:=(by linarith only [X.fine.low 0]:0≤X.fine.f 0).trans (X.fine.high 0)
      have cu:0≤64*c*A:=by have cc:=X.paid.1.trans X.paid.2;have ap:=b1.trans ba;positivity
      have fmax:vf≤X.U:=by cases e:fo with | none=>simpa [vf,e] using uf | some i=>simpa [vf,e] using X.fine.high i
      have omax:vo≤64*c*A:=by cases e:next j with | none=>simpa [vo,e] using cu | some i=>simpa [vo,e,mul_assoc] using (pulse i).2.2.2.1.trans (pulse i).2.1
      have fs:fo.elim 0 (Z).f=z*vf:=by cases e:fo <;> simp [vf,e,table,build]
      have os:(next j).elim 0 (Z).a=z*vo:=by cases e:next j <;> simp [vo,e,table,build]
      have hot:((Z).hot j)^2≤κ*z*(256*X.F^2):=by unfold Table.hot;split;exact (X.heater κ z zp kn).le;norm_num;exact mul_nonneg (mul_nonneg kn (zp).le) (mul_nonneg (by norm_num) (sq_nonneg _))
      have eq:=X.outerFlags ll cs kn kl b1 bal j (pulse j).2.2.1 fmax omax
      change κ*(fo.elim 0 (Z).f+(Z).a j+(next j).elim 0 (Z).a)+_≤_
      rw [fs,os];exact (add_le_add (le_refl _) hot).trans eq
    · exact sg.2.2.2.2
end
end LogisticRenewal.Motif.Segments.Choice

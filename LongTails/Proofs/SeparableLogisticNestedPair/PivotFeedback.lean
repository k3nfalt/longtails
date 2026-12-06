import LongTails.Proofs.SeparableLogisticNestedPair.CalendarBounds
import LongTails.Proofs.SeparableLogisticNestedPair.ThermalResolution

namespace LongTails.Proofs.SeparableLogisticNestedPair.Model

open SeparableLogisticMixedPivots (Gate lower)
open ExpandedClock (rank)
open SeparableLogisticBoxInverse (odds)
variable {K P J : ℕ} {w : Model K P J} {τ t : ℝ}
noncomputable section

def correction (w : Model K P J) (k : Fin K) (a : Gate P) :=
  let s := w.coreChart k a
  match a with
  | .third => oldCorrection w.Kx (w.g/w.Kx) w.h s
  | _ => -(w.b/w.Kx)*avg s

lemma block_fit (W : Windows w τ t) (k : Fin K) (s : Fin (2*P)) : BlockOK (lower w.δ P) t (w.block k s) := by
  have v := blocks_good W.scale W.time w.gates W.fit W.tiny (blockNo k s) (block_lt k s)
  rwa [at_no] at v

lemma pair_chart (W : Windows w τ t) (k : Fin K) (s : Fin (2*P)) :
    let z := w.track k s 0
    0≤z.p ∧ 0≤z.m ∧ mass z≤5*w.b := by
  intro z
  have O := block_fit W k s
  have so := chart_at W (blockNo k s) (block_lt k s).le
  have e := entryBounds W.bp W.positive W.heat O so
  have bnd := mul_le_of_le_one_right W.bp.le O.thi
  have nn := mul_nonneg W.bp.le (W.positive.le.trans O.tlo)
  let a:=w.block k s
  let s':=entered w.b a (w.after (blockNo k s))
  change 0≤s'.p+w.b*a.dose ∧ 0≤s'.m+w.b*a.dose ∧
    s'.p+w.b*a.dose+(s'.m+w.b*a.dose)≤5*w.b
  have p : 0≤s'.p := e.1
  have m : 0≤s'.m := e.2.1
  have top : s'.p+s'.m≤3*w.b := e.2.2
  exact ⟨add_nonneg p nn,add_nonneg m nn,by linarith only [top,bnd]⟩

lemma old_correction (W : Windows w τ t) (k : Fin K) (a : Gate P) :
    |w.correction k a| ≤ max (5*w.b) (3*t) := by
  cases a with
  | third =>
    apply le_trans _ (le_max_right ..)
    change |(w.g/w.Kx)*avg _+w.h/(1-w.Kx)*skew _|≤3*t
    rw [W.helper]
    exact resetRead W.kp W.ku W.bp.le W.bk W.hb (w.gates.mid k) (W.fit.mid k).1 (W.fit.mid k).2
  | initial =>
    apply le_trans _ (le_max_left ..)
    let z:=w.gates.mid k
    have az := (avg_skew (W.fit.mid k).1 (W.fit.mid k).2).1
    have u := weightRange W.scale W.time w.gates W.fit.core k .initial
    have bu := mul_le_of_le_one_right W.bp.le (u.2.trans (by norm_num))
    have b0 := mul_nonneg W.bp.le (W.positive.le.trans u.1)
    have bm := mul_le_of_le_one_right W.bp.le (u.1.trans (u.2.trans (by norm_num)))
    have t1 : t≤w.b := by linarith only [W.heat,bm,W.bp]
    have v : w.b/w.Kx≤1 := (div_le_one W.kp).mpr (by linarith only [W.bp,W.bk])
    have eq : avg (w.coreChart k .initial)=avg z+w.b*w.coreWeight k .initial := by
      dsimp [coreChart,z,avg,shift];ring
    change |-(w.b/w.Kx)*avg (w.coreChart k .initial)|≤_
    rw [abs_mul,abs_neg,abs_of_nonneg (div_nonneg W.bp.le W.kp.le),eq]
    apply (mul_le_of_le_one_left (abs_nonneg _) v).trans
    apply (abs_add_le ..).trans
    change 0≤w.b*w.coreWeight k .initial at b0
    change w.b*w.coreWeight k .initial≤w.b at bu
    change |avg z|≤t at az
    rw [abs_of_nonneg b0]
    linarith only [az,t1,bu,W.bp]
  | pair i f =>
    apply le_trans _ (le_max_left ..)
    have p:=pair_chart W k (rank i f)
    let s:=w.coreChart k (.pair i f)
    have nn : 0≤avg s := div_nonneg (add_nonneg p.1 p.2.1) (by norm_num)
    have v : w.b/w.Kx≤1 := (div_le_one W.kp).mpr (by linarith only [W.bp,W.bk])
    change |-(w.b/w.Kx)*avg s|≤5*w.b
    rw [abs_mul,abs_neg,abs_of_nonneg (div_nonneg W.bp.le W.kp.le),abs_of_nonneg nn]
    apply (mul_le_of_le_one_left nn v).trans
    have cap : s.p+s.m≤5*w.b := p.2.2
    dsimp only [avg];linarith only [cap,W.bp]

lemma coreFeedback {c B err L : ℝ} (W : Windows w τ (1/c)) (hc : 4≤c) (hot : ThermalResolution.heat c≤B)
    (minDose : 1/c ≤ w.b*lower w.δ P/8192) (margin : 16*(1/c)≤τ ∧ 20*w.b≤τ)
    (slack : 1/2≤L) (k : Fin K) (a : Gate P) (er : |err|≤1/(10*B)) :
    |((odds (w.coreWeight k a)/B-err)-w.correction k a)/L|≤τ := by
  have cap := all_weights W (.core k a)
  have a1 := (ThermalResolution.inverse hc hot (minDose.trans cap.1) cap.2 er).1
  have c1 := old_correction W k a
  have nn : 0≤1/c := by positivity [show 0≤c by linarith only [hc]]
  have c2 : |w.correction k a|≤τ/4 := c1.trans (max_le (by linarith only [margin.2]) (by linarith only [margin.1,nn]))
  have l0 : 0<L := by linarith
  rw [abs_div,abs_of_pos l0,div_le_iff₀ l0]
  apply (abs_sub _ _).trans
  have pos : 0≤τ := W.time.noise.le
  have v := mul_le_mul_of_nonneg_left slack pos
  change |odds (w.coreWeight k a)/B-err| ≤ _ at a1
  linarith only [a1,c2,v,margin.1,pos,nn]

end
end LongTails.Proofs.SeparableLogisticNestedPair.Model

import LongTails.Proofs.SeparableLogisticNestedPair.SimultaneousReset

namespace LongTails.Proofs.SeparableLogisticNestedPair

noncomputable section

lemma microBounds {q d : ℝ} (qp : 0≤q) (qu : q≤1) (dn : 0≤d) (s : Scores)
    (sn : 0≤s.p ∧ 0≤s.m) (l r : ℕ→ℝ) (lo : ∀j,0≤l j ∧ 0≤r j) (J : ℕ)
    (ok : ∀j<J,d≤first (walk q s l r j) (l j) ∧ d≤second q (walk q s l r j) (l j) (r j)) :
    ∀j<J,
      let a := walk q s l r j
      let v := first a (l j)
      let w := second q a (l j) (r j)
      v≤mass s ∧ w≤mass s ∧ q*d≤a.m+q*v ∧ q*d≤(back q a (l j) (r j)).p := by
  have m : ∀ j≤J,mass (walk q s l r j)≤mass s := by
    intro j
    induction j with
    | zero => simp [walk]
    | succ j ih =>
      intro hj
      have f := ok j (by omega)
      have z := mul_nonneg (sub_nonneg.mpr qu) (add_nonneg (dn.trans f.1) (dn.trans f.2))
      have h := account q (walk q s l r j) (l j) (r j)
      exact (by change mass (back q _ _ _)≤_;linarith only [z,h] : mass (walk q s l r (j+1))≤mass (walk q s l r j)).trans (ih (by omega))
  intro j hj a v w
  have nn := nonneg qp s l r lo j sn (fun i hi => dn.trans (ok i (by omega)).2)
  have vv := ok j hj
  have v0 : 0≤v := dn.trans vv.1
  have vq := mul_le_of_le_one_left v0 qu
  have vm : v≤a.p := by dsimp only [v,first]; linarith only [(lo j).1]
  have mm : a.p+a.m≤mass s := m j hj.le
  change 0≤a.p ∧ 0≤a.m at nn
  have first' := mul_le_mul_of_nonneg_left vv.1 qp
  have second' := mul_le_mul_of_nonneg_left vv.2 qp
  change q*d ≤ q*v at first'
  change q*d ≤ q*w at second'
  refine ⟨by linarith only [mm,vm,nn.2],?_,by linarith only [first',nn.2],?_⟩
  · change a.m+q*v-r j≤mass s
    linarith only [vq,mm,vm,(lo j).2]
  · change q*d≤l j+q*w
    linarith only [second',(lo j).1]

structure Block where
  dose : ℝ
  left : ℕ → ℝ
  right : ℕ → ℝ
  reset : Option (ℝ × Scores)

def entered (b : ℝ) (a : Block) (out : Scores) := match a.reset with
  | none => out
  | some (u,z) => shift (b*u) z

def rewind (q b : ℝ) (a : Block) (out : Scores) (j : ℕ) :=
  walk q (shift (b*a.dose) (entered b a out)) a.left a.right j

def history (q b : ℝ) (J : ℕ) (blocks : ℕ → Block) (stop : Scores) : ℕ → Scores
  | 0 => stop
  | i+1 => rewind q b (blocks i) (history q b J blocks stop i) J

def GoodChart (b : ℝ) (s : Scores) := 0≤s.p ∧ 0≤s.m ∧ mass s≤b/64

structure BlockOK (m τ : ℝ) (a : Block) : Prop where
  tlo : m≤a.dose
  thi : a.dose≤1
  lo : ∀j,0≤a.left j ∧ 0≤a.right j
  hi : ∀j,a.left j≤τ ∧ a.right j≤τ
  guard : ∀ u z, a.reset = some (u,z) → m≤u ∧ u≤1 ∧ |z.p|≤τ ∧ |z.m|≤τ

lemma entryBounds {b m τ : ℝ} (bp : 0<b) (mp : 0<m) (heat : 65536*τ≤b*m)
    {a : Block} (ok : BlockOK m τ a) {out : Scores} (g : GoodChart b out) :
    0≤(entered b a out).p ∧ 0≤(entered b a out).m ∧ mass (entered b a out)≤3*b := by
  cases eq : a.reset with
  | none =>
    simp only [entered,eq]
    exact ⟨g.1,g.2.1,by linarith only [g.2.2,bp]⟩
  | some ur =>
    obtain ⟨u,z⟩ := ur
    obtain ⟨um,uu,zp,zm⟩ := ok.guard u z eq
    have p := abs_le.mp zp
    have m' := abs_le.mp zm
    have u1 := mul_le_mul_of_nonneg_left um bp.le
    have u2 := mul_le_of_le_one_right bp.le uu
    have bm := mul_pos bp mp
    simp only [entered,eq,shift,mass]
    exact ⟨by linarith only [p.1,heat,u1,bm],by linarith only [m'.1,heat,u1,bm],
      by linarith only [p.2,m'.2,heat,u1,u2,bp]⟩

lemma calendar {q b m τ : ℝ} (qlo : 1/2≤q) (qu : q≤1) (bp : 0<b) (mp : 0<m) (tn : 0≤τ)
    (heat : 65536*τ≤b*m) (J : ℕ) (depth : (1:ℝ)/2048≤(q^2)^J ∧ (q^2)^J≤1/1024)
    (blocks : ℕ→Block) (T : ℕ) (ok : ∀i<T,BlockOK m τ (blocks i))
    (stop : Scores) (gs : GoodChart b stop) :
    (∀i≤T,GoodChart b (history q b J blocks stop i)) ∧
    ∀i<T,∀j<J,
      let a := blocks i
      let s := rewind q b a (history q b J blocks stop i) j
      let u := first s (a.left j)
      let v := second q s (a.left j) (a.right j)
      b*m/8192 ≤ u ∧ u ≤ 5*b ∧ b*m/8192 ≤ v ∧ v ≤ 5*b ∧
      q*(b*m/8192)≤s.m+q*u ∧ q*(b*m/8192)≤(back q s (a.left j) (a.right j)).p := by
  have step (i : ℕ) (hi : i<T) (so : GoodChart b (history q b J blocks stop i)) := by
    let O := ok i hi
    have e := entryBounds bp mp heat O so
    exact insertTight qlo qu bp mp O.tlo O.thi tn heat _ ⟨e.1,e.2.1⟩ e.2.2 J depth _ _ O.lo O.hi
  have all (i : ℕ) (hi : i≤T) : GoodChart b (history q b J blocks stop i) := by
    induction i with
    | zero => exact gs
    | succ i ih => exact (step i (by omega) (ih (by omega))).2
  refine ⟨all,?_⟩
  intro i hi j hj a s u v
  have O := ok i hi
  have G := all i hi.le
  have e := entryBounds bp mp heat O G
  let start := shift (b*a.dose) (entered b a (history q b J blocks stop i))
  have prod := mul_pos bp (mp.trans_le O.tlo)
  have sp : 0≤start.p ∧ 0≤start.m := ⟨add_nonneg e.1 prod.le,add_nonneg e.2.1 prod.le⟩
  have val := step i hi G
  have N := microBounds (by linarith only [qlo] : 0≤q) qu (by positivity : 0≤b*m/8192) start sp a.left a.right O.lo J val.1 j hj
  have top : mass start ≤ 5*b := by
    have v' := mul_le_of_le_one_right bp.le O.thi
    have f := e.2.2
    dsimp only [start,shift,mass,a] at ⊢ f
    linarith only [v',f]
  exact ⟨(val.1 j hj).1,N.1.trans top,(val.1 j hj).2,N.2.1.trans top,N.2.2⟩

end

end LongTails.Proofs.SeparableLogisticNestedPair

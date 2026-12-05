import LongTails.Proofs.SeparableLogisticLightEpoch

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThreeWindow

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticPairLeak SeparableLogisticPairSteps SeparableLogisticRunSum
open SeparableLogisticLightWindow SeparableLogisticLightEpoch

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {x : ι→E} {g : ℝ}

structure Frame (z : Rows x g) (B θ τ lam m₀ C : ℝ) : Prop where
  warm : ∀ t i,θ≤weight x B t i → z.score B t i≤τ
  margin : 0≤g
  heat : (Fintype.card ι:ℝ)*θ≤lam
  cool : 0≤θ
  base : 0<m₀
  unit : m₀≤1
  level : 0≤τ
  calm : τ≤m₀
  mild : lam≤m₀
  small : ∀ p q,p≠q → 8*(τ+5*lam)≤gap z p q*m₀
  wide : ∀ p q,p≠q → 1≤C*gap z p q
  big : 1≤C

structure Calm (z : Rows x g) (B θ m₀ C : ℝ) (A : Finset ι) (a b : ℕ) : Prop where
  pos : ∀ t,a≤t → t≤b → ∀ i,0≤z.score B t i
  conf : ∀ t,a≤t → t<b → ∀ i∉A,weight x B t i<θ
  floor : ∀ t,a≤t → t<b → 4*m₀≤z.used B (t+1)-z.used B t
  ghost : 2*C*spill z A B a b≤m₀

variable {z : Rows x g} {B θ τ lam m₀ C : ℝ} {A : Finset ι} {a b : ℕ}

lemma Calm.part (K : Calm z B θ m₀ C A a b) (hg : 0≤g) (C0 : 0≤C) {a' b' : ℕ} (lo : a≤a')
    (hi : b'≤b) : Calm z B θ m₀ C A a' b' := by
  refine ⟨fun t l h => K.pos t (by omega) (by omega),fun t l h => K.conf t (by omega) (by omega),
    fun t l h => K.floor t (by omega) (by omega),?_⟩
  have e1 := spill_add z A B a a' b'
  have e2 := spill_add z A B a b' b
  have n1 := spill_nonneg z hg A B lo
  have n2 := spill_nonneg z hg A B hi
  nlinarith only [e1,e2,n1,n2,K.ghost,C0,mul_nonneg C0 n1,mul_nonneg C0 n2]

omit [DecidableEq ι] in
lemma Frame.noise (F : Frame z B θ τ lam m₀ C) : 0≤lam :=
  (mul_nonneg (Nat.cast_nonneg _) F.cool).trans F.heat

omit [DecidableEq ι] in
lemma Frame.open_ (F : Frame z B θ τ lam m₀ C) {p q : ι} (pq : p≠q) : 0<gap z p q := by
  have h := F.wide p q pq
  by_contra! no
  nlinarith only [h,no,F.big]

lemma Frame.run (F : Frame z B θ τ lam m₀ C) (K : Calm z B θ m₀ C A a b) {p q r : ι} {f : ℕ}
    (pq : p≠q) (mem : ∀ i∈A,i=p ∨ i=q ∨ i=r) (fb : f≤b)
    (idle : ∀ t,a≤t → t<f → weight x B t r<θ) : Run z B θ τ lam m₀ p q a f := by
  have quiet : ∀ t,a≤t → t<f → leak z p q B t (t+1)≤lam := by
    intro t lo hi
    dsimp only [leak]
    have each : ∀ k∈(Finset.univ.erase p).erase q,mass z B t (t+1) k≤θ := by
      intro k hk
      obtain ⟨kq,hk⟩ := Finset.mem_erase.mp hk
      obtain ⟨kp,_⟩ := Finset.mem_erase.mp hk
      apply cold_mass
      by_cases kA : k∈A
      · rcases mem k kA with h|h|h
        · exact absurd h kp
        · exact absurd h kq
        · rw [h];exact idle t lo hi
      · exact K.conf t lo (by omega) k kA
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ F.cool) F.heat
    exact_mod_cast Finset.card_le_univ _
  have one : (1:ℝ)≤Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨p⟩
  refine ⟨fun t lo hi => ⟨K.pos t lo (by omega) p,K.pos t lo (by omega) q⟩,quiet,?_,F.warm,pq,F.margin,
    ?_,F.base,F.level,F.noise,F.open_ pq,F.small p q pq⟩
  · intro t lo hi
    have u := step_used z p q pq B t
    linarith only [u,K.floor t lo (by omega),quiet t lo hi,F.mild,F.base]
  · nlinarith only [one,F.cool,F.heat]

omit [DecidableEq ι] in
lemma step_le (z : Rows x g) (B : ℝ) (t : ℕ) (i : ι) : mass z B t (t+1) i≤1 := by
  rw [step_mass]
  have w0 : 0≤weight x B t i := Real.sigmoid_nonneg _
  have w1 : weight x B t i≤1 := Real.sigmoid_le_one _
  exact (mul_le_of_le_one_right w0 (z.len i).2).trans w1

lemma pot_nonneg (d : Dual z A C) (K : Calm z B θ m₀ C A a b) {t : ℕ} (lo : a≤t) (hi : t≤b) :
    0≤d.pot B t :=
  Finset.sum_nonneg fun i _ => mul_nonneg (d.nonneg i) (K.pos t lo hi i)

lemma Frame.epoch (F : Frame z B θ τ lam m₀ C) (K : Calm z B θ m₀ C A a b) (d : Dual z A C)
    (three : A.card=3) {f : ℕ} (af : a≤f) (fb : f<b)
    (full : ∀ i∈A,∃ u,a≤u ∧ u≤f ∧ θ≤weight x B u i)
    (least : ∀ t,a≤t → t<f → ∃ i∈A,∀ u,a≤u → u≤t → weight x B u i<θ) :
    ((f+1-a:ℕ):ℝ)≤2*(48*C)*(4+20*Real.log (1/m₀))*
      Real.log ((d.pot B (f+1)+m₀+C*spill z A B a (f+1))/(d.pot B a+m₀)) := by
  have hg := F.margin
  have Cp : 0<C := by linarith only [F.big]
  have lg : 0≤Real.log (1/m₀) := Real.log_nonneg (by rw [le_div_iff₀ F.base];linarith only [F.unit])
  have ψp : 0<d.pot B a+m₀ := by linarith only [pot_nonneg d K le_rfl (by omega),F.base]
  have ψ0 := ψp.le
  have touch : ∀ i∈A,∃ u,a≤u ∧ u≤f ∧ z.score B u i≤τ := fun i hi => by
    obtain ⟨u,p,q,h⟩ := full i hi
    exact ⟨u,p,q,F.warm u i h⟩
  have sp : spill z A B a (f+1)≤m₀ := by
    have e := spill_add z A B a (f+1) b
    have n := spill_nonneg z hg A B (show f+1≤b by omega)
    have n' := spill_nonneg z hg A B (show a≤f+1 by omega)
    nlinarith only [e,n,n',K.ghost,F.big,mul_nonneg Cp.le n,mul_le_mul_of_nonneg_right F.big n']
  have wk := weak d hg F.big af touch (by linarith only [K.floor f af fb,F.base]) F.level F.calm sp
  have L1 : 1≤4+20*Real.log (1/m₀) := by linarith only [lg]
  have quarter (M : ℝ) (hM : M≤3) : (d.pot B a+m₀)*(1+M/(48*C))≤
      d.pot B (f+1)+m₀+C*spill z A B a (f+1) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ψ0) wk
    have : M/(48*C)≤1/(4*C) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hM,Cp]
    linarith only [this]
  by_cases short : f<a+3
  · have len : ((f+1-a:ℕ):ℝ)≤3 := by exact_mod_cast (by omega : f+1-a≤3)
    apply SeparableLogisticCeilingCount.epoch ψp (Nat.cast_nonneg _) (N:=3) (by norm_num)
      (by linarith only [F.big]) L1 (quarter _ (min_le_right _ _))
    nlinarith only [len,L1]
  obtain ⟨k,rfl⟩ : ∃ k,f=a+k+3 := ⟨f-a-3,by omega⟩
  have cast : ((a+k+3+1-a:ℕ):ℝ)=(k:ℝ)+4 := by
    rw [show a+k+3+1-a=k+4 by omega];push_cast;ring
  rw [cast]
  have k0 : (0:ℝ)≤k := Nat.cast_nonneg k
  obtain ⟨r,rA,idle⟩ := least (a+k+2) (by omega) (by omega)
  have two : (A.erase r).card=2 := by rw [Finset.card_erase_of_mem rA,three]
  obtain ⟨p,q,pq,eq⟩ := Finset.card_eq_two.mp two
  have mem : ∀ i∈A,i=p ∨ i=q ∨ i=r := by
    intro i hi
    by_cases ir : i=r
    · exact Or.inr (Or.inr ir)
    · have : i∈A.erase r := Finset.mem_erase.mpr ⟨ir,hi⟩
      rw [eq] at this
      rcases Finset.mem_insert.mp this with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
  have pm : p∈A.erase r := by rw [eq];exact Finset.mem_insert_self _ _
  have qm : q∈A.erase r := by rw [eq];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have pA := Finset.mem_of_mem_erase pm
  have qA := Finset.mem_of_mem_erase qm
  have R : Run z B θ τ lam m₀ p q a (a+k+3) := F.run K pq mem fb.le
    fun t lo hi => idle t lo (by omega)
  have rest : ∀ i∈A,i≠p → i≠q → z.score B (a+k+3) i≤τ := by
    intro i hi ip iq
    rcases mem i hi with h|h|h
    · exact absurd h ip
    · exact absurd h iq
    · obtain ⟨u,lo,up,hot⟩ := full i hi
      rw [h] at hot
      have : u=a+k+3 := by
        by_contra ne
        exact absurd hot (not_le.mpr (idle u lo (by omega)))
      rw [← this];exact F.warm u i (h ▸ hot)
  have capk := Run.cap R (k:=k) (top:=2) rfl
    (by linarith only [step_le z B (a+k+1) p,step_le z B (a+k+1) q])
  rw [show (2:ℝ)/(2*m₀)=1/m₀ by field_simp] at capk
  have δp := F.open_ (z:=z) pq
  have wd := F.wide p q pq
  by_cases δ : gap z p q≤2/5
  · have spf : spill z A B a (a+k+3)≤m₀ := by
      have e := spill_add z A B a (a+k+3) (a+k+3+1)
      have n := spill_nonneg z hg A B (show a+k+3≤a+k+3+1 by omega)
      linarith only [e,n,sp]
    have st := strong R d F.big rfl δ pA qA rest spf
    have clk := d.clock hg B (show a+k+3≤a+k+3+1 by omega)
    have ins := inside_nonneg z hg A B (show a+k+3≤a+k+3+1 by omega)
    have e := spill_add z A B a (a+k+3) (a+k+3+1)
    set N := 2/(5*gap z p q) with hN
    have N1 : 1≤N := by rw [hN,le_div_iff₀ (by positivity)];linarith only [δ]
    have dbl : min ((k:ℝ)+4) N≤2*min ((k:ℝ)+3) N := by
      rcases le_total ((k:ℝ)+3) N with h|h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by linarith only [k0])
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (by linarith only [N1])
    have gain : (d.pot B a+m₀)*(1+min ((k:ℝ)+4) N/(48*C))≤
        d.pot B (a+k+3+1)+m₀+C*spill z A B a (a+k+3+1) := by
      have h1 : min ((k:ℝ)+4) N/(48*C)≤min ((k:ℝ)+3) N/(24*C) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [dbl,Cp,mul_le_mul_of_nonneg_right dbl Cp.le]
      have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1 1) ψ0
      nlinarith only [h2,st,clk,ins,e,Cp]
    apply SeparableLogisticCeilingCount.epoch ψp (by positivity) (N:=N) (by linarith only [N1]) ?_ L1 gain
    · have kb : (k:ℝ)≤8*Real.log (1/m₀)/gap z p q := by
        rw [le_div_iff₀ δp];linarith only [capk]
      have e20 : 8*Real.log (1/m₀)/gap z p q=20*N*Real.log (1/m₀) := by
        rw [hN];field_simp;ring
      nlinarith only [kb,e20,N1,lg]
    · rw [hN,div_le_iff₀ (by positivity)]
      nlinarith only [wd,Cp,δp]
  · have δ' := lt_of_not_ge δ
    apply SeparableLogisticCeilingCount.epoch ψp (by positivity) (N:=1) (by norm_num)
      (by linarith only [F.big]) L1
      (quarter _ ((min_le_right _ _).trans (by norm_num)))
    have kb : (k:ℝ)≤8*Real.log (1/m₀)/gap z p q := by
      rw [le_div_iff₀ δp];linarith only [capk]
    have : 8*Real.log (1/m₀)/gap z p q≤20*Real.log (1/m₀) := by
      rw [div_le_iff₀ δp];nlinarith only [δ',lg]
    linarith only [kb,this]

omit [Fintype ι] in
lemma split3 (three : A.card=3) {r : ι} (rA : r∈A) :
    ∃ p q,p≠q ∧ ∀ i∈A,i=p ∨ i=q ∨ i=r := by
  have two : (A.erase r).card=2 := by rw [Finset.card_erase_of_mem rA,three]
  obtain ⟨p,q,pq,eq⟩ := Finset.card_eq_two.mp two
  refine ⟨p,q,pq,fun i hi => ?_⟩
  by_cases ir : i=r
  · exact Or.inr (Or.inr ir)
  · have : i∈A.erase r := Finset.mem_erase.mpr ⟨ir,hi⟩
    rw [eq] at this
    rcases Finset.mem_insert.mp this with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))

lemma Frame.tail (F : Frame z B θ τ lam m₀ C) (K : Calm z B θ m₀ C A a b) (three : A.card=3)
    {n : ℕ} (hb : b=a+n)
    (none : ∀ f,a≤f → f<b → ¬∀ i∈A,∃ u,a≤u ∧ u≤f ∧ θ≤weight x B u i) :
    (n:ℝ)≤4+8*C*Real.log (1/m₀) := by
  have Cp : 0<C := by linarith only [F.big]
  have lg : 0≤Real.log (1/m₀) := Real.log_nonneg (by rw [le_div_iff₀ F.base];linarith only [F.unit])
  by_cases short : n≤3
  · have : (n:ℝ)≤3 := by exact_mod_cast short
    nlinarith only [this,mul_nonneg Cp.le lg]
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  have no := none (a+k+2) (by omega) (by omega)
  push Not at no
  obtain ⟨r,rA,idle⟩ := no
  obtain ⟨p,q,pq,mem⟩ := split3 three rA
  have R : Run z B θ τ lam m₀ p q a b := F.run K pq mem le_rfl fun t lo hi => by
    by_contra! hot
    exact absurd hot (not_le.mpr (idle t lo (by omega)))
  have capk := Run.cap R (k:=k) (top:=2) (by omega)
    (by linarith only [step_le z B (a+k+1) p,step_le z B (a+k+1) q])
  rw [show (2:ℝ)/(2*m₀)=1/m₀ by field_simp] at capk
  have δp := F.open_ (z:=z) pq
  have wd := F.wide p q pq
  have kb : (k:ℝ)≤8*C*Real.log (1/m₀) := by
    have k0 : (0:ℝ)≤k := Nat.cast_nonneg k
    nlinarith only [mul_le_mul_of_nonneg_left capk Cp.le,mul_nonneg (sub_nonneg.mpr wd) k0]
  push_cast
  linarith only [kb]

lemma Frame.window (F : Frame z B θ τ lam m₀ C) (d : Dual z A C) (three : A.card=3) :
    ∀ (n a b : ℕ),b=a+n → Calm z B θ m₀ C A a b →
      (n:ℝ)≤2*(48*C)*(4+20*Real.log (1/m₀))*
        (Real.log ((d.pot B b+m₀)/(d.pot B a+m₀))+2*C*spill z A B a b/m₀)+
          (4+8*C*Real.log (1/m₀)) := by
  have hg := F.margin
  have Cp : 0<C := by linarith only [F.big]
  have lg : 0≤Real.log (1/m₀) := Real.log_nonneg (by rw [le_div_iff₀ F.base];linarith only [F.unit])
  have Kc0 : 0≤2*(48*C)*(4+20*Real.log (1/m₀)) := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hb K
    have Ga : 0<d.pot B a+m₀ := by linarith only [pot_nonneg d K le_rfl (by omega),F.base]
    have Gb : 0<d.pot B b+m₀ := by linarith only [pot_nonneg d K (by omega) le_rfl,F.base]
    by_cases ex : ∃ f,a≤f ∧ f<b ∧ ∀ i∈A,∃ u,a≤u ∧ u≤f ∧ θ≤weight x B u i
    · classical
      let f := Nat.find ex
      obtain ⟨af,fb,full⟩ : a≤f ∧ f<b ∧ ∀ i∈A,∃ u,a≤u ∧ u≤f ∧ θ≤weight x B u i := Nat.find_spec ex
      have least : ∀ t,a≤t → t<f → ∃ i∈A,∀ u,a≤u → u≤t → weight x B u i<θ := by
        intro t lo hi
        have no := Nat.find_min ex hi
        push Not at no
        obtain ⟨i,iA,h⟩ := no lo (by omega)
        exact ⟨i,iA,h⟩
      have ep := F.epoch K d three af fb full least
      have K' := K.part hg Cp.le (show a≤f+1 by omega) le_rfl
      have later := ih (b-(f+1)) (by omega) (f+1) b (by omega) K'
      have Gf : 0<d.pot B (f+1)+m₀ := by
        linarith only [pot_nonneg d K (show a≤f+1 by omega) (by omega),F.base]
      have s0 := spill_nonneg z hg A B (show a≤f+1 by omega)
      have sa := spill_add z A B a (f+1) b
      have step : Real.log ((d.pot B (f+1)+m₀+C*spill z A B a (f+1))/(d.pot B a+m₀))≤
          Real.log ((d.pot B (f+1)+m₀)/(d.pot B a+m₀))+2*C*spill z A B a (f+1)/m₀ := by
        have cs : 0≤C*spill z A B a (f+1) := mul_nonneg Cp.le s0
        rw [Real.log_div (by linarith only [Gf,cs]) Ga.ne',Real.log_div Gf.ne' Ga.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos (show 0<d.pot B (f+1)+m₀+C*spill z A B a (f+1) by
          linarith only [Gf,cs]) Gf)
        rw [Real.log_div (by linarith only [Gf,cs]) Gf.ne'] at h
        have frac : (d.pot B (f+1)+m₀+C*spill z A B a (f+1))/(d.pot B (f+1)+m₀)-1≤
            2*C*spill z A B a (f+1)/m₀ := by
          rw [div_sub_one Gf.ne',div_le_div_iff₀ Gf F.base]
          have pn := pot_nonneg d K (show a≤f+1 by omega) (by omega)
          nlinarith only [cs,pn,F.base,mul_nonneg cs pn,mul_nonneg cs F.base.le]
        linarith only [h,frac]
      have glue : Real.log ((d.pot B (f+1)+m₀)/(d.pot B a+m₀))+
          Real.log ((d.pot B b+m₀)/(d.pot B (f+1)+m₀))=Real.log ((d.pot B b+m₀)/(d.pot B a+m₀)) := by
        rw [Real.log_div Gf.ne' Ga.ne',Real.log_div Gb.ne' Gf.ne',Real.log_div Gb.ne' Ga.ne'];ring
      have cast : (n:ℝ)=((f+1-a:ℕ):ℝ)+((b-(f+1):ℕ):ℝ) := by
        rw [← Nat.cast_add];congr 1;omega
      have e1 := ep.trans (mul_le_mul_of_nonneg_left step Kc0)
      have div : 2*C*spill z A B a (f+1)/m₀+2*C*spill z A B (f+1) b/m₀=2*C*spill z A B a b/m₀ := by
        rw [← sa];ring
      rw [cast,← glue,← div]
      linarith only [e1,later]
    · have none : ∀ f,a≤f → f<b → ¬∀ i∈A,∃ u,a≤u ∧ u≤f ∧ θ≤weight x B u i :=
        fun f lo hi h => ex ⟨f,lo,hi,h⟩
      have tl := F.tail K three hb none
      have clk := d.clock hg B (show a≤b by omega)
      have ins := inside_nonneg z hg A B (show a≤b by omega)
      have s0 := spill_nonneg z hg A B (show a≤b by omega)
      have T0 : 0≤Real.log ((d.pot B b+m₀)/(d.pot B a+m₀))+2*C*spill z A B a b/m₀ := by
        set X := C*spill z A B a b/m₀ with hX
        have X0 : 0≤X := div_nonneg (mul_nonneg Cp.le s0) F.base.le
        have Xh : X≤1/2 := by
          rw [hX,div_le_iff₀ F.base];linarith only [K.ghost]
        have ratio : 1-X≤(d.pot B b+m₀)/(d.pot B a+m₀) := by
          rw [le_div_iff₀ Ga]
          have pa := pot_nonneg d K le_rfl (show a≤b by omega)
          have xm : X*m₀=C*spill z A B a b := by rw [hX,div_mul_cancel₀ _ F.base.ne']
          nlinarith only [clk,ins,xm,X0,pa,mul_nonneg X0 pa]
        have l1 := Real.log_le_log (by linarith only [Xh]) ratio
        have l2 := Real.one_sub_inv_le_log_of_pos (show 0<1-X by linarith only [Xh])
        have inv : (1-X)⁻¹≤1+2*X := by
          rw [inv_le_iff_one_le_mul₀ (by linarith only [Xh])]
          nlinarith only [X0,Xh]
        have e : 2*C*spill z A B a b/m₀=2*X := by rw [hX];ring
        rw [e]
        linarith only [l1,l2,inv]
      nlinarith only [tl,mul_nonneg Kc0 T0]

end LongTails.Proofs.SeparableLogisticThreeWindow

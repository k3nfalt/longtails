import LongTails.Proofs.SeparableLogisticIsotonic.TerminalDose

namespace LogisticRenewal.PilotLedger
noncomputable section

def pushMass (a H h x : ℝ):ℝ := x*(2*a-h)/(2*a-H)

lemma pushMass_nonneg {a H h x:ℝ} (denom:0<2*a-H) (under:h≤H) (pos:0≤x):
    0≤pushMass a H h x:=div_nonneg (mul_nonneg pos (by linarith only [denom,under])) denom.le

lemma pushMass_large {a H h x:ℝ} (denom:0<2*a-H) (under:h≤H) (pos:0≤x):
    x≤pushMass a H h x:=by
  apply (le_div_iff₀ denom).mpr
  nlinarith only [mul_nonneg pos (sub_nonneg.mpr under)]

lemma pushMass_cheap {a H h g x y:ℝ} (denom:0<2*a-H) (cap:h≤H) (order:g≤h)
    (nonneg:0≤x) (paid:x≤y):pushMass a H h x≤pushMass a H g y:=by
  apply (div_le_div_iff_of_pos_right denom).mpr
  have positive:0≤2*a-g:=by linarith only [denom,cap,order]
  nlinarith only [mul_nonneg nonneg (sub_nonneg.mpr order),mul_nonneg (sub_nonneg.mpr paid) positive]

lemma signed_transfer {n:ℕ} {a H b y:ℝ} (h x:ℕ→ℝ)
    (denom:0<2*a-H) (balance:(2*a-H)*y=
      (∑i∈Finset.range n,(H-h i)*x i)+H*b):
    (∑i∈Finset.range n,x i)+b+y =
      (∑i∈Finset.range n,pushMass a H (h i) (x i)) + 2*a*b/(2*a-H):=by
  apply (mul_left_inj' denom.ne').mp
  conv_rhs => rw [add_mul,Finset.sum_mul,div_mul_cancel₀ _ denom.ne']
  have term: (∑i∈Finset.range n,pushMass a H (h i) (x i)*(2*a-H))=
      ∑i∈Finset.range n,x i*(2*a-h i):=by
    apply Finset.sum_congr rfl;intro i _
    exact div_mul_cancel₀ _ denom.ne'
  rw [term]
  have e1:(∑i∈Finset.range n,(H-h i)*x i)=H*(∑i∈Finset.range n,x i)-(∑i∈Finset.range n,h i*x i):=by
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  have e2:(∑i∈Finset.range n,x i*(2*a-h i))=(2*a)*(∑i∈Finset.range n,x i)-(∑i∈Finset.range n,h i*x i):=by
    simp only [mul_comm (x _) _,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [e2];rw [e1] at balance
  nlinarith only [balance]
end
end LogisticRenewal.PilotLedger

namespace LogisticRenewal.PilotLedger
lemma migration_square {n:ℕ} (m h:ℕ→ℝ) {a H:ℝ}
    (ap:0<a) (_hp:0<H) (ha:H≤a) (mp:∀i<n,0≤m i)
    (hn:∀i<n,0≤h i) (bound:∀i<n,h i≤H)
    (pooled:((∑i∈Finset.range n,m i)+a)*H=(∑i∈Finset.range n,m i*h i)+a^2):
    (∑i∈Finset.range n,m i*((2*a-h i)/(2*a-H))^2)+a*(H/(2*a-H))^2≤
      (∑i∈Finset.range n,m i)+a:=by
  have den:0<2*a-H:=by linarith only [ha,ap]
  have id:(∑i∈Finset.range n,m i*(2*a-h i)^2)=
      4*a^2*(∑i∈Finset.range n,m i)-4*a*(∑i∈Finset.range n,m i*h i)+
      (∑i∈Finset.range n,m i*(h i)^2):=by
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
  have convex:(∑i∈Finset.range n,m i*(h i)^2)≤(∑i∈Finset.range n,m i)*H^2:=by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum;intro i hi
    obtain j:=Finset.mem_range.mp hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn i j) (bound i j) 2) (mp i j)
  simp only [div_pow,←mul_div_assoc,←Finset.sum_div,←add_div]
  apply (div_le_iff₀ (sq_pos_of_pos den)).mpr
  rw [id]
  nlinarith only [convex,congrArg ((4*a)*·) pooled]

lemma single_migration {n:ℕ} (m h:ℕ→ℝ) {a H:ℝ} (ap:0<a) (hp:0<H) (ha:H≤a)
    (mp:∀i<n,0≤m i) (hn:∀i<n,0≤h i) (bound:∀i<n,h i≤H)
    (pooled:((∑i∈Finset.range n,m i)+a)*H=(∑i∈Finset.range n,m i*h i)+a^2)
    {j:ℕ} (inRange:j<n) :
    m j*((2*a-h j)/(2*a-H))^2 ≤ (∑i∈Finset.range n,m i)+a:=by
  have whole:=migration_square m h ap hp ha mp hn bound pooled
  have point:=Finset.single_le_sum (f:=fun i=>m i*((2*a-h i)/(2*a-H))^2)
    (fun i mem=>mul_nonneg (mp i (Finset.mem_range.mp mem)) (sq_nonneg _)) (Finset.mem_range.mpr inRange)
  linarith only [whole,point,mul_nonneg ap.le (sq_nonneg (H/(2*a-H)))]

lemma aggregate_migration {n:ℕ} (m h x:ℕ→ℝ) {a H:ℝ} (ap:0<a) (hp:0<H) (ha:H≤a)
    (mp:∀i<n,0<m i) (hn:∀i<n,0≤h i) (bound:∀i<n,h i≤H)
    (pooled:((∑i∈Finset.range n,m i)+a)*H=(∑i∈Finset.range n,m i*h i)+a^2):
    (∑i∈Finset.range n,pushMass a H (h i) (x i))^2≤
      ((∑i∈Finset.range n,m i)+a)*(∑i∈Finset.range n,(x i)^2/m i):=by
  let s:=Finset.range n
  let f i:=(2*a-h i)/(2*a-H)
  let v i:=Real.sqrt (m i)*f i
  let u i:=x i/Real.sqrt (m i)
  have prod i (ip:i∈s):v i*u i=pushMass a H (h i) (x i):=by
    have p:=Real.sqrt_pos.mpr (mp i (Finset.mem_range.mp ip))
    dsimp [v,u,f,pushMass];field_simp
  have vs i (ip:i∈s):(v i)^2=m i*(f i)^2:=by
    simp [v,mul_pow,Real.sq_sqrt (mp i (Finset.mem_range.mp ip)).le]
  have us i (ip:i∈s):(u i)^2=(x i)^2/m i:=by
    simp [u,div_pow,Real.sq_sqrt (mp i (Finset.mem_range.mp ip)).le]
  have cs:=Finset.sum_mul_sq_le_sq_mul_sq s v u
  rw [Finset.sum_congr rfl prod,Finset.sum_congr rfl vs,Finset.sum_congr rfl us] at cs
  apply cs.trans
  have whole:=migration_square m h ap hp ha (fun i j=>(mp i j).le) hn bound pooled
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun i ip=>div_nonneg (sq_nonneg _) (mp i (Finset.mem_range.mp ip)).le))
  dsimp [s,f]
  linarith only [whole,mul_nonneg ap.le (sq_nonneg (H/(2*a-H)))]
end LogisticRenewal.PilotLedger

namespace LogisticRenewal.PilotLedger
noncomputable section

structure StartupCell where
  mass : ℝ
  height : ℝ
  bias : ℝ

namespace StartupCell

def rent (v : StartupCell) := v.mass / v.height
def charge (v : StartupCell) := v.bias / v.height
def good (rate : ℝ) (v : StartupCell) :=
  0 < v.mass ∧ 0 < v.height ∧ 0 ≤ v.bias ∧ v.bias ≤ rate * v.mass

lemma cost {rate : ℝ} {v : StartupCell} (h : good rate v) :
    v.charge ≤ rate * v.rent := by
  simp only [charge,rent,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h.2.2.2 h.2.1.le

end StartupCell

def startupPrice (V : List StartupCell) := (V.map StartupCell.rent).sum
def startupCost (V : List StartupCell) := (V.map StartupCell.charge).sum

lemma startup_sum {rate : ℝ} {V : List StartupCell} (g : ∀ v ∈ V, v.good rate) :
    startupCost V ≤ rate * startupPrice V := by
  induction V with
  | nil => simp [startupCost,startupPrice]
  | cons v V ih =>
    have tail := ih (fun x hx => g x (List.mem_cons_of_mem _ hx))
    have hd := StartupCell.cost (g v (List.mem_cons_self ..))
    simpa [startupCost,startupPrice,mul_add] using add_le_add hd tail

def factor (a H h : ℝ) := (2*a-h)/(2*a-H)

lemma startup_factor {a H h : ℝ} (aH : H ≤ a) (hH : h ≤ H)
    (hp : 0 < h) : 0 ≤ factor a H h ∧ factor a H h * h ≤ H := by
  have den : 0 < 2*a-H := by linarith
  constructor
  · exact div_nonneg (by linarith) den.le
  · rw [factor,div_mul_eq_mul_div,div_le_iff₀ den]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ 2*a-H-h by linarith)]

lemma startup_charge_fuse {v : StartupCell} {a H : ℝ} (pos : 0 < v.height)
    (nn : 0 ≤ v.bias) (hH : v.height ≤ H) (Ha : H ≤ a) :
    factor a H v.height * v.bias / H ≤ v.charge := by
  have Hpos := pos.trans_le hH
  rw [StartupCell.charge,div_le_div_iff₀ Hpos pos]
  nlinarith only [mul_le_mul_of_nonneg_right (startup_factor Ha hH pos).2 nn]

def massAfter (V : List StartupCell) (a H : ℝ) :=
  (V.map (fun v => factor a H v.height * v.mass)).sum
def cashAfter (V : List StartupCell) (a H : ℝ) :=
  (V.map (fun v => factor a H v.height * v.bias)).sum

lemma startup_fuse {rate H a : ℝ} {V : List StartupCell} (good : ∀ v ∈ V, v.good rate)
    (_hp : 0 < H) (aH : H ≤ a) (hH : ∀ v ∈ V, v.height ≤ H) :
    0 ≤ cashAfter V a H ∧ cashAfter V a H ≤ rate * massAfter V a H ∧
      cashAfter V a H / H ≤ startupCost V := by
  induction V with
  | nil => simp [cashAfter,massAfter,startupCost]
  | cons v V ih =>
    obtain ⟨_,vp,nn,cap⟩ := good v (List.mem_cons_self ..)
    have h := hH v (List.mem_cons_self ..)
    have f := (startup_factor aH h vp).1
    obtain ⟨tn,tm,tc⟩ := ih (fun x hx => good _ (List.mem_cons_of_mem _ hx))
      (fun x hx => hH _ (List.mem_cons_of_mem _ hx))
    have cm := mul_le_mul_of_nonneg_left cap f
    have cc := startup_charge_fuse vp nn h aH
    change 0 ≤ factor a H v.height*v.bias + cashAfter V a H ∧
      factor a H v.height*v.bias + cashAfter V a H ≤
        rate*(factor a H v.height*v.mass + massAfter V a H) ∧
      (factor a H v.height*v.bias + cashAfter V a H)/H ≤ v.charge+startupCost V
    exact ⟨add_nonneg (mul_nonneg f nn) tn,by linarith only [cm,tm],
      by rw [add_div]; exact add_le_add cc tc⟩

inductive StartupStep (rate q r : ℝ) : List StartupCell → List StartupCell → Prop
  | issued {V v} (good : v.good rate) (cheap : startupPrice V ≤ q*rate)
      (priced : v.rent ≤ r) : StartupStep rate q r V (v :: V)
  | clear {V v} (good : v.good rate) (free : v.bias = 0) :
      StartupStep rate q r V (v :: V)
  | fuse {V tail : List StartupCell} {v : StartupCell} {a : ℝ}
      (pos : 0 < v.mass) (height : 0 < v.height) (ap : v.height ≤ a)
      (under : ∀ u ∈ V, u.height ≤ v.height)
      (absorbs : massAfter V a v.height ≤ v.mass)
      (cash : v.bias = cashAfter V a v.height) :
      StartupStep rate q r (V ++ tail) (v :: tail)

def startupInv (rate q r : ℝ) (V : List StartupCell) :=
  (∀ v ∈ V, v.good rate) ∧ startupCost V ≤ rate*(q*rate+r)

lemma startup_step {rate q r : ℝ} (nn : 0 ≤ rate) {V W : List StartupCell}
    (move : StartupStep rate q r V W) (ok : startupInv rate q r V) :
    startupInv rate q r W := by
  obtain ⟨good,bound⟩ := ok
  cases move with
  | @issued V w hg cheap priced =>
    constructor
    · simpa only [List.mem_cons,forall_eq_or_imp] using And.intro hg good
    · have a := (startup_sum good).trans (mul_le_mul_of_nonneg_left cheap nn)
      have b := (StartupCell.cost hg).trans (mul_le_mul_of_nonneg_left priced nn)
      change w.charge + startupCost V ≤ _
      linarith only [a,b]
  | clear hg free =>
    constructor
    · simpa only [List.mem_cons,forall_eq_or_imp] using And.intro hg good
    · simpa [startupCost,StartupCell.charge,free] using bound
  | @fuse front tail v a pos hp ap under absorbs cash =>
    have cf x (hx : x ∈ front) := good x (List.mem_append_left tail hx)
    have ct x (hx : x ∈ tail) := good x (List.mem_append_right front hx)
    obtain ⟨nc,cm,cc⟩ := startup_fuse cf hp ap under
    constructor
    · rw [List.forall_mem_cons]
      exact ⟨⟨pos,hp,cash ▸ nc,cash ▸ cm.trans
        (mul_le_mul_of_nonneg_left absorbs nn)⟩,ct⟩
    · have limiting : startupCost front + startupCost tail ≤ rate*(q*rate+r) := by
        simpa [startupCost,List.map_append] using bound
      change v.bias / v.height + startupCost tail ≤ _
      rw [cash]
      linarith only [cc,limiting]

lemma startup_history {rate q r : ℝ} (nn : 0 ≤ rate) (qp : 0 ≤ q) (rp : 0 ≤ r)
    {V : List StartupCell} (run : Relation.ReflTransGen (StartupStep rate q r) [] V) :
    startupCost V ≤ rate*(q*rate+r) := by
  have init : startupInv rate q r [] := by
    simp [startupInv,startupCost,mul_nonneg nn (add_nonneg (mul_nonneg qp nn) rp)]
  suffices startupInv rate q r V from this.2
  induction run with
  | refl => exact init
  | tail _ s ih => exact startup_step nn s ih

end
end LogisticRenewal.PilotLedger

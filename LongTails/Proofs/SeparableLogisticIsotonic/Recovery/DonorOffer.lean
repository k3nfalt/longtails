import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SavedResources
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.ReceiveOffer

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
noncomputable section

lemma riskScales {A S z q : ℝ} (big : 2^30≤A) (sp : 0<S) (zp : 0<z)
    (high : A^880≤q) (near : z≤A^32*S) (far : S≤A^330*z) :
    1048576*(S+z)^2≤q*z^2 ∧ 16777216*((S+z)/q)≤S := by
  have one : 1≤A := by linarith only [big]
  have ap := zero_lt_one.trans_le one
  have qp := (pow_pos ap 880).trans_le high
  have first (m : ℕ) (k : ℝ) (small : k≤A) (en : m+1≤880) : k*A^m≤q := by
    calc k*A^m≤A^(m+1) := by rw [pow_succ,mul_comm];exact mul_le_mul_of_nonneg_left small (pow_nonneg ap.le _)
         _ ≤ q := (pow_le_pow_right₀ one en).trans high
  have f : S+z≤2*A^330*z := by
    nlinarith only [far,mul_le_mul_of_nonneg_right (one_le_pow₀ one (n:=330)) zp.le]
  have g : S+z≤2*A^32*S := by
    nlinarith only [near,mul_le_mul_of_nonneg_right (one_le_pow₀ one (n:=32)) sp.le]
  constructor
  · have p := first 660 (2^22) (by linarith only [big]) (by decide)
    nlinarith only [pow_le_pow_left₀ (add_pos sp zp).le f 2,mul_le_mul_of_nonneg_right p (sq_nonneg z)]
  · rw [←mul_div_assoc,div_le_iff₀ qp]
    nlinarith only [g,mul_le_mul_of_nonneg_right (first 32 (2^25) (by linarith only [big]) (by decide)) sp.le]

lemma donorRamp {A S z q K P : ℝ} {J : ℕ} (big : 2^30≤A) (sp : 0<S) (zp : 1/2≤z)
    (high : A^880≤q) (near : z≤A^32*S) (far : S≤A^330*z)
    (kn : 1≤K) (qk : q≤K) (pn : 0≤P) (ps : P≤S/2)
    (total : S≤RawHardware.seed K*((2:ℝ)^(J+1)-1)) :
    ∃ (x : ℝ) (t : ℕ), 0<t ∧ t≤J+1 ∧ RawHardware.seed K/3 ≤ x ∧ x≤RawHardware.seed K ∧
      0 < MixedPilot.mass x t ∧ MixedPilot.mass x t≤S/32 ∧
      16*(S+z)*(P+MixedPilot.mass x t)≤q*(MixedPilot.mass x t)^2 ∧
      q*(MixedPilot.mass x t)^2≤16384*(S+z)*(P+MixedPilot.mass x t) := by
  have zpos : 0<z := by linarith only [zp]
  have ap : 0<A := by linarith only [big]
  have qp := (pow_pos ap 880).trans_le high
  have geometry := riskScales big sp zpos high near far
  let u := (S+z)/q
  let target := 64*(Real.sqrt (P*u)+u)
  have up : 0<u := div_pos (add_pos sp zpos) qp
  have eq : u*q=S+z := div_mul_cancel₀ _ qp.ne'
  have raw := snapshotDose sp pn (by linarith only [ps,sp]) up geometry.2
  change 0<target ∧ target≤S/32 ∧ 16*u*(P+target)≤target^2 ∧ target^2≤16384*u*(P+target) at raw
  have min := (RawHardware.funding (h:=0) kn qp qk zp sp.le).2
  change 1/(16*K)≤64*u at min
  have small : 1/(16*K)≤target := by dsimp only [target];linarith only [min,Real.sqrt_nonneg (P*u)]
  obtain ⟨x,t,tp,tu,xl,xu,l,_,_⟩ := RawHardware.fixedDyad kn small (by linarith only [raw.2.1,sp]:target≤S) total
  refine ⟨x,t,tp,tu,xl,xu,l ▸ raw.1,l ▸ raw.2.1,?_,?_⟩
  · rw [l,←eq];nlinarith only [mul_le_mul_of_nonneg_right raw.2.2.1 qp.le]
  · rw [l,←eq];nlinarith only [mul_le_mul_of_nonneg_right raw.2.2.2 qp.le]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
open PilotFrontier.Frozen (Pair actuals originals transfer)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma donorMass {s m : ℕ} {q h : ℝ} (data : AtLast a (fun i=>a i^2) s m q h)
    (r : Register) {k : ℕ} (early : k≤m) (short : roll a s k≤roll a s m/3)
    (amp : ∀i,1≤a i) (width : PilotFrontier.Frozen.corridor (r.sectionRows a pos s k)) :
    let keep := r.sectionRows a pos s k
    let S := roll a s m
    ordered (actuals keep) ∧ (∀X∈keep,1≤X.original.tree.height ∧ X.original.tree.height≤h) ∧
      0≤blockMass (actuals keep) ∧ blockMass (actuals keep)≤S/2 := by
  intro keep S
  have orig := r.originalSection (a:=a) (pos:=pos) s k
  have all := PilotFrontier.Frozen.streamSpan a pos s k
  have under := all.1.upper pos all.2 (fun j jl=>data.prior j (jl.trans early))
  have scales := PilotFrontier.Frozen.massBounds keep width
  rw [orig,all.1.totals.1] at scales
  have large := roll_pos a pos s data.nonempty
  change 0<S at large
  change roll a s k≤S/3 at short
  refine ⟨pairedOrder keep (orig ▸ all.2),?_,?_,?_⟩
  · intro X hx
    have mem : X.original∈PilotFrontier.Frozen.stream a pos s [] k := orig ▸ List.mem_map.mpr ⟨_,hx,rfl⟩
    exact ⟨streamFloor s k amp _ mem,under _ mem⟩
  · exact List.sum_nonneg (fun x hx=>by obtain ⟨B,_,rfl⟩:=List.mem_map.mp hx;exact B.mass_pos.le)
  · linarith only [scales.2,short,large]

lemma Page.donorHigh (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    {s m k : ℕ} {q h D d U A K : ℝ} {J : ℕ} (dom : f.domain=span s (m+1) q) (beg : f.beginning=s+m)
    (data : AtLast a (fun i=>a i^2) s m q h) (ready : Ready a pos C D f.domain)
    (dp : 2^40≤D) (budget : C+d+12≤U) (cap : PilotFrontier.Frozen.capped (r.rows L) d)
    (actual : funded (r.blocks L) U) (good : sound r L) (bal : p.Balance) (amp : ∀i,1≤a i)
    (big : 2^30≤A) (rich : A^880≤q) (mark : marked a A s m)
    (early : k≤m) (short : roll a s k≤roll a s m/3)
    (stored : SafePile (r.datePairs a pos (s+k)) d U)
    (originalCost : rent (PilotFrontier.Frozen.stream a pos 0 [] (s+k))≤C)
    (kn : 1≤K) (qk : q≤K) (room : roll a s m≤RawHardware.seed K*((2:ℝ)^(J+1)-1)) :
    let S := roll a s m
    let z := a (s+m)
    let b := demand S (2*z) h q
    let T := transfer (r.rows p.step.gone) p.height
    let debit := min S z/128
    let keep := r.sectionRows a pos s k
    ∃ (y x rad v : ℝ) (t : ℕ) (gift : Offer p parts r (b+y-debit) U),
      0<t ∧ t≤J+1 ∧ RawHardware.seed K/3≤x ∧ x≤RawHardware.seed K ∧
      0<MixedPilot.mass x t ∧ MixedPilot.mass x t≤S/32 ∧
      16*(S+z)≤q*MixedPilot.mass x t ∧ 3*z/4≤z+y ∧ z+y≤2*z ∧ 0<rad ∧ rad≤1 ∧
      gift.core.tree.word=word (actuals keep)++Motif.word (raw x) (fun _=>1) 0 t++[(v,rad)] ∧
      v=blockMass (r.blocks parts.localRows)+b+(z+y)-debit-blockMass (actuals keep)-MixedPilot.mass x t ∧
      (2*z-p.height)*y=T+p.height*b ∧ b+y-debit≤z ∧
      r.delta p.step.gone+(b+y-debit)=p.mixChange r+(2*z*b/(2*z-p.height)-debit) := by
  intro S z b T debit keep
  have start : f.domain.s=s := congrArg Span.s dom
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have price : f.domain.q=q := congrArg Span.q dom
  have last : f.domain.stop-1=s+m := by omega
  have src : Ready a pos C D (span s (m+1) q) := dom ▸ ready
  have frozen := src.range.prefix (show k<(span s (m+1) q).stop-(span s (m+1) q).s by dsimp [span];omega)
  have root : r.rows (parts.older++p.step.rest)=r.datePairs a pos s := parts.originalExt r |>.trans (congrArg (r.datePairs a pos) start)
  obtain ⟨sf,sw,cost⟩ := r.savedResources frozen stored originalCost budget
  dsimp only [span] at sf sw cost
  rw [←root] at sf cost
  obtain ⟨order,heights,nn,half⟩ := donorMass data r early short amp sw
  have sp : 0<S := roll_pos a pos s data.nonempty
  have zp : 0<z := pos _
  have az : 1/2≤z := by have g : 1≤z := amp _;linarith only [g]
  obtain ⟨bp,dq,dose,small⟩ := hardDose data src dp
  have qp : 0<q := by linarith only [dp,dq]
  obtain ⟨near,far⟩ := mark
  obtain ⟨x,t,tp,tu,xl,xu,mpart,slim,ramp,taper⟩ := donorRamp big sp az rich near far kn qk nn half room
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tp.ne'
  have xp : 0<x := (div_pos (RawHardware.width kn).1 (by norm_num : (0:ℝ)<3)).trans_le xl
  have x1 : x≤1 := (xu.trans (RawHardware.width kn).2.2).trans (by norm_num)
  have pool : originals (r.rows parts.localRows)=PilotFrontier.Frozen.stream a pos s [] m := by
    rw [r.original,parts.inner,start,beg,Nat.add_sub_cancel_left]
  obtain ⟨ml,_,bounds⟩ := localHard data pool amp src (show 0≤D by linarith only [dp])
  have funds := p.localFunds parts r good actual
  have allow := parts.allowance r ready cap budget
  rw [price] at allow
  have ⟨m0,h0,e0,sense⟩ := atSingle p (by omega)
  rw [last] at m0 h0 e0 sense
  have hz : p.height≤z := bal.slope.trans h0.le
  have hp : 0<p.height := p.step.head.block.height_pos
  have den : 0<2*z-p.height := by linarith only [hz,hp]
  let y := (T+p.height*b)/(2*z-p.height)
  have ys : (2*z-p.height)*y=T+p.height*b := by dsimp only [y];rw [mul_comm,div_mul_cancel₀ _ den.ne']
  have lim := p.weightRoom r bal (p.poppedWidth r good)
  dsimp only at lim
  rw [m0,h0] at lim
  change -(z*(z-p.height))/32≤T ∧ T≤z*(z-p.height)/4 at lim
  have dn : 0≤debit := div_nonneg (le_min sp.le zp.le) (by norm_num)
  have ds : debit≤S/64 := by dsimp only [debit];linarith only [min_le_left S z,sp]
  have da : debit≤z/64 := by dsimp only [debit];linarith only [min_le_right S z,zp]
  have bn := (reserve (show 2^20≤A by linarith only [big]) sp zp data.positive bp.le rich near far data.hard.le dose).1
  have satu : 1/(32*A^32)≤1 := (div_le_one (by positivity)).mpr (by
    have a1 : 1≤A := by linarith only [big]
    linarith only [one_le_pow₀ a1 (n:=32)])
  have bs : b≤S/32 := by
    have amt := (div_le_one (lt_min sp zp)).mp (bn.trans satu)
    change 512*b≤min S z at amt;linarith only [amt,min_le_left S z,bp]
  let U₀ := U-rent (r.blocks (parts.older++p.step.rest))
  have localPay : q≤U₀ := by dsimp only [U₀];linarith only [allow]
  obtain ⟨B,v,rad,vp,rp,ru,w,bm,be,fee⟩ := PilotFrontier.Frozen.replacement (r.rows parts.localRows) keep
    ml sp zp hp hz funds.width (fun X hx=>(bounds _ hx).2) qp data.hard.le (riskScales big sp zp rich near far).1
    bp.le bs small dose.base dn ds da (by simpa only [neg_mul] using lim.1) lim.2 ys order sf cost localPay (fun X hx=>(heights _ hx).2)
    half xp (fun X hx=>x1.trans (heights _ hx).1) slim ramp taper
  have pass : b+y-debit≤z := by
    apply le_of_mul_le_mul_left (a:=2*z-p.height) _ den
    nlinarith only [lim.2,ys,mul_le_mul_of_nonneg_right hz zp.le,mul_le_mul_of_nonneg_left small zp.le,
      mul_nonneg den.le dn,sq_nonneg z]
  obtain ⟨g,ge,trans⟩ := p.linearOffer parts r (U:=U) (z:=z) (y:=y) (b:=b) (debit:=debit) m0 e0 sense bal ys B bm be
    (by change B.tree.fee≤U₀ at fee;dsimp only [U₀] at fee;linarith only [fee])
  have wordM := congrArg firstMoment w
  have appendM (u v : List (ℝ×ℝ)) : firstMoment (u++v)=firstMoment u+firstMoment v := by simp [firstMoment]
  rw [(recipeTotals B.tree).1,appendM,appendM,(PilotFrontier.Frozen.wordMoments _).1,(dyadTotals x (j+1)).1] at wordM
  have ending : firstMoment [(v,rad)]=v := by simp [firstMoment]
  rw [ending] at wordM
  have landing : 16*(S+z)≤q*MixedPilot.mass x (j+1) := by
    apply le_of_mul_le_mul_right (a:=MixedPilot.mass x (j+1)) _ mpart
    nlinarith only [ramp,mul_nonneg (add_pos sp zp).le nn]
  have first : 3*z/4≤z+y := by
    apply le_of_mul_le_mul_left (a:=2*z-p.height) _ den
    nlinarith only [ys,lim.1,mul_le_mul_of_nonneg_left hz zp.le,mul_nonneg hp.le bp.le,sq_nonneg z]
  have final : z+y≤2*z := by
    apply le_of_mul_le_mul_left (a:=2*z-p.height) _ den
    nlinarith only [ys,lim.2,mul_le_mul_of_nonneg_left small hp.le,mul_le_mul_of_nonneg_left hz zp.le,sq_nonneg z]
  refine ⟨y,x,rad,v,j+1,g,tp,tu,xl,xu,mpart,slim,landing,first,final,rp,ru,(congrArg (fun Z : Block=>Z.tree.word) ge).trans w,?_,ys,pass,trans⟩
  change B.tree.mass=blockMass (r.blocks parts.localRows)+b+(z+y)-debit at bm
  linarith only [wordM,bm]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif
noncomputable section

lemma Layout.atomMember {a e : ℕ→ℝ} {v : Span} (T : Layout a e v) :
    ∀ f∈T.sites,f.kind=Kind.atom → f.domain∈T.terminalCells := by
  induction T with
  | leaf => intro f hf _;obtain rfl:=List.mem_singleton.mp hf;exact List.mem_singleton_self _
  | divide _ _ _ l r il ir =>
    intro f hf ty;rcases List.mem_append.mp hf with h|h
    · exact List.mem_append_left _ (il f h ty)
    · exact List.mem_append_right _ (ir f h ty)
  | quiet _ _ ih =>
    intro f hf ty;rcases List.mem_append.mp hf with h|h
    · exact ih f h ty
    · obtain rfl := List.mem_singleton.mp h;cases ty
  | risky _ _ _ ih =>
    intro f hf ty;rcases List.mem_append.mp hf with h|h
    · exact ih f h ty
    · obtain rfl := List.mem_singleton.mp h;cases ty

lemma snapBoundary {a top : ℕ→ℝ} {A : ℝ} {v : Span} {T : Layout a (fun i=>a i^2) v}
    {k ideal n : ℕ} {all : List Site} (x : Exact a (fun i=>a i^2) top A T)
    (snap : Snap a (fun i=>a i^2) T k ideal) (time : Timed 0 all n)
    (within : v.s<v.stop) (inc : ∀f∈T.sites,f∈all) : boundary all k := by
  have clock := (physicalCalendar x).1
  have before := snap.beforeEnd
  by_cases init : k=v.s
  · obtain ⟨f,h,low,_⟩ := clock.cover (Nat.lt_succ_self v.s) (by omega)
    have date := (clock.siteBounds.2 _ h).1
    have start : f.beginning=k := by omega
    rcases time.beginFence f (inc _ h) with z|⟨g,mem,eq⟩
    · exact Or.inl (start.symm.trans z)
    · exact Or.inr ⟨g,mem,eq.trans start⟩
  · have orig := snap.afterStart
    obtain ⟨f,h,low,hi⟩ := clock.cover (by omega : v.s<k) before
    refine Or.inr ⟨f,inc _ h,?_⟩
    by_contra neq
    have strict : k<f.domain.stop := by omega
    cases ty : f.kind with
    | atom =>
      have root := T.atomMember f h ty
      have eq : f.beginning=f.domain.s := by simp [Site.beginning,ty]
      exact snap.outside f.domain root ⟨eq ▸ low,strict⟩
    | step => simp only [Site.beginning,ty] at low;omega
    | coin => simp only [Site.beginning,ty] at low;omega

structure HonestCut (a : ℕ→ℝ) (all : List Site) (w : Entry) : Prop where
  left : w.s≤w.cut
  right : w.cut≤w.stop-1
  legal : boundary all w.cut
  short : roll a w.s (w.cut-w.s)≤w.S a/3

lemma exactCuts {a top : ℕ→ℝ} {A : ℝ} {v : Span} {T : Layout a (fun i=>a i^2) v}
    {all : List Site} {n : ℕ} (time : Timed 0 all n) (x : Exact a (fun i=>a i^2) top A T)
    (inc : ∀f∈T.sites,f∈all) : ∀w∈T.chronology,HonestCut a all w := by
  induction x with
  | single => simp [Layout.chronology]
  | low => simp [Layout.chronology]
  | split _ _ _ _ _ _ _ il ir =>
    intro w hw;rcases List.mem_append.mp hw with h|h
    · exact il (fun f hf=>inc _ (List.mem_append_left _ hf)) w h
    · exact ir (fun f hf=>inc _ (List.mem_append_right _ hf)) w h
  | quiet _ _ _ _ ih =>
    exact ih (fun f hf=>inc _ (List.mem_append_left _ hf))
  | @choice s m q h cut ideal data high mark T xt snap ih =>
    have sub (f : Site) (hf : f∈T.sites) := inc f (List.mem_append_left _ hf)
    intro w mem
    rcases List.mem_append.mp mem with prior|endp
    · exact ih sub w prior
    · obtain rfl := List.mem_singleton.mp endp
      have nt := data.nonempty
      have ok := snapBoundary xt snap time (by dsimp [span];omega) sub
      refine ⟨snap.afterStart,?_,ok,?_⟩
      · simpa only [span,Nat.add_succ_sub_one] using snap.beforeEnd
      · simpa only [Entry.S,span,Nat.add_succ_sub_one] using snap.short

end
end LogisticRenewal.PilotLedger.Snapshot

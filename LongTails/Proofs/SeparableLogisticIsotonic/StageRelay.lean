import LongTails.Proofs.SeparableLogisticIsotonic.PrefixRestoration
import LongTails.Proofs.SeparableLogisticIsotonic.StageCalendar
import LongTails.Proofs.SeparableLogisticIsotonic.PilotStage

namespace LogisticRenewal.Octave
open Motif Weighted
noncomputable section

lemma dilateTests (p e:ℕ→ℝ) {s n:ℕ} {C ρ:ℝ} (rp:0<ρ) (src:tests p e s n C):
    tests p (fun i=>ρ*e i) s n (C/ρ):=by
  intro j jn v vp vm
  have old:=src j jn (fun i=>ρ*v i) (fun i=>mul_pos rp (vp i))
    (fun _ _ h=>mul_le_mul_of_nonneg_left (vm h) rp.le)
  apply (le_div_iff₀ rp).mpr
  rw [Finset.sum_mul]
  convert old using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold value
  ring

lemma localRoom {P D q ρ:ℝ} (pp:0<P) (dp:0<D) (hold:D≤q) (small:q≤cut P)
    (start:1-shift (price P 1) (D/2)≤ρ) (floor:1/2≤ρ):
    (q-D)/ρ+(D/2)*17/16+2≤q ∨ D<8:=by
  by_cases tiny:D<8
  · exact Or.inr tiny
  left
  have rp:0<ρ:=by linarith only [floor]
  have pay: q*(1-ρ)≤D/4096:=by
    apply le_trans _ (inherited pp dp small).2
    apply mul_le_mul_of_nonneg_left _ (dp.le.trans hold)
    linarith only [start]
  apply le_of_mul_le_mul_right (a:=ρ) _ rp
  rw [add_mul,add_mul,div_mul_cancel₀ _ rp.ne']
  by_cases ro:ρ≤1
  · nlinarith only [pay,tiny,ro,mul_le_mul_of_nonneg_left ro dp.le]
  · have p:q-D≤(q-D)*ρ:=le_mul_of_one_le_right (sub_nonneg.mpr hold) (le_of_not_ge ro)
    have rem:(D/2)*17/16+2≤D:=by linarith only [tiny]
    nlinarith only [p,mul_le_mul_of_nonneg_right rem rp.le]

end
end LogisticRenewal.Octave

namespace LogisticRenewal.Seal
open Motif Weighted PilotFrontier
noncomputable section

lemma rollMul {p:ℕ→ℝ} {s n:ℕ} (a:ℝ):roll (fun i=>a*p i) s n=a*roll p s n:=by
  simp [roll,Finset.mul_sum]

lemma prefixBridge (p e:ℕ→ℝ) {ρ Q H:ℝ} {s n:ℕ} {b:Sizes} (pp:∀i,0<p i)
    (en:∀i,0≤e i) (nt:0<n) (ru:ρ≤1)
    (line:∀j≤n,roll e s j≤H*roll p s j)
    (t:Prepared (fun i=>2*p i) (fun i=>(4*ρ)*e i) s n Q b):
    Nonempty (PrefixSolution n b.steps (roll p s n) (roll e s n) H Q (b.base/2) b.jump
      (p s) (p (s+(n-1))) b.ratio):=by
  have sp:0<roll p s n:=roll_pos p pp s nt
  have hn:0≤H:=by
    by_contra! neg
    have non:0≤roll e s n:=Finset.sum_nonneg (fun j _=>en _)
    linarith only [line n le_rfl,non,mul_neg_of_neg_of_pos neg sp]
  have cap(j)(hj:j≤n):roll (fun i=>(4*ρ)*e i) s j ≤ (2*H)*roll (fun i=>2*p i) s j:=by
    rw [rollMul,rollMul]
    nlinarith only [line j hj,mul_le_mul_of_nonneg_right ru (show 0≤roll e s j from Finset.sum_nonneg (fun i _=>en _))]
  obtain ⟨A,valid,w,m,eng,paid,h⟩:=precursor (fun i=>mul_pos (by norm_num:0<(2:ℝ)) (pp i)) nt
    t.span t.decreasing t.price cap
  rw [rollMul] at m eng
  let σ:ℝ:=1/2
  have σp:0<σ:=by norm_num [σ]
  have sz:=t.output
  have ed:=scaled_edges σp.le sz.edges
  refine ⟨⟨scale σ A,sv σp _ valid,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [sm,m];dsimp only [σ];ring
  · rw [se,eng];dsimp only [σ]
    nlinarith only [mul_le_mul_of_nonneg_right ru (show 0≤roll e s n from Finset.sum_nonneg (fun i _=>en _))]
  · rw [sh σp];dsimp [σ];linarith only [h]
  · rwa [sf σp]
  · rw [sw,w,List.length_map];exact ⟨sz.length_min,sz.length_max⟩
  · rw [sw,w]
    intro x hx
    obtain ⟨v,mem,rfl⟩:=List.mem_map.mp hx
    exact ⟨by dsimp [σ];linarith only [(sz.dose v mem).1],(sz.dose v mem).2⟩
  · rw [sw,w]
    convert ed using 1 <;> dsimp [σ] <;> ring

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Octave
open Motif Weighted Seal PilotFrontier
noncomputable section

lemma reindex {e:ℕ→ℝ} (s j:ℕ):roll (fun i=>e (s+i)) 0 j=roll e s j:=by
  simp [roll]

lemma doubleBudget {p e:ℕ→ℝ} {s n:ℕ} {C ρ:ℝ} (rp:0<ρ) (src:tests p e s n C):
    tests (fun i=>2*p (s+i)) (fun i=>(4*ρ)*e (s+i)) 0 n (C/ρ):=by
  intro j jn v vp vm
  have bound:=dilateTests p e rp src j jn (fun i=>2*v i) (fun i=>mul_pos (by norm_num) (vp i))
    (fun _ _ h=>mul_le_mul_of_nonneg_left (vm h) (by norm_num))
  simp only [Nat.zero_add]
  convert bound using 1
  apply Finset.sum_congr rfl; intro i _
  unfold value;ring

lemma nextPrefix (c : PilotStage.Settings) {p:ℕ→ℝ} {d d' ρ Q H:ℝ}
    {s n:ℕ} (pp:∀i,0<p i) (nt:0<n) (rp:0<ρ) (ru:ρ≤1)
    (ratio:d'^2=ρ*d^2) (radius:1/2≤d' ∧ d'≤1 ∧ 1/2≤d'^2 ∧ c.α+d'^2≤1)
    (raw:∀i<n,1/2≤p (s+i)) (cap:∀i,2*p i≤c.U) (rise:∀i,p (i+1)≤c.R*p i)
    (under:Q≤c.root) (src:tests p (pulseEnergy p (fun _=>d)) s n (ρ*(Q-c.reserve)))
    (line:∀j≤n,roll (pulseEnergy p (fun _=>d)) s j≤H*roll p s j)
    (produce:∀{v:ℕ→ℝ}{j:ℕ},0<j→PilotStage.Input c v (fun _=>d') 0 j Q→
      Nonempty (Prepared v (pulseEnergy v (fun _=>d')) 0 j Q c.sizes)):
    Nonempty (PrefixSolution n c.sizes.steps (roll p s n) (roll (pulseEnergy p (fun _=>d)) s n)
      H Q (c.sizes.base/2) c.sizes.jump (p s) (p (s+(n-1))) c.sizes.ratio):=by
  let v i:=p (s+i)
  let e:=pulseEnergy p (fun _=>d)
  have eq:pulseEnergy (fun i=>2*v i) (fun _=>d') = fun i=>4*ρ*e (s+i):=by
    funext i;dsimp [pulseEnergy,e,v];rw [mul_pow,mul_pow,ratio];ring
  have test:=doubleBudget rp src
  rw [mul_div_cancel_left₀ _ rp.ne'] at test
  have stages:PilotStage.Input c (fun i=>2*v i) (fun _=>d') 0 n Q:=by
    refine ⟨PilotStage.stateAt c under ?_ ?_, fun i=>mul_pos (by norm_num) (pp _), fun i=>cap _, fun _=>radius,?_⟩
    · intro i hi;simp only [Nat.zero_add,v];linarith only [raw i hi]
    · rwa [eq]
    · intro i;dsimp [v];linear_combination 2*rise (s+i)
  obtain ⟨T⟩:=produce nt stages
  rw [eq] at T
  have lin(j)(hj:j≤n):roll (fun i=>e (s+i)) 0 j≤H*roll v 0 j:=by simpa only [v,reindex] using line j hj
  obtain ⟨Y⟩:=prefixBridge v (fun i=>e (s+i)) (fun i=>pp _) (fun _=>sq_nonneg _) nt ru lin T
  simpa only [v,e,reindex,Nat.zero_add,Nat.add_zero] using (show Nonempty _ from ⟨Y⟩)

end
end LogisticRenewal.Octave

namespace LogisticRenewal.Octave
open Motif Weighted Seal PilotFrontier
noncomputable section

lemma outputAt {p e:ℕ→ℝ} {s n N:ℕ} {price Q b K M:ℝ} {set:Sizes} (np:0<n)
    (pp:∀i,0<p i) (src:Restored n N (roll p s n) (roll e s n) (height p e s n)
      price b K (p s) (p (s+(n-1))) M)
    (line:Ceiling p e s n (height p e s n)) (fit:price≤Q) (raw:set.base≤b) (bn:0≤b)
    (jump:K≤set.jump) (mp:0<M) (ratio:M≤set.ratio) (space:N≤n*set.steps):
    Nonempty (Prepared p e s n Q set):=by
  apply singletonPrepared src.B ⟨np,src.mass,src.energy,by rw [src.height];exact line⟩ (src.bill.trans fit)
  obtain ⟨chain,first,x,hx,x0,x1⟩:=src.edge
  refine ⟨⟨?_,first,⟨x,hx,?_,?_⟩⟩,src.size.1,src.size.2.trans space,fun v m=>⟨raw.trans (src.raw v m).1,(src.raw v m).2⟩⟩
  · exact chain.imp_of_mem_imp (fun x _ hx _ l=>l.trans (mul_le_mul_of_nonneg_right jump (bn.trans (src.raw x hx).1)))
  · exact (div_le_div_of_nonneg_left (pp _).le mp ratio).trans x0
  · exact x1.trans (mul_le_mul_of_nonneg_right ratio (pp _).le)

lemma single (c:PilotStage.Settings) {d p:ℕ→ℝ} {s:ℕ} {Q:ℝ}
    (I:PilotStage.Input c p d s 1 Q) (line:Ceiling p (pulseEnergy p d) s 1 (height p (pulseEnergy p d) s 1)):
    Nonempty (Prepared p (pulseEnergy p d) s 1 Q c.sizes):=by
  let a:=p s
  let w:=d s
  let T:=Recipe.mark a w .empty
  have ap:0<a:=I.pos s
  have wp:0<w:=lt_of_lt_of_le (by norm_num) (I.radius s).1
  have cap:w^2≤1:=pow_le_one₀ wp.le (I.radius s).2.1
  have norm:(1:ℝ)/2≤w^2:=(I.radius s).2.2.1
  have m:T.mass=a:=by simp [T,Recipe.mass]
  have e:T.energy=(a*w)^2:=by simp [T,Recipe.energy]
  have h:T.height=T.energy/T.mass:=by
    simp only [T,Recipe.height,Recipe.energy,Recipe.mass,zero_add]
    rw [max_eq_right];positivity
  let A:Block:=⟨T,⟨ap,wp,trivial⟩,by rwa [m],by rw [e];exact sq_pos_of_pos (mul_pos ap wp),h,by
    change 1≤_+(1/w)^2
    simp only [Recipe.fee,zero_add];rw [div_pow,one_pow,le_div_iff₀ (sq_pos_of_pos wp)];linarith only [cap]⟩
  have price:A.tree.fee≤2:=by
    change Recipe.empty.fee+_≤_;rw [show Recipe.empty.fee=0 by rfl,zero_add,div_pow,one_pow,div_le_iff₀ (sq_pos_of_pos wp)]
    linarith only [norm]
  have two:2≤Q:=by linarith only [c.tariffLarge,I.price (by decide)]
  have mass:A.tree.mass=roll p s 1:=by simpa [roll,a] using m
  have energy:A.tree.energy=roll (pulseEnergy p d) s 1:=by simpa [roll,a,w,pulseEnergy] using e
  have ha:A.tree.height=height p (pulseEnergy p d) s 1:=by rw [A.attained,mass,energy];rfl
  apply singletonPrepared A ⟨by decide,mass,energy,ha ▸ line⟩ (price.trans two)
  have raw:1/2≤a:=I.rawRange s le_rfl (by omega)
  have r:1≤c.sizes.ratio:=by linarith only [c.rails.1]
  change Output p s 1 T.word c.sizes
  have word:T.word=[(a,w)]:=rfl
  rw [word]
  refine ⟨⟨List.IsChain.singleton _,⟨_,rfl,le_rfl⟩,⟨_,rfl,?_,?_⟩⟩,le_rfl,?_,?_⟩
  · exact div_le_self ap.le r
  · exact le_mul_of_one_le_left ap.le r
  · simp;have := c.steps;omega
  · intro x hx;rw [List.mem_singleton] at hx;subst x;exact ⟨by linarith only [raw,c.base.2],wp,(I.radius s).2.1⟩

end
end LogisticRenewal.Octave

namespace LogisticRenewal.Octave
open Motif Weighted Seal PilotFrontier
noncomputable section

lemma relay {c c':PilotStage.Settings} {p:ℕ→ℝ} {s n:ℕ} {Q q d d' ρ:ℝ}
    (I:PilotStage.Input c p (fun _=>d) s n Q) (np:0<n) (qQ:q≤Q)
    (src:tests p (pulseEnergy p (fun _=>d)) s n (q-c.D))
    (att:Ceiling p (pulseEnergy p (fun _=>d)) s n (height p (pulseEnergy p (fun _=>d)) s n))
    (dq:c.D≤q) (under:q-2≤c'.root) (room:q-c.D≤ρ*((q-2)-c'.reserve))
    (rp:0<ρ) (ru:ρ≤1) (val:d'^2=ρ*d^2) (ri:1/2≤d' ∧ d'≤1 ∧ 1/2≤d'^2 ∧ c'.α+d'^2≤1)
    (size:2*c.U≤c'.U) (rates:c.R≤c'.R) (base:c.sizes.base≤(c'.sizes.base/2)/20)
    (steps:c'.sizes.steps+1≤c.sizes.steps) (ratio:2*(q-c.D+2)≤c.sizes.ratio)
    (jump1:20*(q-c.D+2)*c'.sizes.ratio≤c.sizes.jump)
    (jump2:40*c.R*c'.sizes.ratio≤c.sizes.jump) (old:c'.sizes.jump≤c.sizes.jump)
    (sol:∀{v:ℕ→ℝ}{j:ℕ},0<j→PilotStage.Input c' v (fun _=>d') 0 j (q-2)→
      Nonempty (Prepared v (pulseEnergy v (fun _=>d')) 0 j (q-2) c'.sizes)):
    Nonempty (Prepared p (pulseEnergy p (fun _=>d)) s n Q c.sizes):=by
  cases n with
  | zero=>omega
  | succ n=>
    cases n with
    | zero=>exact single c I att
    | succ m=>
      let v i:=p (s+i)
      let e:=pulseEnergy p (fun _=>d)
      let H:=height p e s (m+2)
      have h(j):roll (pulseEnergy v (fun _=>d)) 0 j=roll e s j:=by simp [v,e,roll,pulseEnergy]
      have hH:height v (pulseEnergy v (fun _=>d)) 0 (m+2)=H:=by rw [height,h,reindex];rfl
      have pc:tests v (pulseEnergy v (fun _=>d)) 0 (m+2) (q-c.D):=by
        intro j jn u up um;simpa only [v,pulseEnergy,Nat.zero_add] using src j jn u up um
      have hc (j)(hj:j≤m+2):roll (pulseEnergy v (fun _=>d)) 0 j≤height v (pulseEnergy v (fun _=>d)) 0 (m+2)*roll v 0 j:=by
        rw [hH,h,reindex];exact att j hj
      have raw(i)(hi:i<m+2):1/2≤v i:=I.rawRange (s+i) (by omega) (by omega)
      have hv:1/4≤H:=by
        have one:=att 1 (by omega);simp only [roll,Finset.sum_range_one,Nat.add_zero] at one
        have r:=raw 0 (by omega);change 1/2≤p (s+0) at r;rw [Nat.add_zero] at r
        apply le_of_mul_le_mul_right (a:=p s) _ (I.pos s)
        change (p s*d)^2≤H*p s at one
        nlinarith only [one,mul_le_mul_of_nonneg_right (I.radius s).2.2.1 (sq_nonneg (p s)),
          mul_le_mul_of_nonneg_right r (I.pos s).le]
      have feed (j)(jp:0<j)(jl:j≤m+2):Nonempty (PrefixSolution j c'.sizes.steps (roll v 0 j) (roll (pulseEnergy v (fun _=>d)) 0 j)
          (height v (pulseEnergy v (fun _=>d)) 0 (m+2)) (q-2) (c'.sizes.base/2) c'.sizes.jump (v 0) (v (j-1)) c'.sizes.ratio):=by
        have b:=nextPrefix c' I.pos jp rp ru val ri (fun i hi=>raw i (hi.trans_le jl))
          (fun i=>(mul_le_mul_of_nonneg_left (I.max i) (by norm_num : 0≤(2:ℝ))).trans size)
          (fun i=>(I.rise i).trans (mul_le_mul_of_nonneg_right rates (I.pos i).le))
          under (fun l lt u up um=>(src l (lt.trans_le jl) u up um).trans room)
          (fun l hl=>att l (hl.trans jl)) sol
        simpa only [hH,h,reindex,v,Nat.add_zero] using b
      obtain ⟨B⟩:=rebound v (fun _=>d) m c'.sizes.steps (sub_nonneg.mpr dq) (fun i=>I.pos _) (fun _=>⟨lt_of_lt_of_le (by norm_num) (I.radius s).1,(I.radius s).2.1,(I.radius s).2.2.1⟩) pc hc old
        (div_nonneg c'.base.1 (by norm_num)) base (by linarith only [c'.rails.1])
        (hH.symm ▸ (show c.sizes.base≤H by linarith only [hv,c.base.2]))
        (by linarith only [c.base.2,raw (m+1) (by omega)])
        (I.rise (s+m)) jump1 jump2 feed
      have Br:Restored (m+2) ((m+2)*c'.sizes.steps+1) (roll p s (m+2)) (roll e s (m+2)) H
          (q-2+2) c.sizes.base c.sizes.jump (p s) (p (s+(m+2-1))) (2*(q-c.D+2)):=by
        simpa only [hH,h,reindex,v,Nat.add_zero,show m+2-1=m+1 by omega] using B
      apply outputAt (by omega) I.pos Br att (by linarith only [qQ]) le_rfl c.base.1 le_rfl (by linarith only [dq]) ratio
      have fit:=Nat.mul_le_mul_left (m+2) steps
      rw [Nat.mul_add,Nat.mul_one] at fit;omega

end
end LogisticRenewal.Octave

namespace LogisticRenewal.Octave
open Motif Weighted Seal PilotFrontier
noncomputable section

structure Band (c c':PilotStage.Settings) (d d':ℝ) where
  ρ:ℝ
  positive:0<ρ
  upper:ρ≤1
  radius:d'^2=ρ*d^2
  reserve:∀q,c.D≤q→q≤c.cutoff→q-c.D≤ρ*((q-2)-c'.reserve)
  under:c.cutoff-2≤c'.root
  size:2*c.U≤c'.U
  rates:c.R≤c'.R
  base:c.sizes.base≤(c'.sizes.base/2)/20
  steps:c'.sizes.steps+1≤c.sizes.steps
  ratio:2*(c.cutoff+2)≤c.sizes.ratio
  jump1:20*(c.cutoff+2)*c'.sizes.ratio≤c.sizes.jump
  jump2:40*c.R*c'.sizes.ratio≤c.sizes.jump
  jump:c'.sizes.jump≤c.sizes.jump

def Solves (c:PilotStage.Settings) (d:ℝ):Prop:=
  ∀{p:ℕ→ℝ}{s n:ℕ}{Q:ℝ},0<n→PilotStage.Input c p (fun _=>d) s n Q→
    Nonempty (Prepared p (pulseEnergy p (fun _=>d)) s n Q c.sizes)

lemma oneStage {c c':PilotStage.Settings} {d d':ℝ} (line:Band c c' d d')
    (r:1/2≤d' ∧ d'≤1 ∧ 1/2≤d'^2 ∧ c'.α+d'^2≤1) (next:Solves c' d'):Solves c d:=by
  intro p s n Q np I
  apply PilotStage.construct c (fun _=>d) _ n np I
  intro p s n q Q I np low dq hi src att
  have a:q-c.D+2≤c.cutoff+2:=by linarith only [low,c.tariffLarge]
  exact relay I np hi src att dq ((sub_le_sub_right low 2).trans line.under) (line.reserve q dq low)
    line.positive line.upper line.radius r line.size line.rates line.base line.steps
    ((mul_le_mul_of_nonneg_left a (by norm_num)).trans line.ratio)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num))
      (by linarith only [c'.rails.1])).trans line.jump1)
    line.jump2 line.jump (fun jp inw=>next jp inw)

structure Ground (c:PilotStage.Settings) where
  radix:ℝ
  rad:2≤radix
  fee:1024*radix^2≤c.D
  cover:c.cutoff≤radix^3
  spread:2*radix+80*(c.cutoff+2+c.R)≤c.sizes.jump
  floor:2*(c.cutoff+2)≤c.sizes.ratio

lemma land {c:PilotStage.Settings} (g:Ground c) (d:ℝ):Solves c d:=by
  intro p s n Q np I
  apply PilotStage.construct c (fun _=>d) _ n np I
  intro p s n q Q I np low dq hi src att
  have enough:c.U<(1/2)*g.radix^(c.J+1):=by
    have bound:=pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) g.rad (c.J+1)
    linarith only [c.range,bound,pow_pos (by norm_num:0<(2:ℝ)) (c.J+1)]
  have small:q-c.D+2≤c.cutoff+2:=by linarith only [low,c.tariffLarge]
  obtain ⟨P⟩:=lowBlock p (fun _=>d) (b:=c.sizes) (by norm_num:0<(1/2:ℝ)) np g.rad g.fee dq (low.trans g.cover)
    (fun i il=>⟨I.rawRange (s+i) (by omega) (by omega),I.max _⟩) (fun _ _=>⟨(I.radius s).1,(I.radius s).2.1,(I.radius s).2.2.1⟩)
    (by have pos:=I.pos 1;have inc:=I.rise 0;by_contra! neg;linarith only [mul_neg_of_neg_of_pos neg (I.pos 0),inc,pos]:0≤c.R)
    (fun i _=>by simpa only [←Nat.add_assoc] using I.rise (s+i)) enough src att c.steps
    (by linarith only [c.base.2]) (by linarith only [small,g.spread]) (by linarith only [small,g.floor])
  exact ⟨⟨P.parts,P.span,P.decreasing,PilotLedger.fundedLarger P.price hi,P.output⟩⟩

lemma route (N:ℕ) (c:ℕ→PilotStage.Settings) (d:ℕ→ℝ)
    (edge:∀i<N,Band (c i) (c (i+1)) (d i) (d (i+1)))
    (rad:∀i≤N,1/2≤d i ∧ d i≤1 ∧ 1/2≤(d i)^2 ∧ (c i).α+(d i)^2≤1)
    (g:Ground (c N)):Solves (c 0) (d 0):=by
  have aux (j:ℕ):∀i,i+j=N→Solves (c i) (d i):=by
    induction j with
    | zero=>
      intro i eq
      have same:i=N:=by omega
      subst i
      intro p s n Q np I
      exact land g (d N) np I
    | succ j ih=>intro i eq p s n Q np I;exact oneStage (edge i (by omega)) (rad (i+1) (by omega)) (fun pos data=>ih (i+1) (by omega) pos data) np I
  intro p s n Q np I; exact aux N 0 (by omega) np I

end
end LogisticRenewal.Octave

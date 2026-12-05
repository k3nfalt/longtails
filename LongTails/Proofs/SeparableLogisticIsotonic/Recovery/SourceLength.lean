import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SavedResources
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SourceEdges
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.LocalResources

namespace LogisticRenewal.PilotLedger.RawHardware
open Motif Weighted Seal
noncomputable section

lemma appended {B:ℕ} (n : ℕ) (W : List (ℝ×ℝ)) (x v d:ℝ) (t:ℕ)
    (before:W.length≤n) (room:t+1≤B) :
    (W++Motif.word (MixedPilot.raw x) (fun _=>1) 0 t++[(v,d)]).length≤n+B := by
  simp only [List.length_append,List.length_cons,List.length_nil,Motif.word,List.length_ofFn];omega

lemma scaledCount (W:List (ℝ×ℝ)) (r:ℝ) :
    (W.map (fun u=>(r*u.1,u.2))).length=W.length := by simp

lemma coverTime (n B:ℕ) (len:ℕ→ℕ) (start:len 0=0)
    (actual:∀j<n,∃cut≤j,len (j+1)≤len cut+(j+1-cut)*B) :
    len n≤n*B := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    cases n with
    | zero=>simp [start]
    | succ j=>
      obtain ⟨k,kj,step⟩:=actual j (by omega)
      have paid:=ih k (by omega) (fun t ht=>actual t (by omega))
      calc len (j+1)≤k*B+(j+1-k)*B:=step.trans (Nat.add_le_add_right paid _)
        _=(j+1)*B:=by rw [←Nat.add_mul,Nat.add_sub_of_le (show k≤j+1 by omega)]

lemma prefixTime {start stop D J : ℕ} {saved old out:List (ℝ×ℝ)}
    (before:start≤stop) (used:saved.length≤old.length+(stop-start)*D)
    (rewrite:out.length≤saved.length+J+2) :
    out.length≤old.length+(stop+1-start)*(D+J+2) := by
  have eq : stop+1-start=(stop-start)+1 := by omega
  rw [eq,Nat.succ_mul]
  nlinarith only [used,rewrite,Nat.zero_le ((stop-start)*(J+2)),Nat.zero_le D,
    Nat.mul_add (stop-start) D J,Nat.mul_add (stop-start) (D+J) 2]

lemma sparseProxy {S a K q P b m debt keep x v:ℝ}
    (sn:0≤S) (ap:0<a) (kn:1≤K) (small:q≤K)
    (lo:31*S/32≤P) (hi:P≤2*S) (b0:0≤b) (bu:b≤S/32)
    (ml:3*a/4≤m) (mu:m≤2*a) (de:0≤debt) (du:debt≤S/64)
    (ke:0≤keep) (rest:keep≤S/2) (xp:0<x) (part:x≤S/32)
    (amount:16*(S+a)≤q*x) (word:v=P+b+m-debt-keep-x)
    (eligible:S≤K*a) :
    a/(8*K)≤v ∧ v≤8*K*a ∧ 2*v≤16*K*x := by
  have kp:=zero_lt_one.trans_le kn
  have qx:=mul_le_mul_of_nonneg_right small xp.le
  have paid:a/2≤v:=by linarith only [lo,b0,ml,du,rest,part,word,sn,ap]
  have cap:v≤3*(S+a):=by linarith only [hi,bu,mu,de,ke,xp,word,sn,ap]
  refine ⟨?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left ap.le (by norm_num:0<(2:ℝ)) (by linarith only [kn])).trans paid
  · nlinarith only [eligible,cap,mul_le_mul_of_nonneg_right kn ap.le,ap.le]
  · nlinarith only [cap,amount,qx,mul_nonneg kp.le xp.le]

lemma cropLast {a q K x v:ℝ} (ap:0<a) (kn:1≤K) (small:q≤K) (xp:0<x)
    (dose:a≤q*x) (start:a/2≤v) (upper:v≤3*a) :
    a/(8*K)≤v ∧ v≤8*K*a ∧ 2*v≤16*K*x := by
  have kp:=zero_lt_one.trans_le kn
  exact ⟨(div_le_div_of_nonneg_left ap.le (by norm_num:0<(2:ℝ)) (by linarith only [kn])).trans start,
    by nlinarith only [upper,mul_le_mul_of_nonneg_right kn ap.le,ap.le],
    by nlinarith only [dose,upper,mul_le_mul_of_nonneg_right small xp.le,mul_nonneg kp.le xp.le]⟩

lemma clipLast {a K P N x v:ℝ} (ap:0<a) (kn:1≤K) (pp:1≤P) (small:P≤4*K)
    (mass:a≤N) (cap:N≤K*a) (pilot:x=N/(2*P)) (last:v=N-x) :
    a/(8*K)≤v ∧ v≤8*K*a ∧ 2*v≤16*K*x := by
  have kp:=zero_lt_one.trans_le kn
  have np:=ap.trans_le mass
  have pos:=zero_lt_one.trans_le pp
  have xp:0<x:=pilot ▸ div_pos np (by positivity)
  have pay:2*P*x=N:=by rw [pilot];field_simp [pos.ne']
  have lower : a/2≤v := by nlinarith only [pay,last,mass,mul_le_mul_of_nonneg_right pp xp.le]
  exact ⟨(div_le_div_of_nonneg_left ap.le (by norm_num:0<(2:ℝ)) (by linarith only [kn])).trans lower,
    by nlinarith only [last,cap,xp,mul_nonneg kp.le ap.le],
    by nlinarith only [pay,last,mul_le_mul_of_nonneg_right small xp.le,xp]⟩

end
end LogisticRenewal.PilotLedger.RawHardware

namespace LogisticRenewal.PilotLedger.RawHardware
open Motif Weighted Seal MixedPilot PilotFrontier LowLocal Octave
noncomputable section

def sizeBudget (C R:ℝ) := 2^22*(C+R+1)^2

lemma broad {A C R:ℝ} (ap:1≤A) (cp:A^880≤C) (rp:0≤R) :
    let K:=sizeBudget C R
    1≤K ∧ C≤K ∧ R≤K ∧ 204800*A^66≤K ∧ 2*(A^880+2)≤K ∧
      2^17*(A^880+R+1)^2≤K := by
  intro K
  have p:0≤A:=zero_le_one.trans ap
  have c1:1≤C:=(one_le_pow₀ ap).trans cp
  have b:C≤(C+R+1)^2:=by nlinarith only [c1,rp,sq_nonneg C,sq_nonneg R,mul_nonneg (zero_le_one.trans c1) rp]
  have s:0≤A^880:=pow_nonneg p 880
  have square := pow_le_pow_left₀ (by linarith only [s,rp]:0≤A^880+R+1)
    (by linarith only [cp]:A^880+R+1≤C+R+1) 2
  have r:R≤(C+R+1)^2:=by nlinarith only [c1,rp,sq_nonneg C,sq_nonneg R,mul_nonneg (zero_le_one.trans c1) rp]
  have g:1≤(C+R+1)^2:=c1.trans b
  dsimp [K,sizeBudget];constructor <;> try constructor <;> try constructor <;> try constructor <;> try constructor
  all_goals nlinarith only [b,g,r,square,cp,pow_le_pow_right₀ ap (show 66≤880 by decide)]

lemma lowShape {K first last r:ℝ} {W:List (ℝ×ℝ)} {b:Sizes} (k1:1≤K)
    (fp:0≤first) (lp:0≤last) (base:1/K≤b.base) (small:b.ratio≤K) (bn:0<b.ratio)
    (internal:b.jump≤K) (r1:3/4≤r) (r2:r≤9/8) (floor:∀x∈W,b.base≤x.1)
    (edge:Edges W b.jump first (last/b.ratio) (b.ratio*last)) :
    Anchored K first last (W.map (fun x=>(r*x.1,x.2))) ∧
      ∀x∈W.map (fun x=>(r*x.1,x.2)),seed K/3≤x.1 := by
  have kp:=zero_lt_one.trans_le k1
  have j:b.jump≤jump K:=internal.trans (by linarith only [(jumpHigh k1).1,kp]:K≤jump K)
  have pos:0≤r:=by linarith only [r1]
  have old:=scaled_edges pos edge
  refine ⟨?_,?_⟩
  · obtain ⟨c,⟨x,hx,firstB⟩,⟨z,hz,below,above⟩⟩:=old
    have chain : jumping (jump K) (W.map (fun x=>(r*x.1,x.2))) := by
      apply c.imp_of_mem_imp
      intro i v hi hv step
      obtain ⟨z,mem,rfl⟩:=List.mem_map.mp hi
      exact step.trans (mul_le_mul_of_nonneg_right j (mul_nonneg pos (((one_div_pos.mpr kp).le.trans base).trans (floor z mem))))
    refine ⟨chain,
      ⟨x,hx,firstB.trans (by nlinarith only [mul_le_mul_of_nonneg_right r2 fp,fp])⟩,
      ⟨z,hz,?_,?_⟩⟩
    · apply le_trans _ below
      rw [←mul_div_assoc,div_le_div_iff₀ (by positivity:0<8*K) bn]
      have lu:=mul_le_mul_of_nonneg_left small lp
      nlinarith only [mul_le_mul_of_nonneg_right r1 (mul_nonneg lp kp.le),lu,mul_nonneg lp kp.le]
    · apply above.trans
      have le:=mul_le_mul_of_nonneg_right small lp
      nlinarith only [le,mul_le_mul_of_nonneg_right r2 (mul_nonneg bn.le lp),mul_nonneg kp.le lp]
  · intro u mem
    obtain ⟨x,xW,rfl⟩:=List.mem_map.mp mem
    change seed K/3≤r*x.1
    have lb:=base.trans (floor x xW)
    have w:seed K≤1/K:=((width k1).2.1).trans (one_div_le_one_div_of_le kp (by linarith only [kp]))
    nlinarith only [w,mul_le_mul r1 lb (one_div_pos.mpr kp).le pos,(width k1).1.le]

lemma materialize {K share first last x target v d:ℝ} {W:List (ℝ×ℝ)} {t:ℕ}
    (k1:1≤K) (fp:1/2≤first) (lp:0<last) (xp:0<x) (width0:x≤seed K)
    (time:0<t) (eq:mass x t=target) (finish:2*v≤16*K*target)
    (ll:last/(8*K)≤v) (lu:v≤8*K*last) (l1:3/4≤share) (l2:share≤1)
    (old:W=[] ∨ ∃prev:ℝ,1/2≤prev ∧ Anchored K first prev W) :
    Anchored K first last ((W.map (fun h=>(share*h.1,h.2)))++Motif.word (raw x) (fun _=>1) 0 t++[(v,d)]) := by
  rw [List.append_assoc]
  apply rampAfter k1 (rampPart k1 fp lp xp width0 time eq finish ll lu) fp
  rcases old with rfl|⟨pl,hp,shape⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨pl,hp,scaledSource k1 (by linarith only [fp]) (by linarith only [hp]) l1 l2 shape⟩

end
end LogisticRenewal.PilotLedger.RawHardware

namespace LogisticRenewal.PilotLedger.RawHardware
open Motif Weighted Seal PilotFrontier MixedPilot
noncomputable section

lemma plainOne {K a m d : ℝ} (k1:1≤K) (ap:0<a) (low:a/2≤m) (up:m≤2*a) :
    Anchored K a a [(m,d)] := by
  refine ⟨List.IsChain.singleton _,⟨_,rfl,up⟩,⟨_,rfl,?_,?_⟩⟩
  · exact (div_le_div_of_nonneg_left ap.le (by norm_num : 0<(2:ℝ)) (by linarith only [k1])).trans low
  · change m≤8*K*a
    nlinarith only [up,ap.le,mul_le_mul_of_nonneg_right k1 ap.le]

lemma resetShape {K f a v d x target:ℝ} {t:ℕ} {w:List (ℝ×ℝ)}
    (k1:1≤K) (fp:1/2≤f) (ap:0<a) (xp:0<x) (width0:x≤seed K)
    (t0:0<t) (eq:mass x t=target) (final:2*v≤16*K*target)
    (ll:a/(8*K)≤v) (lu:v≤8*K*a)
    (saved:w=[] ∨ ∃prev:ℝ,1/2≤prev ∧ Anchored K f prev w) :
    Anchored K f a (w++Motif.word (raw x) (fun _=>1) 0 t++[(v,d)]) := by
  have idw:w.map (fun x=>x)=w:=by simp
  simpa only [one_mul,Prod.mk.eta,idw] using
    materialize k1 fp ap xp width0 t0 eq final ll lu (by norm_num:3/4≤(1:ℝ)) le_rfl saved (d:=d)

lemma freshFloor {K a term x:ℝ} {d:ℝ} {t:ℕ} (k:1≤K) (ap:1/2≤a) (grain:seed K/3≤x)
    (last:a/(8*K)≤term) : ∀p∈Motif.word (raw x) (fun _=>1) 0 t++[(term,d)],seed K/3≤p.1 := by
  have kp:=zero_lt_one.trans_le k
  intro p hp
  rcases List.mem_append.mp hp with l|r
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp l
    change seed K/3≤x*2^_
    apply grain.trans
    apply le_mul_of_one_le_right _ (one_le_pow₀ (by norm_num))
    linarith only [grain,(width k).1]
  · obtain rfl:=List.mem_singleton.mp r
    change seed K/3≤term
    have room:seed K≤a/(8*K):= (width k).2.1.trans (by
      rw [div_le_div_iff₀ (by positivity:0<64*K) (by positivity:0<8*K)]
      nlinarith only [mul_le_mul_of_nonneg_right ap kp.le,kp.le])
    linarith only [room,last,(width k).1]

lemma landingFloor {K a raw:ℝ} (source:seed K/3≤a) (left:3/4*a≤raw) :
    seed K/4≤raw := by linarith only [source,left]

lemma macroTime {i j cut B J n:ℕ} {priorRows out:List (ℝ×ℝ)}
    (before:cut≤j) (record:priorRows.length≤cut*B) (duration:n≤j+1-cut)
    (step:out.length≤priorRows.length+n*J) (unit:J≤B) (target:j+1≤ i) :
    out.length≤ i*B := by
  have n0:=Nat.mul_le_mul duration unit
  calc out.length≤cut*B+(j+1-cut)*B:=step.trans (Nat.add_le_add record n0)
    _=(j+1)*B:=by rw [←Nat.add_mul,Nat.add_sub_of_le (show cut≤j+1 by omega)]
    _≤ i*B:=Nat.mul_le_mul_right B target

end
end LogisticRenewal.PilotLedger.RawHardware

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware MixedPilot
noncomputable section
variable {a : ℕ→ℝ} {K : ℝ} {s h t : ℕ} {w : List (ℝ×ℝ)}

lemma EdgeSpan.anchor (old : EdgeSpan a K s h w) (amp : ∀i,1/2≤a i) :
    w=[] ∨ ∃prev,1/2≤prev ∧ Anchored K (a s) prev w := by
  rcases old with ⟨_,nil⟩|⟨_,shape⟩
  · exact Or.inl nil
  · exact Or.inr ⟨_,amp _,shape⟩

lemma EdgeSpan.ramp (k1 : 1≤K) (amp : ∀i,1/2≤a i) (hist : EdgeSpan a K s h w)
    {share x run last rad : ℝ} {j : ℕ} (xp : 0<x) (grain:x≤seed K) (jp:0<j) (total : mass x j=run)
    (cash : 2*last≤16*K*run) (lo : a (t-1)/(8*K)≤last) (hi:last≤8*K*a (t-1))
    (rl:3/4≤share) (ru:share≤1) :
    sourceEdge a K s t ((w.map (fun p=>(share*p.1,p.2)))++Motif.word (raw x) (fun _=>1) 0 j++[(last,rad)]) :=
  materialize k1 (amp _) (lt_of_lt_of_le (by norm_num) (amp _)) xp grain jp total cash lo hi rl ru
    (hist.anchor amp)

lemma EdgeSpan.uncropped (k1 : 1≤K) (amp : ∀i,1/2≤a i) (hist : EdgeSpan a K s h w)
    {x run last rad : ℝ} {j : ℕ} (xp : 0<x) (grain:x≤seed K) (jp:0<j) (total : mass x j=run)
    (cash : 2*last≤16*K*run) (lo : a (t-1)/(8*K)≤last) (hi:last≤8*K*a (t-1)) :
    sourceEdge a K s t (w++Motif.word (raw x) (fun _=>1) 0 j++[(last,rad)]) :=
  resetShape k1 (amp _) (lt_of_lt_of_le (by norm_num) (amp _)) xp grain jp total cash lo hi (hist.anchor amp)

lemma EdgeSpan.marker (k1:1≤K) (amp : ∀i,1/2≤a i) (rise : ∀i,a (i+1)≤K*a i)
    (hist : EdgeSpan a K s h w) {v d : ℝ} (lb:a h/2≤v) (ub:v≤2*a h) :
    sourceEdge a K s (h+1) (w++[(v,d)]) := by
  have positive i : 0<a i := lt_of_lt_of_le (by norm_num) (amp i)
  have cell : sourceEdge a K h (h+1) [(v,d)] := by
    simpa only [sourceEdge,Nat.add_sub_cancel] using (plainOne k1 (positive h) lb ub (d:=d))
  rcases hist.join k1 (fun i=>(positive i).le) rise (Or.inr ⟨Nat.lt_succ_self _,cell⟩) with ⟨eq,_⟩|ok
  · rcases hist with ⟨start,_⟩|⟨lt,_⟩ <;> omega
  · exact ok.2

end
end LogisticRenewal.PilotLedger.Snapshot

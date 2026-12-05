import LongTails.Proofs.SeparableLogisticIsotonic.ThermalWord
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
open OracleTemplate

lemma filtered (A c:ℝ) : let _:=Classical.propDecidable;envelope A c=((Finset.range (⌊A*c⌋₊+1)).filter (admissible A c)).sup id := by
  classical
  unfold envelope
  apply le_antisymm
  · apply Finset.sup_le;intro k hk
    split
    · next good=>exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨hk,good⟩)
    · exact Nat.zero_le _
  · apply Finset.sup_le;intro k hk
    obtain ⟨inside,good⟩:=Finset.mem_filter.mp hk
    have hi:=Finset.le_sup (f:=fun m=>if admissible A c m then m else 0) inside
    simpa only [ite_eq_left good,id_eq] using hi

lemma maximum {A c : ℝ} (ap : 0<A) (T : ℕ) (good : admissible A c T) : T≤envelope A c:=by
  classical
  obtain ⟨a,fit,all⟩:=good
  have pay:=all T le_rfl (fun _=>1/A) (fun _=>one_div_pos.mpr ap) monotone_const
  have each i (il : i<T) : 1/A≤contact (a i*(1/A)):=by
    obtain ⟨one,cap⟩:=fit i il
    have lo:=div_le_div_of_nonneg_right one ap.le
    have hi : a i/A≤1:=(div_le_one ap).mpr cap
    unfold contact;rw [←div_eq_mul_one_div]
    nlinarith only [mul_nonneg (show 0≤a i/A by positivity) (sub_nonneg.mpr hi),lo]
  have cnt:=Finset.sum_le_sum (s:=Finset.range T) (fun i hi=>each i (Finset.mem_range.mp hi))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←div_eq_mul_one_div] at cnt
  simp only [←div_eq_mul_one_div] at pay
  have bound : T≤⌊A*c⌋₊:=Nat.le_floor (by linarith only [(div_le_iff₀ ap).mp (cnt.trans pay),mul_comm A c])
  rw [filtered]
  apply Finset.le_sup (b:=T)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨a,fit,all⟩⟩

lemma entrance {p : Params} (D : Instance p) (yg : 0<p.γ) {h : ℝ} (hn : (p.n:ℝ)≤h) :
    let c:=(p.R/p.γ)^2
    let K:=⌈65536*((envelope (131072*h) c:ℝ)+1)+66*(p.n:ℝ)*c⌉₊
    ∃i≤K,h*loss D.val ((step D.val (h/p.R^2))^[i] 0)≤1/8 :=by
  intro c K
  have np : (0:ℝ)<p.n:=by exact_mod_cast p.n.pos
  have cp : 0≤c:=sq_nonneg _
  by_contra! fail
  obtain ⟨J,k,w,b,count,all⟩:=dataset D yg hn (K+1) (fun i il=>fail i (Nat.lt_succ_iff.mp il))
  have wle:=word k (fun j=>(b j).1) w J cp all
  have paid:=maximum (mul_pos (by norm_num : (0:ℝ)<131072) (np.trans_le hn)) (ends k J)
    ⟨fun i=>w (owner (ends k) i),fun i _=>(b _).2,wle⟩
  have enough : J≤ends k J:=by
    have h:=spacing (increasing k (fun j=>(b j).1)) 0 J;simpa [empty] using h
  have room : (J:ℝ)≤envelope (131072*h) c:=by exact_mod_cast enough.trans paid
  have cap : 65536*((envelope (131072*h) c:ℝ)+1)+66*(p.n:ℝ)*c≤K:=Nat.le_ceil _
  change (↑(K+1):ℝ)≤65536*((J:ℝ)+1)+66*(p.n:ℝ)*c at count
  push_cast at count;linarith only [room,cap,count]

theorem execute {p : Params} (D : Instance p) (yg : 0<p.γ) (ep : 0<p.ε) {h : ℝ} (hn : (p.n:ℝ)≤h)
    (O : Oracle (Point p) (Point p × Bool)) (law : spec.admissible p D O) :
    let c:=(p.R/p.γ)^2
    let η:=h/p.R^2
    let K:=⌈65536*((envelope (131072*h) c:ℝ)+1)+66*(p.n:ℝ)*c⌉₊+⌈32*c/(h*p.ε)⌉₊
    ∀(s : (gd p η).Seed) (ξ : (j:ℕ)→O.Seed j),loss D.val (OracleTemplate.execute O (gd p η) (fun _=>K) s ξ)≤p.ε :=by
  intro c η K s ξ
  obtain ⟨i,le,at_i⟩:=entrance D yg hn
  obtain ⟨yr,_⟩:=LongTails.Proofs.SeparableLogisticNormalization.rows_scaled D yg
  have hp : 0<h:=lt_of_lt_of_le (by exact_mod_cast p.n.pos : (0:ℝ)<p.n) hn
  have final:=LongTails.Proofs.SeparableLogisticStableTail.after D yr yg ep hp hn at_i
  change loss D.val ((step D.val η)^[⌈32*c/(h*p.ε)⌉₊] ((step D.val η)^[i] 0))≤p.ε at final
  rw [←Function.iterate_add_apply] at final
  rw [execute_stopped p D η O law K s ξ];apply stopped_reaches D.val η _ final
  dsimp only [K,c];omega
end
end LogisticRenewal.Thermal

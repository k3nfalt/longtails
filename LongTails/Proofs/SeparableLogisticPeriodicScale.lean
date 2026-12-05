import LongTails.Proofs.SeparableLogisticPeriodicHard

namespace LongTails.Proofs.SeparableLogisticPeriodicScale

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution SeparableLogisticPeriodicBank
open SeparableLogisticPeriodicSchedule SeparableLogisticPeriodicReplay

variable {T r:ℕ} {ι κ J:Type*} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq ι] [DecidableEq κ]

lemma past_scale {A:Type*} [DecidableEq A] (a:Fin T→ℝ) (row:Fin T→A) (t:Fin T) (i:A) (l:ℝ) :
    past (fun s=>l*a s) row t i=l*past a row t i := by
  unfold past;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro s _
  split <;> simp

noncomputable def rescale (S:Schedule T r ι κ) {l:ℝ} (hl:1≤l) : Schedule T r ι κ where
  a s:=l*S.a s
  row:=S.row
  marker j:=l*S.marker j
  site:=S.site
  when_:=S.when_
  epoch:=S.epoch
  nonneg s:=mul_nonneg (by linarith) (S.nonneg s)
  big j:=by nlinarith only [mul_le_mul hl (S.big j) (by norm_num) (by linarith : 0≤l)]
  epochs:=S.epochs
  fine:=S.fine
  coarse:=S.coarse
  fired t i hi j:=by rw [past_scale,S.fired t i hi j];split <;>simp

omit [Fintype ι] [DecidableEq ι] in
lemma table (x:ι→EuclideanSpace ℝ J) (w v:EuclideanSpace ℝ J) (a:Fin T→ℝ) (row:Fin T→ι) (l:ℝ) (t:Fin T) (i:ι) :
    base (fun j=>⟪l • w+(1-l) • v,x j⟫) (fun s=>l*a s) row (fun j k=>⟪x j,x k⟫) t i =
      l*base (fun j=>⟪w,x j⟫) a row (fun j k=>⟪x j,x k⟫) t i+(1-l)*⟪v,x i⟫ := by
  simp only [base];rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,mul_add,Finset.mul_sum]
  have cell s:(if s<t then l*a s*⟪x (row s),x i⟫ else 0)=l*(if s<t then a s*⟪x (row s),x i⟫ else 0) := by split <;>ring
  simp_rw [cell];ring

lemma log_growth {P l:ℝ} (hp:16≤P) (hl:1≤l) {a b s:ℝ} (base:20*Real.log P+b≤s) (reserve:20≤s-a) :
    20*Real.log (l*P)+b≤l*s+(1-l)*a := by
  have lp:0<l:=by linarith
  have pp:0<P:=by linarith
  rw [Real.log_mul lp.ne' pp.ne']
  nlinarith only [base,Real.log_le_sub_one_of_pos lp,mul_le_mul_of_nonneg_right reserve (show 0≤l-1 by linarith)]

lemma threshold {P:ℝ} (hp:16≤P) : 1≤Real.log P := by
  rw [←Real.exp_le_exp,Real.exp_log (by linarith)]
  linarith only [Real.exp_one_lt_d9,hp]

variable {S:Schedule T r ι κ} (Q:Bank S J)

noncomputable def bank (v:EuclideanSpace ℝ J)
    (odds:∀t,⟪v,Q.x (S.row t)⟫=Q.odds t) (small:∀i,⟪v,Q.x i⟫≤Real.log Q.P)
    (warm:8*(2/Q.B)*(‖Q.w‖+‖v‖)*(1+‖Q.U‖)≤Q.k) {l:ℝ} (hl:1≤l) :
    Bank (rescale S hl) J := by
  have lp:0<l:=by linarith
  have pp:0<Q.P:=lt_of_lt_of_le (by norm_num) Q.size
  have bp:0<Q.B:=lt_of_lt_of_le (by norm_num) Q.bp
  have pl:Q.P≤l*Q.P:=by nlinarith only [mul_le_mul_of_nonneg_right hl pp.le]
  refine { x:=Q.x,U:=Q.U,w:=l • Q.w+(1-l) • v,d:=Q.d,m:=Q.m,k:=Q.k,g:=Q.g,c:=Q.c,B:=l*Q.B,P:=l*Q.P,odds:=Q.odds
           gp:=Q.gp,cg:=Q.cg,cap:=Q.cap,unit:=Q.unit,one:=Q.one,dual:=Q.dual
           bp:=?_,kp:=Q.kp,count:=Q.count,warm:=?_,size:=Q.size.trans pl,um:=Q.um.trans pl
           dm:=fun i=>(Q.dm i).trans pl,labels:=Q.labels.trans pl,time:=Q.time.trans pl,mass:=?_
           hot:=?_,cold:=?_,dose:=?_,anchor:=?_,helper:=?_ }
  · nlinarith only [mul_le_mul hl Q.bp (by norm_num) lp.le]
  · have norm:‖l • Q.w+(1-l) • v‖≤l*(‖Q.w‖+‖v‖) := by
      have h:=norm_add_le (l • Q.w) ((1-l) • v)
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos lp,abs_of_nonpos (by linarith : 1-l≤0)] at h
      nlinarith only [h,norm_nonneg v]
    have hz:0≤8*(2/(l*Q.B))*(1+‖Q.U‖):=by positivity
    have est:=mul_le_mul_of_nonneg_left norm hz
    have eq:8*(2/(l*Q.B))*(1+‖Q.U‖)*(l*(‖Q.w‖+‖v‖))=8*(2/Q.B)*(‖Q.w‖+‖v‖)*(1+‖Q.U‖) := by field_simp
    linarith only [warm,est,eq,show 8*(2/(l*Q.B))*(1+‖Q.U‖)*‖l • Q.w+(1-l) • v‖=8*(2/(l*Q.B))*‖l • Q.w+(1-l) • v‖*(1+‖Q.U‖) by ring]
  · exact (Finset.mul_sum ..).symm.le.trans (mul_le_mul_of_nonneg_left Q.mass lp.le)
  · intro t
    rw [show base (fun j=>⟪l • Q.w+(1-l) • v,Q.x j⟫) (rescale S hl).a (rescale S hl).row
      (fun j k=>⟪Q.x j,Q.x k⟫) t ((rescale S hl).row t)=_ from table Q.x Q.w v S.a S.row l t (S.row t),Q.hot,odds]
    ring
  · intro t i ne
    change 20*Real.log (l*Q.P)+2≤base (fun j=>⟪l • Q.w+(1-l) • v,Q.x j⟫) (fun s=>l*S.a s) S.row _ t i
    rw [table]
    exact log_growth Q.size hl (Q.cold t i ne) (by linarith only [Q.cold t i ne,small i,threshold Q.size])
  · intro t
    change l*Q.B*Q.m (S.row t)*Real.sigmoid (-Q.odds t)=l*S.a t
    rw [←Q.dose t];ring
  · have grow:=log_growth Q.size hl (a:=0) Q.anchor (by linarith only [Q.anchor,threshold Q.size])
    linarith only [grow,show l*Q.B*((∑i,(Q.m i:ℝ))+Q.k+1)*Q.g^2/2=l*(Q.B*((∑i,(Q.m i:ℝ))+Q.k+1)*Q.g^2/2) by ring]
  · have grow:=log_growth Q.size hl (a:=0) Q.helper (by linarith only [Q.helper,threshold Q.size])
    change _≤l*Q.B*((Q.k:ℝ)-∑i,(Q.m i:ℝ))/2-∑s,l*S.a s
    rw [←Finset.mul_sum]
    nlinarith only [grow]

end LongTails.Proofs.SeparableLogisticPeriodicScale

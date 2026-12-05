import LongTails.Proofs.SeparableLogisticIsotonic.PoolJoin
namespace LogisticRenewal.Motif
noncomputable section
open LogisticRenewal.Weighted

lemma radix_geometry_budget (p d:ℕ→ℝ) (pp:∀i,0<p i) (dp:∀i,1/2≤d i) {G D m r:ℝ} (_gn:0≤G) (wide:1<r)
    (globalRoom:2*r*Real.sqrt G≤D) (four:4≤D) (mp:0<m) :
    ∀n:ℕ,0<n→∀s q:ℕ,∀C:ℝ, 0≤C→C≤G→tests p (pulseEnergy p d) s n C→
      (∀i<n,m≤p (s+i) ∧ p (s+i)≤r^(q:ℕ)*m) →
       ∃X:Grain p d s n,X.R.fee≤C+D+4*q+4:=by
  have rp:0<r:=zero_lt_one.trans wide
  let e:=pulseEnergy p d
  have dpos i:0<d i:=lt_of_lt_of_le (by norm_num) (dp i)
  have ep i:0<e i:=sq_pos_of_pos (mul_pos (pp _) (dpos _))
  have e4 i:(p i)^2≤4*e i:=by
    have h:=mul_le_mul_of_nonneg_left (dp i) (pp i).le
    have sq:=pow_le_pow_left₀ (mul_nonneg (pp i).le (by norm_num : 0≤(1/2:ℝ))) h 2
    dsimp only [e,pulseEnergy] at *;nlinarith only [sq]
  have cost i : (1/d i)^2≤4:=by
    have div:1/d i≤2:=(div_le_iff₀ (dpos _)).mpr (by linarith only [dp i])
    convert pow_le_pow_left₀ (one_div_nonneg.mpr (dpos _).le) div 2 using 1; norm_num
  intro n;induction n using Nat.strong_induction_on with
  | h n ih=>
    intro np s q C cn cg cert amp
    by_cases single:n=1
    · subst n;obtain ⟨X,costX⟩:=one_grain p d pp dpos s
      exact ⟨X,by rw [costX];linarith only [cost s,cn,four,Nat.cast_nonneg (α:=ℝ) q]⟩
    let N:=n-1
    have prev:0<N:=by dsimp [N];omega
    have totalN : N+1=n:=by dsimp [N];omega
    have smaller:N<n:=by omega
    obtain ⟨k,kp,kn,hp,old,tail⟩:=first_pool p e pp ep s prev
    let H:=height p e s k
    have past:tests p e s (N+1) C:=totalN.symm ▸ cert
    by_cases small : D*H<p (s+N)
    · have global':r*(2*Real.sqrt C)≤D:=by
        have root:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt cg) rp.le;linarith only [root,globalRoom]
      have oldE:=old_radix p e s N hp cn rp global' small past (old N le_rfl) (fun i=>(ep i).le) e4
      cases q with
      | zero=>
        have bot:=(amp 0 (by omega)).1
        have top:=(amp N smaller).2
        have halved:=oldE 0 prev
        norm_num only [pow_zero,one_mul] at top
        exfalso; nlinarith only [bot,top,halved,mul_pos (sub_pos.mpr wide) (mp.trans_le bot)]
      | succ q=>
        obtain ⟨X,fee⟩:=ih N smaller prev s q C cn cg (fun l hl=>cert _ (by omega)) (fun i hi=>
          ⟨(amp i (by omega)).1,(le_of_mul_le_mul_left (a:=r) (by
            have t:=(amp N smaller).2;rw [pow_succ] at t
            nlinarith only [oldE i hi,t]) rp)⟩)
        obtain ⟨Y,eq⟩:=X.append pp dpos
        rw [←totalN];refine ⟨Y,?_⟩
        rw [eq,Nat.cast_succ];linarith only [fee,cost (s+N)]
    · let l:=N-k
      have byparts : k+l=N:=by dsimp [l];omega
      have byparts':k+(l+1)=n:=by omega
      have room0 : p (s+N)≤D*H:=le_of_not_gt small
      let F:=(roll p s k)^2/roll e s k
      have ff:0≤F:=div_nonneg (sq_nonneg _) (roll_pos e ep _ kp).le
      have split:=strict_split p e pp ep s k l kp C (by simpa only [byparts,totalN] using cert) tail
      have core : C-F≤G:=(sub_le_self C ff).trans cg
      have lsm:l+1<n:=by omega
      obtain ⟨X,bx⟩:=ih k (by omega) kp s q C cn cg (fun j hj=>cert _ (by omega)) (fun i ii=>amp _ (by omega))
      obtain ⟨Z,bz⟩:=ih (l+1) lsm (Nat.zero_lt_succ _) (s+k) q (C-F) split.2 core split.1 (fun i ii=>by
        have a:=amp (k+i) (by omega);simpa only [Nat.add_assoc] using a)
      have xh:=grain_complete pp kp X (fun i il=>old i (il.trans kn))
      have tt:∀j≤l,roll e (s+k) j≤X.R.height*roll p (s+k) j:=fun j jl=>xh ▸ tail j jl
      obtain ⟨Y,yy⟩:=X.join pp dpos kp Z xh tt
      have ax : Z.R.mass/X.R.height≤C-F+D:=by
        rw [Z.mass,xh]
        apply final_room p e (s+k) l hp four split.1 (tail l le_rfl) ep e4
        left;simpa only [Nat.add_assoc,byparts] using room0
      rw [←byparts'];refine ⟨Y,?_⟩
      rw [yy,Recipe.fee]
      refine max_le bx ?_
      rw [X.mass,X.energy];change F+max 1 (max Z.R.fee (Z.R.mass/X.R.height))≤_
      have all : max 1 (max Z.R.fee (Z.R.mass/X.R.height))≤C-F+D+4*(q:ℝ)+4:=by
        apply max_le
        · have nn:=split.2;change 0≤C-F at nn
          linarith only [nn,four,Nat.cast_nonneg (α:=ℝ) q]
        · exact max_le bz (by linarith only [ax,Nat.cast_nonneg (α:=ℝ) q])
      linarith only [all]

lemma geometry_budget (p d:ℕ→ℝ) (pp:∀i,0<p i) (dp:∀i,1/2≤d i) {G D m:ℝ} (_gn:0≤G)
    (globalRoom:4*Real.sqrt G≤D) (four:4≤D) (mp:0<m) :
    ∀n:ℕ,0<n→∀s q:ℕ,∀C:ℝ, 0≤C→C≤G→tests p (pulseEnergy p d) s n C→
      (∀i<n,m≤p (s+i) ∧ p (s+i)≤2^(q:ℕ)*m) →
       ∃X:Grain p d s n,X.R.fee≤C+D+4*q+4:=
  radix_geometry_budget p d pp dp _gn (r:=2) (by norm_num) (by linarith only [globalRoom]) four mp

theorem arbitrary_geometry (p d:ℕ→ℝ) (pp:∀i,0<p i) (dp:∀i,1/2≤d i) {C m:ℝ} (cn:0≤C) (mp:0<m)
    (s n q:ℕ) (np:0<n) (src:tests p (pulseEnergy p d) s n C)
    (amp:∀i<n,m≤p (s+i) ∧ p (s+i)≤2^q*m):
    ∃G:Grain p d s n,Nonempty (Model G.R.word G.R.mass G.R.energy G.R.height (C+4*(1+Real.sqrt C)+4*q+4)):=by
  have non:=Real.sqrt_nonneg C
  obtain ⟨X,fee⟩:=geometry_budget p d pp dp cn (D:=4*(1+Real.sqrt C)) (by linarith) (by linarith) mp n np s q C cn le_rfl src amp
  exact ⟨X,Recipe.realize X.R X.valid fee⟩
end
end LogisticRenewal.Motif

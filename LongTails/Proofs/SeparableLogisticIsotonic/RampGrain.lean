import LongTails.Proofs.SeparableLogisticIsotonic.RampAngle
namespace LogisticRenewal.RampGrain
open Motif Weighted
noncomputable section

lemma square (p e:ℕ→ℝ) (pp:∀i,0<p i) (ep:∀i,0<e i) {s m N:ℕ} {C:ℝ}
    (src:tests p e s N C) (mn:m<N) : (roll p s m)^2≤C*roll e s m:=by
  by_cases emp:m=0
  · subst m;simp [roll]
  have sp:=roll_pos p pp s (Nat.pos_of_ne_zero emp)
  have vp:=roll_pos e ep s (Nat.pos_of_ne_zero emp)
  have t:=src m mn (fun _=>roll p s m/roll e s m) (fun _=>div_pos sp vp) monotone_const
  rw [test_const] at t
  have id:2*(roll p s m/roll e s m)*roll p s m-(roll p s m/roll e s m)^2*roll e s m=(roll p s m)^2/roll e s m:=by field_simp [vp.ne'];ring
  exact (div_le_iff₀ vp).mp (id ▸ t)

lemma preceding (p e:ℕ→ℝ) (pp:∀i,0<p i) (ep:∀i,0<e i) (e4:∀i,(p i)^2≤4*e i)
    {s N:ℕ} (more:0<N) {C H r D:ℝ} (cn:0≤C) (rp:1≤r) (big:128*r^2≤D) (hp:0<H)
    (src:tests p e s (N+1) C) (old:∀k≤N,roll e s k≤H*roll p s k)
    (step:p (s+N)≤r*p (s+(N-1))):roll p s N+p (s+N)≤(C+D)*H:=by
  let i:=N-1
  have eq:i+1=N:=by dsimp [i];omega
  have base(j:ℕ)(h:j≤N):roll p s j≤C*H:=by
    have k:=old_room p e s j hp (C:=C) (fun l hl=>src l (by omega)) (old _ h)
    exact (div_le_iff₀ hp).mp k
  by_cases stop:p (s+N)≤D*H
  · linarith only [base N le_rfl,stop]
  have sp:0≤roll p s i:=Finset.sum_nonneg fun j _=>(pp _).le
  have vn:0≤roll e s i:=Finset.sum_nonneg fun j _=>(ep _).le
  have pe:roll p s N=roll p s i+p (s+i):=eq ▸ Finset.sum_range_succ (f:=fun j=>p (s+j)) i
  have ee:roll e s N=roll e s i+e (s+i):=eq ▸ Finset.sum_range_succ (f:=fun j=>e (s+j)) i
  have slope:=old N le_rfl
  rw [ee,pe] at slope
  rw [pe]
  apply RampAngle.taper cn rp big sp (pp _) (pp _) vn (base _ (by omega))
    (square p e pp ep src (by omega)) (e4 _) slope step (le_of_not_ge stop)

lemma make (p d:ℕ→ℝ) (pp:∀i,0<p i) (dp:∀i,1/2≤d i) {r D:ℝ} (rp:1≤r) (big:128*r^2≤D)
    (jumps:∀i,p (i+1)≤r*p i) :
    ∀n:ℕ,0<n→∀s:ℕ,∀C:ℝ,0≤C→tests p (pulseEnergy p d) s n C→∃X:Grain p d s n,X.R.fee≤C+D+4:=by
  let e:=pulseEnergy p d
  have dpos i:0<d i:=lt_of_lt_of_le (by norm_num) (dp i)
  have ep i:0<e i:=sq_pos_of_pos (mul_pos (pp _) (dpos _))
  have e4 i:(p i)^2≤4*e i:=by
    have h:=mul_le_mul_of_nonneg_left (dp i) (pp i).le
    have sq:=pow_le_pow_left₀ (mul_nonneg (pp i).le (by norm_num:0≤(1/2:ℝ))) h 2
    dsimp only [e,pulseEnergy] at *;nlinarith only [sq]
  have D4:4≤D:=by nlinarith only [big,rp,sq_nonneg (r-1)]
  intro n;induction n using Nat.strong_induction_on with
  | h n ih=>
    intro np s C cn cert
    by_cases single:n=1
    · subst n;obtain ⟨X,costX⟩:=one_grain p d pp dpos s
      have cap:1/d s≤2:=(div_le_iff₀ (dpos _)).mpr (by linarith only [dp s])
      refine ⟨X,?_⟩;rw [costX];nlinarith only [pow_le_pow_left₀ (one_div_nonneg.mpr (dpos _).le) cap 2,cn,D4]
    let N:=n-1
    have prev:0<N:=by dsimp [N];omega
    have totalN:N+1=n:=by dsimp [N];omega
    obtain ⟨k,kp,kn,hp,old,tail⟩:=first_pool p e pp ep s prev
    let H:=height p e s k
    let F:=(roll p s k)^2/roll e s k
    let l:=N-k
    have byparts:k+l=N:=by dsimp [l];omega
    have byparts':k+(l+1)=n:=by omega
    have split:=strict_split p e pp ep s k l kp C (by simpa only [byparts,totalN] using cert) tail
    obtain ⟨X,bx⟩:=ih k (by omega) kp s C cn (fun j hj=>cert _ (by omega))
    obtain ⟨Z,bz⟩:=ih (l+1) (by omega) (Nat.zero_lt_succ _) (s+k) (C-F) split.2 split.1
    have xh:=grain_complete pp kp X (fun i il=>old i (il.trans kn))
    have tt:∀j≤l,roll e (s+k) j≤X.R.height*roll p (s+k) j:=fun j jl=>xh ▸ tail j jl
    obtain ⟨Y,yy⟩:=X.join pp dpos kp Z xh tt
    have jump:p (s+N)≤r*p (s+(N-1)):=by simpa only [show s+(N-1)+1=s+N by omega] using jumps (s+(N-1))
    have raw:=preceding p e pp ep e4 prev cn rp big hp (totalN.symm ▸ cert) old jump
    have Fh:F*H=roll p s k:=by dsimp only [F,H,height];field_simp [(roll_pos p pp s kp).ne',(roll_pos e ep s kp).ne']
    have add:roll p s N+p (s+N)=roll p s k+Z.R.mass:=by rw [Z.mass,←roll_add, byparts',←totalN];exact (Finset.sum_range_succ (f:=fun i=>p (s+i)) N).symm
    have ax: Z.R.mass/X.R.height≤C-F+D:=by rw [xh];apply (div_le_iff₀ hp).mpr; dsimp only [H] at Fh;linarith only [raw,add,Fh]
    rw [←byparts'];refine ⟨Y,?_⟩
    rw [yy,Recipe.fee];refine max_le bx ?_
    rw [X.mass,X.energy];change F+max 1 (max Z.R.fee (Z.R.mass/X.R.height))≤_
    have non:=split.2;change 0≤C-F at non
    have all: max 1 (max Z.R.fee (Z.R.mass/X.R.height))≤C-F+D+4:=by
      apply max_le (by linarith only [non,D4]);exact max_le bz (by linarith only [ax])
    linarith only [all]
lemma bank (p d:ℕ→ℝ) (pp:∀i,0<p i) (dp:∀i,1/2≤d i) {r D:ℝ} (rp:1≤r) (big:128*r^2≤D)
    (jumps:∀i,p (i+1)≤r*p i) {n s:ℕ} (np:0<n) {C:ℝ} (cn:0≤C)
    (src:tests p (pulseEnergy p d) s n C) : Nonempty (FiniteBank p d s n (C+D+4)):=by
  obtain ⟨X,fee⟩:=make p d pp dp rp big jumps n np s C cn src
  exact bank_of_model p d s n np ⟨X,Recipe.realize X.R X.valid fee⟩

end
end LogisticRenewal.RampGrain

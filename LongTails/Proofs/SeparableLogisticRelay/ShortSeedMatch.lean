import LongTails.Proofs.SeparableLogisticRelay.ShortWarmPerturb
import LongTails.Proofs.SeparableLogisticRelay.ShortSeedGeometry

namespace LogisticUniformCollision.ShortSeed

open Param Real Set

lemma aligned {N c δ B x:ℝ} (n:10^8≤N) (dp:0<δ) (thin:1000*N*δ≤1)
    (b:2048*N≤B) (margin:10^8≤c*δ) (site:|x|≤16) :
    let f:=frame N c δ B x;let g:=frame N c δ B 0
    Matching f g (1/B) :=by
  intro f g
  have np:0<N:=by linarith only [n]
  have bp:0<B:=by linarith only [n,b]
  have z:|(0:ℝ)|≤16:=by norm_num
  obtain ⟨F,_,th,_,_⟩:=geometry n dp thin b site margin
  obtain ⟨G,_,th0,_,_⟩:=geometry n dp thin b z margin
  change LowGeometry f at F;change LowGeometry g at G
  have same:f.a=g.a:=rfl
  have ap:0<f.a:=by linarith only [F.axial.1]
  have one:0≤1/B:=by positivity
  have eq:(f.θ-g.θ)*(B*(f.a*N))= -x:=by dsimp only [f,g,frame,angle,Frame.a];field_simp [np.ne',bp.ne',show 1-δ≠0 from ap.ne'];ring
  have ext:1≤f.a*N:=by nlinarith only [mul_le_mul_of_nonneg_right F.axial.1 np.le,n]
  have mass:16≤f.a*N:=by nlinarith only [mul_le_mul_of_nonneg_right F.axial.1 np.le,n]
  have dif:|f.θ-g.θ|≤1/B:=by
    have u:=congrArg abs eq
    rw [abs_mul,abs_of_pos (mul_pos bp (mul_pos ap np)),abs_neg] at u
    rw [le_div_iff₀ bp]
    by_contra! no
    nlinarith only [mul_lt_mul_of_pos_right no (mul_pos ap np),u,site,mass]
  have bb:f.b-g.b=f.θ-g.θ:=by dsimp only [Frame.b,f,g,frame];ring
  have dd:f.d-g.d=f.a*(f.θ-g.θ):=by dsimp only [Frame.d,Frame.a,f,g,frame];ring
  have kd:f.K-g.K=f.θ-g.θ:=by dsimp only [Frame.K,f,g,frame];ring
  have ad:|f.d-g.d|≤1/B:=by rw [dd,abs_mul,abs_of_pos ap];exact (mul_le_mul F.axial.2 dif (abs_nonneg _) zero_le_one).trans (by simp)
  have bd:|f.b-g.b|≤1/B:=bb ▸ dif
  have div:|(f.b-g.b)/f.a|≤2*(1/B):=by
    rw [abs_div,abs_of_pos ap,div_le_iff₀ ap]
    nlinarith only [bd,one,mul_le_mul_of_nonneg_right F.axial.1 one]
  have kk:(f.K+f.b/f.a)-(g.K+g.b/g.a)=(f.θ-g.θ)+(f.b-g.b)/f.a:=by rw [←same,sub_div,←kd];ring
  have tilt:|(f.K+f.b/f.a)-(g.K+g.b/g.a)|≤3*(1/B):=by rw [kk];apply (abs_add_le ..).trans;linarith only [dif,div]
  let den:=c-2/δ
  have deneq:den*δ=c*δ-2:=by dsimp only [den];field_simp [dp.ne']
  have positive:0<den:=by by_contra! no;nlinarith only [deneq,margin,mul_nonpos_of_nonpos_of_nonneg no dp.le]
  have ss:(f.s-g.s)*den=(f.θ-g.θ)*(18+f.θ+g.θ):=by
    change (((1+f.θ+8)^2/den)-((1+g.θ+8)^2/den))*den=_
    rw [sub_mul,div_mul_cancel₀ _ positive.ne',div_mul_cancel₀ _ positive.ne'];ring
  have wt:|18+f.θ+g.θ|≤20:=by rw [abs_le];constructor <;> linarith only [th.1,th.2,th0.1,th0.2]
  have uv:=congrArg abs ss
  rw [abs_mul,abs_of_pos positive,abs_mul] at uv
  have sh:|f.s-g.s|≤δ*(1/B):=by
    apply (mul_le_mul_iff_left₀ positive).mp
    have rd:=mul_le_mul dif wt (abs_nonneg _) one
    nlinarith only [rd,uv,mul_le_mul_of_nonneg_right (show 20≤den*δ by linarith only [deneq,margin]) one]
  exact ⟨same,rfl,bd,ad,tilt,sh⟩

end LogisticUniformCollision.ShortSeed

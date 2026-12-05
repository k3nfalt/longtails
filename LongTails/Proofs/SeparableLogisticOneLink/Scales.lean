import LongTails.Proofs.SeparableLogisticNestedPair.BurnScale
import LongTails.Proofs.SeparableLogisticNestedPair.FiveTiming

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkScale
noncomputable section

def factor (N j:ℝ):ℕ:=BurnScale.factor (Real.sqrt (N*j))
def slope (N j y z:ℝ):ℝ:=32*(factor N j:ℝ)/(47*N-8+8*(y+z))

lemma coprime (N:ℤ) (j:ℝ) (od:Odd N):IsCoprime (47*N-8) (factor (N:ℝ) j:ℤ):=by
  have k:IsCoprime (47*N-8) 2:=by
    obtain ⟨k,hk⟩:=od
    exact ⟨1,-47*k-19,by rw [hk];ring⟩
  dsimp only [factor,BurnScale.factor]
  push_cast
  exact k.pow_right

lemma resources {N j y z:ℝ} (Nbig:100≤N) (jp:0<j) (js:j≤N)
    (mj:(10:ℝ)^100≤N*j) (ys:y∈Set.Icc (0:ℝ) (1/64)) (zs:z∈Set.Icc (0:ℝ) (1/64)):
    let M:ℝ:=factor N j
    let V:=slope N j y z
    let b:=V/j
    0<V ∧ V≤1/100 ∧ (32:ℝ)*M/(47*N-8+8*(y+z))=V ∧
    512*M≤N ∧ V*b*N≤1/(10:ℝ)^100 ∧
    1/(64*(10:ℝ)^100)≤b^2*(N*j) :=by
  intro M V b
  have np:0<N:=by linarith
  let x:=Real.sqrt (N*j)
  have xp:0<x:=Real.sqrt_pos.mpr (mul_pos np jp)
  have xx:x^2=N*j:=Real.sq_sqrt (mul_nonneg np.le jp.le)
  have big:(10:ℝ)^50≤x:=by nlinarith only [mj,xx,xp]
  have xm:x≤N:=by nlinarith only [xx,mul_le_mul_of_nonneg_left js np.le,xp,np]
  obtain ⟨mp,lo,up,_⟩:=BurnScale.bounds (show 100≤x by linarith only [big])
  change 1≤M at mp
  change x/10^50≤2*M at lo
  change M≤max 1 (x/10^50) at up
  rw [max_eq_right (by linarith only [big] : (1:ℝ)≤x/10^50)] at up
  have dp:0<47*N-8+8*(y+z):=by linarith only [ys.1,zs.1,Nbig]
  have a:32*N≤47*N-8+8*(y+z):=by linarith only [ys.1,zs.1,Nbig]
  have e:47*N-8+8*(y+z)≤128*N:=by linarith only [ys.2,zs.2,Nbig]
  have vp:0<V:=div_pos (by positivity [mp] : 0<32*M) dp
  have val:V*(47*N-8+8*(y+z))=32*M:=by
    change (32*M/_)*_=32*M
    exact div_mul_cancel₀ _ dp.ne'
  have u:V*N≤M:=by nlinarith only [mul_le_mul_of_nonneg_left a vp.le,val]
  have l:M≤4*(V*N):=by nlinarith only [mul_le_mul_of_nonneg_left e vp.le,val]
  have uu:(V*N)^2≤(x/10^50)^2:=pow_le_pow_left₀ (mul_nonneg vp.le np.le) (u.trans up) 2
  have ll:(x/10^50)^2≤(8*(V*N))^2:=pow_le_pow_left₀ (by positivity) (by linarith only [lo,l]) 2
  have bv:b*j=V:=div_mul_cancel₀ _ jp.ne'
  have d0:V*b*N≤1/(10:ℝ)^100:=by
    apply (mul_le_mul_iff_left₀ (mul_pos np jp)).mp
    calc
      _ = (V*N)^2 := by linear_combination V*N^2*bv
      _ ≤ _ := by nlinarith only [uu,xx]
  have b0:1/(64*(10:ℝ)^100)≤b^2*(N*j):=by
    apply (mul_le_mul_iff_left₀ (mul_pos np jp)).mp
    calc
      _ ≤ (V*N)^2 := by nlinarith only [ll,xx]
      _ = _ := by linear_combination -(b*j+V)*N^2*bv
  have vcap:V≤1/100:=by
    apply (mul_le_mul_iff_left₀ np).mp
    linarith only [u,up,xm,np]
  exact ⟨vp,vcap,rfl,by linarith only [up,xm,xp],d0,b0⟩

lemma actualHeat {δ N j y z L:ℝ} (np:100≤N) (jp:1≤j) (js:j≤N)
    (mj:(10:ℝ)^100≤N*j) (ys:y∈Set.Icc (0:ℝ) (1/64)) (zs:z∈Set.Icc (0:ℝ) (1/64))
    (dp:0<δ) (tiny:δ≤1/10^7) (cal:δ*(107*N+1)=1) (scale:(1:ℝ)/10^9≤L):
    let _ρ:=SeparableLogisticThreeSampleTime.tail δ 16384
    let τ:=SeparableLogisticThreeSampleTime.noise δ 16384
    let m:=SeparableLogisticMixedPivots.lower δ (SeparableLogisticThreeSampleTime.pairs δ 16384)
    let V:=slope N j y z
    let b:=V/j
    let Q:=(10:ℝ)^150*N^2*j
    64/Q≤b^2*m/8192 ∧ 12*V*b≤L*τ ∧ 16/Q≤L*τ ∧ 512*(factor N j:ℝ)*8*δ≤1 :=by
  intro ρ τ m V b Q
  have jpos:0<j:=by linarith
  have npos:0<N:=by linarith
  have a:=resources np jpos js mj ys zs
  change 0<V ∧ _ at a
  have b1 : V*b*N≤1/10^100:=a.2.2.2.2.1
  have b2 : 1/(64*(10:ℝ)^100)≤b^2*(N*j):=a.2.2.2.2.2
  have tl:1/10^31≤ρ:=Shooting.tailFloor dp tiny
  have tN:(1:ℝ)/10^49≤L*τ*N:=by
    have dN:(1:ℝ)/108≤δ*N:=by nlinarith only [cal,tiny]
    have cross :=mul_le_mul tl dN (by norm_num : (0:ℝ)≤1/108) (by linarith only [tl]:0≤ρ)
    have l :=mul_le_mul scale cross (by norm_num) (by linarith only [scale]:0≤L)
    change 1/10^49≤L*(ρ*δ/2^20)*N
    nlinarith only [l]
  have mN:(1:ℝ)/10^34≤m*N:=by
    have dN:(1:ℝ)/108≤δ*N:=by nlinarith only [cal,tiny]
    have l:=mul_le_mul tl dN (by norm_num : (0:ℝ)≤1/108) (by linarith only [tl]:0≤ρ)
    change 1/10^34≤ρ*δ/3*N
    nlinarith only [l]
  have qp:0<Q:=by dsimp [Q];positivity
  refine ⟨?_,?_,?_,?_⟩
  · rw [div_le_iff₀ qp]
    have h:=mul_le_mul b2 mN (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg npos.le jpos.le))
    dsimp only [Q];nlinarith only [h]
  · apply (mul_le_mul_iff_left₀ npos).mp
    linarith only [b1,tN]
  · rw [div_le_iff₀ qp]
    have bnd:=mul_le_mul tN mj (by norm_num) (by linarith only [tN]:0≤L*τ*N)
    dsimp only [Q];nlinarith only [bnd]
  · nlinarith only [mul_le_mul_of_nonneg_right a.2.2.2.1 dp.le,cal,dp]

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkScale

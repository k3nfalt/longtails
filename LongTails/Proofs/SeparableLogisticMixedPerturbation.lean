import LongTails.Proofs.SeparableLogisticMixedEpoch

namespace LongTails.Proofs.SeparableLogisticMixedPerturbation

open SeparableLogisticMixedEpoch

def shape (a b k r : ℝ) : Frame := ⟨a,b,k,r*(1+b+k*(1+a))^2⟩

lemma prod_bound {u u' v v' A B C D : ℝ} (hu : |u| ≤ A) (hv : |v'| ≤ B)
    (du : |u-u'| ≤ C) (dv : |v-v'| ≤ D) :
    |u*v-u'*v'| ≤ A*D+B*C := by
  rw [show u*v-u'*v'=u*(v-v')+v'*(u-u') by ring]
  exact (abs_add_le ..).trans <| add_le_add
    (by rw [abs_mul];exact mul_le_mul hu dv (abs_nonneg _) ((abs_nonneg _).trans hu))
    (by rw [abs_mul];exact mul_le_mul hv du (abs_nonneg _) ((abs_nonneg _).trans hv))

lemma shape_lip {a b k b' k' r δ D : ℝ} (ha : a = 1-δ)
    (hp : 0 < δ) (hd : δ ≤ 1/1000) (hD : 0 ≤ D) (hr₀ : 0 ≤ r) (hr₁ : r ≤ δ/2)
    (hb : |b| ≤ 1) (hb' : |b'| ≤ 1) (hk : |k| ≤ 8) (hk' : |k'| ≤ 8)
    (db : |b-b'| ≤ δ^2*D) (dk : |k-k'| ≤ δ*D) :
    let f := shape a b k r
    let g := shape a b' k' r
    |f.s-g.s| ≤ 54*δ^2*D ∧ |f.z-g.z| ≤ 88*δ^2*D ∧ |f.d-g.d| ≤ 3*δ^2*D := by
  intro f g
  let P (B K : ℝ) := 1+B+K*(1+a)
  have aa : |a| ≤ 1 := abs_le.mpr ⟨by linarith only [ha,hd],by linarith only [ha,hp]⟩
  have ap : |1+a| ≤ 2 := (abs_add_le ..).trans (by rw [abs_one];linarith only [aa])
  have pm (B K : ℝ) (Bbox : |B| ≤ 1) (Kbox : |K| ≤ 8) : |P B K| ≤ 18 := by
    dsimp only [P]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have hh := mul_le_mul Kbox ap (abs_nonneg _) (by norm_num)
    have ii := abs_add_le (1:ℝ) B
    rw [abs_one] at ii
    linarith only [hh,ii,Bbox]
  have md : |1-a^2| ≤ 2*δ := by
    have aa' := abs_le.mp aa
    rw [ha]
    apply abs_le.mpr
    constructor <;> nlinarith only [mul_nonneg hp.le (by linarith only [hd] : 0 ≤ 1-δ),sq_nonneg δ,hp]
  have sqd : δ^2 ≤ δ := by nlinarith only [mul_nonneg hp.le (by linarith only [hd] : 0 ≤ 1-δ)]
  have dp : |P b k - P b' k'| ≤ 3*δ*D := by
    rw [show P b k-P b' k'=(b-b')+(k-k')*(1+a) by dsimp only [P];ring]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have hh := mul_le_mul dk ap (abs_nonneg _) (mul_nonneg hp.le hD)
    nlinarith only [db,hh,mul_le_mul_of_nonneg_right sqd hD]
  have psq := prod_bound (pm b k hb hk) (pm b' k' hb' hk') dp dp
  have bsq := prod_bound hb hb' db db
  have ksq := prod_bound hk hk' dk dk
  have ds : |f.s-g.s| ≤ 54*δ^2*D := by
    change |r*P b k^2-r*P b' k'^2| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg hr₀]
    simp only [← sq] at psq
    have hi := mul_le_mul hr₁ psq (abs_nonneg _) (by positivity)
    convert hi using 1
    ring
  refine ⟨ds, ?_, ?_⟩
  · change |(b^2+k^2*(1-a^2)+f.s)-(b'^2+k'^2*(1-a^2)+g.s)| ≤ _
    rw [show (b^2+k^2*(1-a^2)+f.s)-(b'^2+k'^2*(1-a^2)+g.s)=
      ((b*b-b'*b')+(k*k-k'*k')*(1-a^2))+(f.s-g.s) by ring]
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) ds).trans
    rw [abs_mul]
    have q := mul_le_mul ksq md (abs_nonneg _) (by positivity)
    nlinarith only [bsq,q]
  · change |a*b-k*(1-a^2)-(a*b'-k'*(1-a^2))| ≤ _
    rw [show a*b-k*(1-a^2)-(a*b'-k'*(1-a^2))=a*(b-b')-(k-k')*(1-a^2) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul]
    have q := mul_le_mul dk md (abs_nonneg _) (by positivity)
    have j := mul_le_mul aa db (abs_nonneg _) (by norm_num)
    nlinarith only [q,j]

end LongTails.Proofs.SeparableLogisticMixedPerturbation

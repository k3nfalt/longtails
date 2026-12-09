import LongTails.Algorithms.BatchedOrderFrame
import Mathlib.Data.List.GetD

open OracleTemplate

namespace LongTails.Algorithms.BatchedOrderSampling

open LongTails.Setups.BatchedOrderConvex

def reserve {Q U : Type} {k : ℕ} : (n : ℕ) → QueryPlan (Option Q) Reply U k →
    QueryPlan (Option Q) Reply U (k + n)
  | 0, plan => plan
  | n+1, plan => .ask none (fun _ => reserve n plan)

def batch {Q : Type} (b : ℕ) (q : Q) : QueryPlan (Option Q) Reply Bool (1 + b) :=
  reserve b (.ask (some q) (fun r => .done (r.getD false)))

def majority {m : ℕ} (votes : Fin m → Bool) : Bool :=
  decide (m ≤ 2 * (Finset.univ.filter (fun j => votes j)).card)

def vote {Q : Type} (b m : ℕ) (q : Q) : QueryPlan (Option Q) Reply Bool ((1 + b) * m) :=
  QueryPlan.map (fun bits => majority (m := m) (fun i => bits.getD i.val false))
    (QueryPlan.traverse m (fun _ => batch b q))

def expand {Q W J U : Type} (b m : ℕ) (pair : W → Q) (jitter : ℕ → J) :
    {k : ℕ} → ℕ → QueryPlan W (J × Bool) U k →
      QueryPlan (Option Q) Reply U (((1 + b)*m)*k)
  | _, _, .done u => .done u
  | _+1, t, .ask q next =>
    QueryPlan.bind (vote b m (pair q)) (fun bit => expand b m pair jitter (t+1) (next (jitter t,bit)))

end LongTails.Algorithms.BatchedOrderSampling

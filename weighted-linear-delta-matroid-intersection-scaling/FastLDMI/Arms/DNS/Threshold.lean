import FastLDMI.Arms.DNS.Cover
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # One charged trial

Both tests are run, sharing the row index. The low-degree test gets
the updated index from the high-degree test. Its output is used when
the latter finds no side. The iteration order is the local axis list.
-/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}
variable [DecidableEq K]


def trialRate (k : ℕ) := 200000000*(k+1)

def priceAttempt (k a : ℕ) := 5000*(tariff k a+(k+1)*(ceiling a+1))

theorem assessment (k a m : ℕ)
    {p q r t y z₁ z₂ z₃ z₄ : ℕ}
    (x : p+z₂ ≤ z₁+4+(expense k (3*a+1)+20)*m)
    (d : q+z₃ ≤ z₂+200+priceAttempt k a*m)
    (e : r+z₄ ≤ z₃+200+priceAttempt k a*m)
    (v : t ≤ 13+41*m) (w : y ≤ 100+5000*(a+1)*m) :
    p+q+t+y+r+50+z₄ ≤ z₁+trialRate k*(a+1)*(m+1) := by
  have aux : 4+(expense k (3*a+1)+20)*m + 2*(200+priceAttempt k a*m)+
      (13+41*m)+(100+5000*(a+1)*m)+50 ≤ trialRate k*(a+1)*(m+1) := by
    unfold expense priceAttempt tariff ceiling trialRate
    ring_nf
    omega
  omega

def trialFee := steps [.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
    .mul,.add,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,
    .read,.write,.write,.write,.write,.write,.write,.write,.write]

def threshold (B : Matrix V V K) (mate : V → V) (v : V) (a : ℕ)
    (l : List V) (T : Seg V) : Proposal V :=
  let z := gather B a l T
  let adj := z.result.2
  let p := Search.attempt (highOps B mate adj a) (ceiling a) l z.result.1
  let r := sources adj a v l
  let f := breadth r.result (row mate adj) a l
  let q := Search.attempt (lowOps B r.result f.result mate adj a) (ceiling a) l p.result.1
  ⟨(q.result.1,priority p.result.2 q.result.2),z.time+p.time+r.time+f.time+q.time+trialFee⟩

structure Threshold (h : V → V) (B : Matrix V V K) (xs : List V) (k : ℕ) (s : Finset V)
    (a : ℕ) (T : Seg V) (p : Proposal V) : Prop where
  index : Index B xs k s p.result.1
  detects : Detect h B s a p.result.2
  time : p.time+reserve xs k p.result.1 ≤ reserve xs k T + trialRate k*(a+1)*(s.card+1)

theorem threshold_ok (u : Partners h s mate) (w : Whole h s) (b : Alt B) (p : v ∈ s)
    (g : Index B xs k s T) (e : l.toFinset = s) (n : l.Nodup) (a : ℕ) :
    Threshold h B xs k s a T (threshold B mate v a l T) := by
  let z := gather B a l T
  let adj := z.result.2
  have hit := g.gather a (l := l) (fun i y => e ▸ List.mem_toFinset.mpr y)
  have t : Cached B s a adj := fun _ q => hit.cached _ (List.mem_toFinset.mp (e.symm ▸ q))
  have y := high_supplies xs k u w t
  obtain ⟨v₁,t₁⟩ := Search.attempt_ok y hit.index e n
  let r := sources adj a v l
  let f := breadth r.result (row mate adj) a l
  have j : Roots B s a r.result := sources_ok t p e
  obtain ⟨c,d⟩ := (sparse_rows j u w b t).breadth e n
  have m := low_supplies xs k c b u w t j.bound
  obtain ⟨v₂,t₂⟩ := Search.attempt_ok m v₁.index e n
  refine ⟨v₂.index,detection j c b w v₁.outcome v₂.outcome,?_⟩
  rw [← e,List.toFinset_card_of_nodup n]
  exact assessment k a l.length hit.time t₁ t₂ (sources_time adj a v l) d

end FastLDMI.Arms.DNS

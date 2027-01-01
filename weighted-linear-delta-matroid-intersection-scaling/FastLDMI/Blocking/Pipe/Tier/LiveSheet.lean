import FastLDMI.Blocking.Pipe.Tier.SameGroup

/-! Physical low-rank product identity for every live row, including columns that will later be retired. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

variable {s : Latch (Fin N)}
variable {V D₁ D₂ : Finset (Fin N)} {z₄ : Physical N K}
  {sheet : Sheet N} {items : List (Record N K)}

variable {a c : Fin N} 
  (e₀ : Meeting sheet S ll b n p items u v g A B k q z₀ X)
  (d₀ : Drawn g A S ll X u v (sheetRaw sheet z₀) l₀ r₀ P i j)
  (w : Region g A S (zones (ll++[X])) s V)
  (τ : Turn A s V (occupied ll S P u v i j) p q z₀ z₁ pkt)
namespace Change
include e₀ d₀ w τ

theorem entry (e : Route.Dual (sheetRaw sheet z₀) S P l₀ r₀ Z)
    (l : a ∈ domain (S \ P) (idle P ll)) (y : Live (sheetRaw sheet z₀) Z S (domain S ll) P a)
    (h : c ∈ domain (S \ P) (idle P ll) \ S) :
    sheetRaw sheet z₀ c a + difference sheet (domain (S \ P) (idle P ll)) S pkt a c =
      sheetRaw sheet z₁ c a := by
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  obtain ⟨Y,m,r⟩ := label_iff.mp ((mem_union.mp u).resolve_left (fun t => v (sdiff_subset t)))
  have n := (mem_idle.mp m).1
  have k := e₀.visit.now
  rw [k.entry n r y.mem e₀.values e₀.layout e₀.stock,Route.link]
  split
  next b =>
    rw [internal e₀ d₀ w τ m r b,add_zero]
    exact (k.zero_tail n r ((Group.via (k.limit n) _).mp b).1 z₁).symm
  next b =>
    rw [base e₀ d₀ τ l m r,←Carry.external d₀ w τ e y l m r b]
    exact ((status e₀ d₀ w τ e).same _ l y _ h).symm

theorem monotone (e : Route.Dual (sheetRaw sheet z₀) S P l₀ r₀ Z)
    (l : a ∈ domain (S \ P) (idle P ll)) (y : Live (sheetRaw sheet z₀) Z S (domain S ll) P a) :
    ∀ c, c < a → difference sheet (domain (S \ P) (idle P ll)) S pkt a c = 0 := by
  intro c b
  by_cases h : c ∈ domain (S \ P) (idle P ll) \ S
  · have t := entry e₀ d₀ w τ e l y h
    rw [e₀.visit.now.active.upper _ c a b.le,zero_add,
      e₀.visit.now.active.upper _ c a b.le] at t
    exact t
  exact absent h


end Change

end
end FastLDMI.Blocking.Tree.Tier

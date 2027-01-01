import FastLDMI.Global.Slate.Pointer

/-! # The opacity interface of a single paid formation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Slate
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Depot.Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}

    {R₀ R₁ : Register V W K} {p : Plan V W K}
    {S : Finset ℕ} {raw : W → V} {X' : Matrix W V K}


open Delivery

abbrev Solver (K : Type) := ∀ n, Heavy.Solver (Fin n) K

def Works (N γ : ℕ) (solver : Solver K) :=
  ∀ n, 0 < n → n ≤ N → Heavy.Solves (solver n) γ

def insertGift (p : Plan V W K) (R : Register V W K) (t : Gift V W K) := do
  let y ← ref t.up
  let z ← ref t.down
  let c ← ref t.child
  let pair ← Pulse.join y z
  let item ← ref (Item.mk c (some pair))
  let h ← ref p.root
  let n ← ref p.n
  let r ← record R h n (some item)
  Pulse.join y r

theorem insertGift_ok (p : Plan V W K) (R : Register V W K) (t : Gift V W K) :
    (insertGift p R t).Ensures (· = (t.up, change R p.root p.n (some (save t)))) 35 :=
  ⟨rfl,le_rfl⟩

def emitAt (v : Axis V) (ω : Axis W) (solver : Solver K)
    (p : Plan V W K) (D : List (W → K)) (R : Register V W K) := do
  let n ← ref p.n
  let f ← ref p.sizes
  let w ← ref p.sheet
  let x ← ref w.x
  let q ← ref x.q
  let h ← ref p.root
  let Z ← load v q h f R
  let t ← Clay.accept (fin p.n) v ω (solver p.n) w D Z
  insertGift p R t

def emitter (v : Axis V) (ω : Axis W) (solver : Solver K) :
    Feed.Emitter (Plan V W K) W K (Register V W K) := fun t R => do
  let p ← Pulse.fst t
  let D ← Pulse.snd t
  emitAt v ω solver p D R

def packet (d : Depot.Grid V W) (P : Input V K) (F : Matrix W V K)
    (p : Plan V W K) : Feed.Packet (Plan V W K) W K :=
  (p,packets P F d.real p.sheet.e p.sheet.side)

def price (N γ H n m : ℕ) := 80+31*N+Clay.price N γ H n m

def Built (γ H : ℕ) (S : Finset ℕ) (d : Depot.Grid V W) (C : Finset V)
    (h j : V) (pool : List W) (x : Bed V K) (φ : V → K) (l : ℤ)
    (X : Info V K) (R : Register V W K) (out : Stage W K × Register V W K) :=
  ∃ (Y : Info V K) (t : Gift V W K),
    Layer γ H S C h j d.real d.owner pool x φ l X Y t ∧
    out = (t.up, change R h C.card (some (save t)))

variable (a₀ : Prepared v γ d C h x φ l₀ p)
include a₀

theorem Prepared.width :
    p.sheet.side.length = C.card - (part C x.m p.child).card := by
  rw [rim_length a₀.data.span a₀.data.rim,a₀.data.top,a₀.data.scope]

theorem Prepared.good : Good γ C h d.real p.sheet := a₀.data.toGood

theorem Prepared.best : Spoke.Top C x.m p.child := by
  have w := a₀.data.best
  rw [a₀.data.scope,a₀.data.top] at w;exact w

theorem Prepared.positive (b : Branch P (inside C) h q M l₀ φ x L) : 0 < p.n := by
  rw [a₀.amount];exact card_pos.mpr ⟨_,b.center⟩

end
end FastLDMI.Global.Slate

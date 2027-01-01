import FastLDMI.Blocking.Pipe.Scalar.SweepStep

/-! Initialize every array with scalar copies and sweep in reverse order. At return, the balance law holds for every vertex. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {choice other : Option (Fin n)} {offer : Bid n}

variable {α₀ α₁ : Sweep n}

def clone (f : Fin n → Y) := tabulate (Bound.given n) (fun i => Result.mk (f i) fetch1)

theorem clone_eq (f : Fin n → Y) :
    clone f = ⟨f,3+n*4⟩ :=
  MM.tabulate_uniform (Bound.given n) f fetch1

def loadCash (p h : CursorMap n) : Result (Sweep n) :=
  let x := clone p
  let y := clone h
  let z := alloc n (none : Option (Fin n))
  let d := alloc n 0
  let v := alloc n 0
  ⟨⟨x.value,y.value,z.value,d.value,v.value,none⟩,
    2*callWith 1+3*callWith 2+x.cost+y.cost+z.cost+d.cost+v.cost+produce 6⟩

def sweep (A : Readout n I K) (F U : Finset (Fin n)) (m : ℕ) (p h : CursorMap n) :
    Result (Sweep n) :=
  let z := loadCash p h
  let v := lane n false
  let t := stride (down A F U m) v.value z.value
  ⟨t.value,2*callWith 2+z.cost+v.cost+callWith 3+t.cost+produce 1⟩

def Complete (A : Readout n I K) (F U : Finset (Fin n)) (m : ℕ) (p h : CursorMap n)
    (q : Sweep n) := Inward A F U m p h univ q

theorem sweep_ok (d : Below p) : Complete A F U m p h (sweep A F U m p h).value := by
  have t : Inward A F U m p h ∅ (loadCash p h).value := by
    constructor <;> simp [loadCash,clone_eq,flow]
  exact downward (inv:=Inward A F U m p h) (step:=down A F U m)
    (fun i _ _ a g => g.next a d) _ t

theorem Complete.atIndex (g : Complete A F U m p h α₀) (i : Fin n) :
    Mail A F U i m (p i) (α₀.pos i) (α₀.links i) (α₀.out i) (α₀.spent i) α₀.pick :=
  Inward.valid g i (mem_univ _)

theorem Complete.balanced (g : Complete A F U m p h α₀) :
    Balanced α₀.links h α₀.spent α₀.out := by
  intro i
  exact (Inward.cash g i).symm.trans (Inward.settled g i (mem_univ _))

theorem Complete.earlier (g : Complete A F U m p h α₀) (a : Below p) : earlier α₀.links :=
  fun i _ d => (g.atIndex i).below (a i) d

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar

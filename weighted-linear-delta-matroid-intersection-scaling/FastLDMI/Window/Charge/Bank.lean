import FastLDMI.Window.Charge.Split

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree.Match Arms.Dag MM Blocking.Emit Star Scan Polar Polar.Port Arbor
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {t : Finset V} {x y : Store V K} {D E : Data V K}
  {f : V → K} {z : Trace V} {w l : List V}

/-!
# A view with paid scalar matrix reads

Both the old and the new owner and source arrays are direct.
Matrix entries can have pending transformations, whose cost is
charged on every query.
-/

structure Bank (V K : Type) where
  hub : V → V
  c : V → K
  cell : V → V → Result K

structure Bank.Serves (b : Bank V K) (D : Data V K) (κ : ℕ) : Prop where
  hub : b.hub = D.hub
  source : b.c = D.c
  value : ∀ i j, (b.cell i j).value = D.B i j
  cost : ∀ i j, (b.cell i j).cost ≤ κ

namespace Bank
variable (b e : Bank V K) (z : Trace V) (f : V → K) (i : V)

def sample (j : V) : Result K :=
  ⟨if z.on i then (if i = j then 1 else 0) + (if i = e.hub j then f j else 0) else 0,
    steps [.read,.read,.read,.jump,.read,.read,.jump,.write,.read,.read,.read,.jump,
      .read,.read,.read,.write,.read,.read,.add,.write]⟩

def previous (a : Option V) (j : V) : Result K :=
  match a with
  | none => ⟨b.c j,steps [.read,.jump,.read,.read,.read,.write]⟩
  | some k =>
    let g := e.cell k j
    ⟨if z.on j then 0 else g.value,
      g.cost + steps [.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,.write]⟩

def terminal (p : Bool) (j : V) : Result K :=
  let u := if p then b.previous e z (z.via i) j else e.sample z f i j
  ⟨u.value,u.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.write]⟩

def fetch : Access Bool V K
  | inl _,inl _ => ⟨0,steps [.read,.jump,.read,.jump,.write]⟩
  | inl p,inr j =>
    let q := b.terminal e z f i p (pointer b.hub j)
    ⟨q.value,q.cost+steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.write,
      .read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩
  | inr j,inl p =>
    let q := b.terminal e z f i p (pointer b.hub j)
    ⟨-q.value,q.cost+steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.write,
      .read,.read,.read,.read,.read,.read,.read,.jump,.add,.write]⟩
  | inr j,inr k =>
    let q := b.cell (pointer b.hub j) (pointer b.hub k)
    ⟨-q.value,q.cost+steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.write,
      .read,.jump,.read,.read,.read,.write,.read,.read,.read,.jump,.add,.write]⟩

end Bank

end
end FastLDMI.Gliding

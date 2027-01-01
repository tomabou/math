import FastLDMI.Window.Charge.Seek

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree.Match Arms.Dag MM Blocking.Emit Star Scan Polar Polar.Port Arbor
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {t : Finset V} {x y : Store V K} {D E : Data V K}
  {f : V → K} {z : Trace V} {w l : List V}

/-! # Reading the next grant with an explicit scalar cost -/

abbrev Sheets (V : Type) := Option (List V × List V)

structure Clerk (V K : Type) where
  past : Bank V K
  now : Bank V K
  value : V → K
  sheets : V → Sheets V

inductive Filing (x : Store V K) (t : Finset V) : H V → Sheets (H V) → Prop
  | same {i} (n : sealedHere x i) : Filing x t i none
  | burst {h y f a w l} (m : x.m h = h) (b : below x h = some (y,f))
      (major : ∀ j ∈ w, (display (release x) t).hub j = a)
      (all : ∀ j, j ∈ w ++ l ↔ (display x t).hub j = inl h)
      (clear : (w ++ l).Nodup) : Filing x t (inl h) (some (w,l))

structure Clerk.Accurate (q : Clerk (H V) K) (x : Store V K) (t : Finset V) (κ : ℕ) : Prop where
  past : q.past.Serves (display x t) κ
  now : q.now.Serves (display (release x) t) κ
  value : q.value = drift x
  file : ∀ i, q.past.hub i = i → Filing x t i (q.sheets i)

namespace Clerk
variable [DecidableEq K]

def issue (q : Clerk V K) (z : Trace V) (i : V) : Result (List V) :=
  match q.sheets (q.past.hub i) with
  | none => ⟨[i,z.target i],steps [.read,.read,.read,.read,.read,.read,.read,.jump,
      .read,.read,.read,.read,.write,.write,.write,.write,.write,.write,.write]⟩
  | some (w,l) =>
    let g := seek q.now q.past z q.value i w l
    ⟨g.value,g.cost+steps [.read,.read,.read,.read,.read,.read,.read,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩

def charge (κ : ℕ) : Sheets V → ℕ
  | none => 19
  | some (w,l) => toll κ w.length l.length + 21

def side : Sheets V → ℕ
  | none => 0
  | some (_,l) => l.length

end Clerk

end
end FastLDMI.Gliding

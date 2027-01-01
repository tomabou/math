import FastLDMI.Tier.Small.Drop

/-! # One probe slot and a single sparse row on the padded grid -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Small
open Arbor Traverse Stream Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


def attach (e : V ≃ Fin m) (s : Traverse.Entry V K) (u : Fin n) (A : Sq K (m+n)) := do
  let v ← ref s.item
  let b ← ref v.hub
  let σ ← ref e.toFun
  let h ← read σ b
  let i ← ref (Fin.castAdd n h)
  let j ← other m u
  let d ← ref (1 : K)
  Rectangular.paint A i j d

def source (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) := do
  let b ← ref s.origin
  let σ ← ref e.toFun
  let h ← read σ b
  ref (Fin.castAdd n h)

def padded (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) :=
  tab (ordinal (m+n)) (Stream.cellAt e s)

section
omit [Fintype V] [DecidableEq V]

theorem attach_val (e : V ≃ Fin m) (s : Traverse.Entry V K) (u : Fin n) (A : Sq K (m+n)) :
    (attach e s u A).val = Material.paint A (Pending.link K (e s.item.hub) u) := rfl

theorem attach_time (e : V ≃ Fin m) (s : Traverse.Entry V K) (u : Fin n) (A : Sq K (m+n)) :
    (attach e s u A).time = 78 := rfl

omit [Field K] in
theorem source_val (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (source n e s).val = Fin.castAdd n (e s.origin) := rfl

omit [Field K] in
theorem source_time (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (source n e s).time = 9 := rfl

theorem padded_val (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (padded n e s).val = Stream.spread n e s := by
  rw [padded,tab_val]
  exact funext (cellAt_val e s)

theorem padded_time (n : ℕ) (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (padded n e s).time ≤ 4+(m+n)*60 := by
  simpa only [ordinal_len] using tab_le (ordinal (m+n)) (cellAt_time e s)

end

def action (e : V ≃ Fin m) (s : Traverse.Entry V K) (u : Fin n) (A : Sq K (m+n)) :=
  Instruction.apply (Material.paint A (Pending.link K (e s.item.hub) u)) (gate n e s)

theorem tick_eq (r : Axis V) (e : V ≃ Fin m) (c : s.frame = none)
    (w u : Fin n) (A : Sq K (m+n)) :
    applyList A (tick r e s w u) = applyList (action e s u A) (drops r n e s) := by
  rw [tick,beginCode,c]
  rfl

end
end FastLDMI.Tier.Small

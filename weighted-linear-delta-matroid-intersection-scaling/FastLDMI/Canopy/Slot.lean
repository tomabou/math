import FastLDMI.Canopy.Route

/-! # The two parity centers and the slots of the split branches -/
open Finset LDMI
namespace FastLDMI.Harvest
variable {W : Type} [DecidableEq W] {k m : ℕ}

structure Slot (W : Type) (k : ℕ) where
  even : W
  odd : W
  key : Fin k → W
  decode : W → Option (Fin k)
  first : decode even = none
  last : decode odd = none
  apart : even ≠ odd
  lookup : ∀ a e, decode e = some a ↔ key a = e

namespace Slot
variable (d : Slot W k) {a b : Fin k} {e : W}

omit [DecidableEq W]
@[simp] theorem read (a : Fin k) : d.decode (d.key a) = some a :=
  (d.lookup a _).mpr rfl

theorem injective : Function.Injective d.key :=
  fun _ _ h => Option.some.inj ((d.read _).symm.trans ((congrArg d.decode h).trans (d.read _)))

@[simp] theorem key_eq (a b : Fin k) : d.key a = d.key b ↔ a = b := d.injective.eq_iff

@[simp] theorem ne_even (a : Fin k) : d.key a ≠ d.even := by
  intro h; have := (d.lookup a _).mpr h; rw [d.first] at this; contradiction

@[simp] theorem ne_odd (a : Fin k) : d.key a ≠ d.odd := by
  intro h; have := (d.lookup a _).mpr h; rw [d.last] at this; contradiction

def center (p : Bool) := if p then d.odd else d.even

@[simp] theorem center_read (p : Bool) : d.decode (d.center p) = none := by
  cases p <;> simp [center,d.first,d.last]

def resolve (p : Bool) (i : Fin (k+1)) := if h : i.val < k then d.key ⟨_,h⟩ else d.center p

@[simp] theorem resolve_last (p : Bool) : d.resolve p (Fin.last k) = d.center p := by
  simp [resolve]

@[simp] theorem resolve_key (p : Bool) (i : Fin k) : d.resolve p i.castSucc = d.key i := by
  simp [resolve]

theorem resolve_eq (p : Bool) (i : Fin (k+1)) :
    d.resolve p i = d.key a ↔ i = a.castSucc := by
  cases i using Fin.lastCases
  · have n : Fin.last k ≠ a.castSucc := by intro t; have := congrArg Fin.val t; simp at this; omega
    cases p <;> simp [center,Ne.symm (d.ne_even _),Ne.symm (d.ne_odd _),n]
  simp

section
variable [DecidableEq W]

def edges : Finset W := insert d.odd (univ.image d.key)
def verts : Finset W := insert d.even d.edges

@[simp] theorem mem_keys (e : W) :
    e ∈ univ.image d.key ↔ ∃ i, d.decode e = some i := by simp [d.lookup]

@[simp] theorem even_out : d.even ∉ d.edges := by simp [edges,d.apart]

@[simp] theorem odd_in : d.odd ∈ d.edges := mem_insert_self _ _

@[simp] theorem event_in (a : Fin k) : d.key a ∈ d.edges :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))

theorem classify (u : e ∈ d.edges) : e = d.odd ∨ ∃ i, e = d.key i := by
  simpa [edges,eq_comm] using u

@[simp] theorem event_live (a : Fin k) : d.key a ∈ d.verts :=
  mem_insert_of_mem (d.event_in _)

@[simp] theorem center_in (p : Bool) : d.center p ∈ d.verts := by
  cases p <;> simp [center,verts]

@[simp] theorem resolve_in (p : Bool) (i : Fin (k+1)) : d.resolve p i ∈ d.verts := by
  unfold resolve; split <;> simp

end

def ofBound (h : k+2 ≤ m) : Slot (Fin m) k where
  even := ⟨k+1,by omega⟩
  odd := ⟨k,by omega⟩
  key i := ⟨i.val,by omega⟩
  decode e := if h : e.val < k then some ⟨e.val,h⟩ else none
  first := by simp
  last := by simp
  apart := by simp
  lookup := by
    intro i e; split
    · simp [Fin.ext_iff,eq_comm]
    next q =>
      have t : i.val ≠ e.val := by omega
      simp [Fin.ext_iff,t]

end Slot
end FastLDMI.Harvest

import GMP.Panels.RegistryRows
import Mathlib.Logic.Equiv.Basic

/-!
# A bijection from logical to physical colors

The larger historical list keeps its physical name. When the request
specifies the other logical name as survivor, we exchange two images
in the bijection and the corresponding two inverse images.
-/

namespace GMP.Panels.Registry

open GMP.Cost GMP.Structures.Mutations Colors UMP.Root

abbrev Palette := Array ℕ × Array ℕ
abbrev State (S : Type) := (Palette × Store) × S

variable {n : ℕ} {u : Front (Fin n)} {i j : Fin n} {φ : Equiv.Perm (Fin n)} {a : Palette}

def physical (φ : Equiv.Perm (Fin n)) (u : Front (Fin n)) : Front (Fin n) :=
  ⟨u.keep,fun i => φ (u.tint i)⟩

theorem phys_width (φ : Equiv.Perm (Fin n)) (u : Front (Fin n)) (i : Fin n) :
    (physical φ u).width i = u.width i := by
  simp [Front.width,Front.fiber,physical]

theorem phys_relabel (φ : Equiv.Perm (Fin n)) (u : Front (Fin n)) :
    (physical φ u).relabel = u.relabel := by simp only [Front.relabel,phys_width]

theorem phys_join (φ : Equiv.Perm (Fin n)) (u : Front (Fin n)) (i j : Fin n) :
    (physical φ u).join i j = physical φ (u.join i j) := by
  unfold physical Front.join
  congr
  funext x
  simp [merge,apply_ite φ]

def flip (φ : Equiv.Perm (Fin n)) (i j : Fin n) :=
  (Equiv.swap i j).trans φ

theorem phys_other (φ : Equiv.Perm (Fin n)) (u : Front (Fin n)) (i j : Fin n) :
    (physical φ u).join j i = physical (flip φ (u.tint i) (u.tint j)) (u.join i j) := by
  rw [phys_join]
  unfold physical flip Front.join
  congr
  funext x
  by_cases e : u.tint x = u.tint j
  · simp [merge,e]
  by_cases g : u.tint x = u.tint i
  · simp [merge,g,show u.tint i ≠ u.tint j by rwa [← g]]
  simp [merge,e,g,Equiv.swap_apply_of_ne_of_ne]

structure Palette.Fits (φ : Equiv.Perm (Fin n)) (a : Palette) : Prop where
  forward : a.1.size = n
  reverse : a.2.size = n
  label : ∀ i, a.1[i.val]? = some (φ i).val
  back : ∀ i, a.2[i.val]? = some (φ.symm i).val

def swapValues (a : Palette) (i j x y : ℕ) : Palette :=
  ((a.1.setIfInBounds i y).setIfInBounds j x,
   (a.2.setIfInBounds x j).setIfInBounds y i)

theorem swapped {a : Array ℕ} {φ : Equiv.Perm (Fin n)}
    (size : a.size = n) (ok : ∀ i, a[i.val]? = some (φ i).val) (i j k : Fin n) :
    ((a.setIfInBounds i.val (φ j).val).setIfInBounds j.val (φ i).val)[k.val]? =
      some (φ (Equiv.swap i j k)).val := by
  by_cases e : k = j
  · subst k
    simp [size]
  have diff := Fin.val_injective.ne (Ne.symm e)
  by_cases g : k = i
  · subst k
    simp [size,diff]
  simp [diff,Fin.val_injective.ne (Ne.symm g),ok,Equiv.swap_apply_of_ne_of_ne g e]

theorem Palette.Fits.swap (ok : Palette.Fits φ a) (i j : Fin n) :
    Palette.Fits (flip φ i j) (swapValues a i.val j.val (φ i).val (φ j).val) := by
  refine ⟨by simp [swapValues,ok.forward],by simp [swapValues,ok.reverse],
    fun k => swapped ok.forward ok.label i j k,?_⟩
  intro k
  have h := swapped ok.reverse ok.back (φ i) (φ j) k
  simp only [Equiv.symm_apply_apply] at h
  unfold swapValues
  dsimp only
  rw [h]
  by_cases e : k = φ j
  · subst k
    simp [flip]
  by_cases g : k = φ i
  · subst k
    simp [flip]
  have gi : φ.symm k ≠ i := by simpa using (φ.symm.injective.ne g)
  have ej : φ.symm k ≠ j := by simpa using (φ.symm.injective.ne e)
  simp [flip,Equiv.swap_apply_of_ne_of_ne g e,Equiv.swap_apply_of_ne_of_ne gi ej]

end GMP.Panels.Registry

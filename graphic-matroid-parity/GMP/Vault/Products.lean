import GMP.Vault.Choices
import GMP.Queries.Channels.Column

/-! # The parity of the eight by eight scalar comparisons -/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


open Ranks.Port (result)
open GMP.Console (sheet)
open Tracks (Badge)

variable {S : Type} {F : Thick.Device W Data} {fee : ℕ → ℕ} {u : State F}
  {book : Bundle F} {front : Static W} {a : S} {l r : Query}

open Anchor (Tuple tokens Within)
open Tracks (Pairs)
open Channels (contacts)
variable {pos : ℕ → ℕ} {u₀ v₀ a₀ : Tracks.Rays} {x₀ y₀ : Bit}

def meet (pos : ℕ → ℕ) (u v : Tracks.Rays) :=
  contacts ((tokens 3 u).map pos) ((tokens 3 v).map pos)

def totalAt (pos : ℕ → ℕ) (u : Tracks.Rays) (v : Depth.Pair) :=
  contacts ((tokens 3 u).map pos) ((tokens 4 v).map pos)

theorem meet_eq (pos : ℕ → ℕ) (u v : Tracks.Rays) :
    meet pos u v = Cords.both pos u.1 v + Cords.both pos u.2 v := by
  change contacts ((tokens 2 u.1 ++ tokens 2 u.2).map pos) _ = _
  rw [List.map_append,Channels.contacts_left]
  rfl

theorem padded (pos : ℕ → ℕ) (u : Tracks.Rays) (n : ℕ) : meet pos u (blank n) = 0 := by
  rw [meet_eq,blank,Cords.split_columns,Cords.split_columns]
  simp only [Cords.padded,add_zero]

theorem split (pos : ℕ → ℕ) (u x y : Tracks.Rays) :
    totalAt pos u (x,y) = meet pos u x + meet pos u y := by
  change contacts _ ((tokens 3 x ++ tokens 3 y).map pos) = _
  simp only [meet,contacts,Tour.query,List.map_append,List.sum_append]

theorem chosen (l : j ≠ 1 → meet pos u₀ v₀ = x₀)
    (s : j ≠ 0 → meet pos u₀ a₀ = y₀) (n : ℕ) :
    totalAt pos u₀ (choose (n,j,v₀,a₀)) =
      if j = 0 then x₀ else if j = 1 then y₀ else x₀+y₀ := by
  change totalAt pos u₀
    ((if j = 1 then blank n else v₀ : Tracks.Rays),
      (if j = 0 then blank n else a₀ : Tracks.Rays)) = _
  rw [split]
  by_cases z : j = 0
  · subst j
    simp [padded,l]
  by_cases o : j = 1
  · subst j
    simp [padded,s]
  simp [o,z,l o,s z]

theorem joined (pos : ℕ → ℕ) (u : Tracks.Rays) (n : ℕ) :
    totalAt pos u (blank n,blank n) = 0 := by rw [split,padded,add_zero]
end GMP.Vault

import GMP.Vault.Products
import GMP.Depth.Answer

/-! # Token bounds of corrected and private columns -/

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

def Fits (n m : ℕ) (v : Tracks.Rays) := Within 3 v (Tour.room n m)

theorem blank_fits (n m : ℕ) : Fits n m (blank n) :=
  Cords.pair_fits (Cords.dummy _ _) (Cords.dummy _ _)

theorem pair_fits (l : Fits n m u₀) (r : Fits n m v₀) :
    Within 4 (u₀,v₀) (Tour.room n m) := by
  intro i hi
  change i ∈ tokens 3 u₀ ++ tokens 3 v₀ at hi
  exact (List.mem_append.mp hi).elim (l i) (r i)

theorem choose_fits (l : Fits n m u₀) (r : Fits n m v₀) (j : ℕ) :
    Within 4 (choose (n,j,u₀,v₀)) (Tour.room n m) := by
  refine pair_fits (u₀ := if j = 1 then blank n else u₀)
    (v₀ := if j = 0 then blank n else v₀) ?_ ?_
  · split <;> [exact blank_fits _ _; exact l]
  split <;> [exact blank_fits _ _; exact r]

theorem convey_fits {f : Bands.Filter} {v : Depth.Pair}
    (l : f.2.1 ≤ GMP.Shell.Meta.numRows n m) (r : f.2.2 ≤ GMP.Shell.Meta.numRows n m)
    (q : Within 4 v (Tour.room n m)) :
    Depth.Fits n m (Bounds.length n m) (convey (n,f,v)) := by
  rw [convey]
  split
  · exact ⟨by dsimp [Bounds.length]; omega,by dsimp [Bounds.length]; omega,
      pair_fits (blank_fits _ _) (blank_fits _ _)⟩
  exact ⟨by dsimp [Bounds.length]; omega,by dsimp [Bounds.length]; omega,q⟩

theorem column_fits {f : Bands.Filter} {x y : Four}
    (l : f.2.1 ≤ GMP.Shell.Meta.numRows n m) (r : f.2.2 ≤ GMP.Shell.Meta.numRows n m)
    (a : Fits n m (raw (n,x))) (b : Fits n m (raw (n,y))) :
    Depth.Fits n m (Bounds.length n m) (column ((n,j,f),x,y)) :=
  convey_fits l r (choose_fits a b j)
end GMP.Vault

import GMP.Vault.Calendar

/-! # Agreement on old pivot cells and row coordinates -/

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

variable {total : Thick.Total F F.cost} {rate : Formulas W c}
  {ℓ ℓ' : Tracks.Ledger G} {w : Tracks.Badge} {signal : Request}
  {U U' : Thresholds.Journal} {out : Depth.Choice} {H : ℕ}
variable {u' : State F} {ids : Array ℕ}

theorem Agrees.row (same : Agrees u u' t) (le : i ≤ t) : page u' i = page u i := by
  funext w
  simp only [page,value,GMP.Vault.row,view,same.1,same.2 i le]

theorem Agrees.mark (same : Agrees u u' t) (le : i ≤ t) (z : Axis.Pair) :
    signals F u'.1.2 u'.2.2.1 i z = signals F u.1.2 u.2.2.1 i z := by
  simp only [signals,same.1,same.2 i le]

theorem follows (old : Thresholds.Listed n H ℓ.time U (read u))
    (now : Thresholds.Listed n H ℓ'.time U' (read u'))
    (same : Agrees u u' ℓ.time) (step : ℓ.Goes ℓ' ids)
    (past : Thresholds.Follows H ℓ.time U U')
    (top_eq : ∀ t < ℓ.time, ∀ d < H, top u' H t d = top u H t d) :
    Depth.Calendar.Follows H (calendar u ℓ U) (calendar u' ℓ' U') ids := by
  refine ⟨step,past,fun _ hi => same.row hi,?_⟩
  intro i hi t ht j hj
  change wrote u' i t j = wrote u i t j
  rw [recorded now,recorded old,top_eq t ht _ hj,same.mark hi]

def fixed (F : Thick.Device W Data) (y : Bundle F) (S : Plugs.Record) (r : ℕ)
    (side : Bool) (i : ℕ) :=
  answer F y i (contact (S,side,r))

theorem page_eq (u : State F) (i : ℕ) (w : Badge) :
    page u i w = raw (u.2.2.1,fixed F u.1.2 u.2.2.2.2 w.1 true i) := rfl

theorem response_eq (u : State F) (i j : ℕ) (r : Request) :
    let a := Console.select (Console.sheet u.1.1.2.2.2,u.2.2.2.1,j,r)
    response u i j r = column ((u.2.2.1,a.1,Bands.pass a),
      fixed F u.1.2 u.2.2.2.2 r.1.2.1 false i,fixed F u.1.2 u.2.2.2.2 r.1.2.2 false i) := rfl

end GMP.Vault

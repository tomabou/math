import GMP.Queries.Tracks.Date

/-!
# Issuing all color-bit queries for either block

The geometric identity is required only on the rows that can be
queried. No assertion about excluded contacts enters the proof.
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
variable {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

open GMP.Panels (Front)
open GMP.Shell.Meta (numRows)
open Posts (HoldsRow Permitted ArrayOf Includes)
open Classes (Table Ban)
variable {ℓ : ℕ} {g : Table Badge} {v : Front (Fin (numRows n m))} {ban : Ban}
  {a0 : ArrayOf Badge} {Z : System E}

variable {cfg : Batch p Z G ℓ e} {x : Date cfg} {k : ℕ} {z : StoreOf E}

def Acts (x : Date cfg) (v : Front (Fin (numRows n m))) (g : Table Badge) (y : E)
    (r : GMP.Panels.Dispatch.Request) (k : ℕ) (f : Badge → Bit) :=
  k < 2*ℓ ∧ ∃ ρ, ∀ j < 2*span n, ∃ w, Fits n m (Bounds.length n m) w ∧
    Port.result (p.run (y,k*(2*span n)+j,r)) y w (p.rate (width n)) ∧
    ∀ i, Permitted v r.2.2 i → ∀ u, HoldsRow g k i u →
      Classes.gate ρ j f u = Value x.history w (k*(2*span n)+j) u

theorem lane {k j : ℕ} (ok : k < 2*ℓ) (hi : j < 2*span n) :
    k*(2*span n)+j < (board n m ℓ).C :=
  (Keys.Index.addr_limit hi k).trans_le (Nat.mul_le_mul_right _ ok)

theorem issued (lo : x.base.Refines v)
    (env : x.history.Present (wall ℓ) (span n) D) (table : x.labels a0)
    (service : Acts x v (Classes.table blank a0) y r k f) :
    Posts.Posted x.site v (status n m ℓ x.history.time y ids D) a0 r k f := by
  obtain ⟨width',ρ,w⟩ := service
  refine ⟨ρ,?_⟩
  intro j hj
  change j < 2*span n at hj
  let c := k*(2*span n)+j
  let P := allowed (span n) (Classes.table blank a0) v r.2.2 c
  have adm : Admitted x.history e (board n m ℓ).C (Bounds.length n m) P :=
    (x.admit _ table).allowed lo
  obtain ⟨small,le⟩ := reach cfg.sizes
  obtain ⟨z,sz,val,answer⟩ := w j hj
  refine ⟨P,eligible,?_⟩
  apply query (r := r) (y := y) (ids := ids) (p := p) (f := Classes.gate ρ j f)
    env.sees (clock_bound _) adm (Bounds.length_ge n m) small (lane width' hj) le val sz
  intro u hu
  obtain ⟨i,ok,h⟩ := allowed.same hj hu
  exact answer _ ok u h

variable {a₁ : Posts.Marks Badge}

def Calls (x : Date cfg) (v : Front (Fin (numRows n m))) (g : Table Badge)
    (y : E) (r : GMP.Panels.Dispatch.Request) (a : Posts.Marks Badge) :=
  ∀ b, Acts x v g y r (Posts.block r b) (a b)

theorem requests (lo : x.base.Refines v)
    (env : x.history.Present (wall ℓ) (span n) D) (table : x.labels a0)
    (a : Calls x v (Classes.table blank a0) y r a₁) :
    Posts.Requests x.site v (status n m ℓ x.history.time y ids D) a0 r a₁ :=
  ⟨fun b => issued lo env table (a b)⟩

end GMP.Queries.Tracks

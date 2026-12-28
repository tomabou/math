import GMP.Thresholds.Sites

/-! # Every accessible opening date of the current search -/

namespace GMP.Queries.Thresholds

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item Cuts)
open Keys (Bit)
open Ranks (Port CutAt)
open GMP.Panels.Dispatch (Request)
open Levels Channels
open Tracks (Badge Pairs Signal Sides Ledger Source Memory span)

variable {n m Q bits d b h L t i j x H : ℕ} {G : Instance (Fin n) (Fin m)}
  {D : Data} {a : Times} {R E V : Type}
  {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
  {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

variable {U U' : Journal} {K : Book} {read : E → Book}
variable {C : ℕ} {vr : View Bit read} {q : V → Epoch G} {s s' : V}
open Schedule (Picture ViewAt Relevant)

open GMP.Panels (Front)
open GMP.Shell.Meta (numRows)
open Posts (HoldsRow Permitted ArrayOf Includes)
open Classes (Table Ban)
open Tracks (width wall blank)
variable {k : ℕ} {g : Table Badge} {v v' : Front (Fin (numRows n m))} {ban : Ban}
  {a₀ : ArrayOf Badge} {Z : Tracks.System E}
variable {cfg : Batch p vr Z G k b} {stage : Date cfg}
open Tracks (allowed)

def Acts (stage : Date cfg) (v : Front (Fin (numRows n m))) (g : Table Badge)
    (y : E) (r : GMP.Panels.Dispatch.Request) (d : ℕ) (f : Badge → Bit) :=
  d < 2*(2*k+1) ∧ ∃ ρ, ∀ j < 2*span n, ∃ w,
    Tracks.Fits n m (Bounds.length n m) w ∧
    Port.result (p.run (y,d*(2*span n)+j,r)) y w (p.rate (width n)) ∧
    ∀ i ≤ stage.history.time,
      let c := d*(2*span n)+j
      Represents (cuts (frameFor n m k b).C (k+1) (stage.history,stage.pages) i)
        c (Bounds.length n m) (stage.history.pos i) w
        (allowed (span n) g v r.2.2 c) (Classes.gate ρ j f)

theorem issued (lo : stage.base.Refines v)
    (env : stage.history.Present (wall (2*k+1)) (span n) D) (table : stage.labels a₀)
    (act : Acts stage v (Classes.table blank a₀) y r d f) :
    Posts.Posted stage.site v (status n m k b stage.history.time y ids D) a₀ r d f := by
  obtain ⟨slot,ρ,call⟩ := act
  refine ⟨ρ,?_⟩
  intro j hj
  change j < 2*span n at hj
  let c := d*(2*span n)+j
  let P := allowed (span n) (Classes.table blank a₀) v r.2.2 c
  have ok : InRange n m k b P := fun z h => stage.admit a₀ table z
    (Tracks.all.lower lo (Tracks.allowed.all h))
  obtain ⟨w,fit,paid,receive⟩ := call j hj
  have lc : c < (frameFor n m k b).C := Tracks.lane (m := m) slot hj
  refine ⟨P,Tracks.eligible,runs vr p env.sees ok,Classes.gate ρ j f,rfl,?_⟩
  intro i hi
  exact reply vr env.sees (Tracks.clock_bound _) ok (Bounds.length_ge n m)
    cfg.sizes.fits.params.span lc cfg.sizes.fits.params.channels paid fit hi.1 (receive _ hi.1)

theorem requests (lo : stage.base.Refines v)
    (env : stage.history.Present (wall (2*k+1)) (span n) D) (table : stage.labels a₀)
    {F : Posts.Marks Badge}
    (act : ∀ j, Acts stage v (Classes.table blank a₀) y r (Posts.block r j) (F j)) :
    Posts.Requests stage.site v (status n m k b stage.history.time y ids D) a₀ r F :=
  ⟨fun j => issued lo env table (act j)⟩

end GMP.Queries.Thresholds

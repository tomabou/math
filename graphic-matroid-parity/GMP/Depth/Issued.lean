import GMP.Depth.Advance

/-! # Delivering the two simultaneous search certificates -/

namespace GMP.Queries.Depth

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

open Thresholds (Book Journal level Follows Listed)
open Ranks (RowAt ColAt)
open Ranks.Port (result)
open Schedule (Picture ViewAt Relevant)
open GMP.Structures.Generation (WithState)

variable {q : Feed E} {z : Item Badge} {v : Choice} {u₀ : Row} {v₀ : Pair}
variable {A A' : Calendar G} {C : ℕ}
variable {U U' : Journal} {K : Book} {read : E → Book} {vr : View Bit read}
open Thresholds (frameFor status InRange)
open Tracks (width blank)
variable {k : ℕ} {Z : Tracks.System E}

open GMP.Panels (Front)
open GMP.Shell.Meta (numRows)
open Posts (HoldsRow Permitted ArrayOf Includes)
open Classes (Table Ban)
variable {g : Table Badge} {front : Front (Fin (numRows n m))} {ban : Ban}
  {a₀ : ArrayOf Badge}
variable {cfg : Batch p vr q Z G k b} {stage stage' : Date cfg}
open Tracks (allowed)

theorem issued (lo : stage.base.Refines front) (good : stage.Good)
    (table : stage.labels a₀) (act : Acts stage front (Classes.table blank a₀) r d f) :
    Posts.Posted stage.site front (stage.desk ids) a₀ r d f := by
  obtain ⟨slot,ρ,call⟩ := act
  refine ⟨ρ,?_⟩
  intro j hj
  change j < 2*span n at hj
  let c := d*(2*span n)+j
  let P := allowed (span n) (Classes.table blank a₀) front r.2.2 c
  have ok : InRange n m k b P := fun z h => stage.admit a₀ table z
    (Tracks.all.lower lo (Tracks.allowed.all h))
  have env := good.2.sees
  obtain ⟨⟨w,fit,paid,hit⟩,receive⟩ := call j hj
  have lc : c < (frameFor n m k b).C := Tracks.lane (m := m) slot hj
  refine ⟨P,Tracks.eligible,good.1.active vr p env ok,Classes.gate ρ j f,rfl,?_,?_⟩
  · intro i hi
    obtain rfl : i = 0 := hi.2 rfl
    exact Thresholds.reply vr env (Tracks.clock_bound _) ok (Bounds.length_ge n m)
      cfg.sizes.fits.params.span lc cfg.sizes.fits.params.channels paid fit (Nat.zero_le _) hit
  intro i hi
  obtain ⟨z,answer,size,rows,yes⟩ := receive i hi.1
  exact reply env (Tracks.clock_bound _) rows (Bounds.length_ge n m)
    cfg.sizes.fits.params.span lc cfg.sizes.fits.params.channels answer size hi.1 yes

theorem requests (lo : stage.base.Refines front) (good : stage.Good) (table : stage.labels a₀)
    {F : Posts.Marks Badge}
    (act : ∀ j, Acts stage front (Classes.table blank a₀) r (Posts.block r j) (F j)) :
    Posts.Requests stage.site front (stage.desk ids) a₀ r F :=
  ⟨fun j => issued lo good table (act j)⟩

end GMP.Queries.Depth


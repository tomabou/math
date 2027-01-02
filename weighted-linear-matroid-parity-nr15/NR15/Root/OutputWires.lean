import NR15.Root.Fabric

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} (c₀ : Fabric X D x y v L B line shade)
include c₀

theorem Fabric.power (q : supply (x.named ∪ D) (input B) g v u mem) :
    Powered X D y (compute x y v) (names B) (top B) u (spoolOf B u).2 g mem := by
  have t := c₀.ribbon u
  refine ⟨c₀.ready.good,t.holds g mem q,fun i m => ?_,t.ink⟩
  rw [top,c₀.low,c₀.high]; exact (t.bound _ m).1

theorem Fabric.hold (q : supply (x.named ∪ D) (input B) g v u mem)
    (m : j < L.length) (l : Lit u (cell B j).2.1) (w : keep j = true) :
    evaluate (code B u keep) mem (cell B j).1 = g ⬝ᵥ route (compute x y v) L[j].1 := by
  rw [cell,c₀.listed _ m] at l
  rw [cell,c₀.listed _ m,c₀.laid]
  have h := (c₀.power q).on (i:=0) (keep:=keep) c₀.legal m l (by simpa)
  simpa only [zero_add] using h

theorem Fabric.old (q : supply (x.named ∪ D) (input B) g v u mem)
    (m : i ∈ x.named ∪ D) (l : Lit u (names B i).2.1) (keep : Mem Bool) :
    evaluate (code B u keep) mem (names B i).1 = g ⬝ᵥ v i := by
  have h := c₀.power q
  have z := (union_subset_union c₀.ready.grows.ext.sub (Subset.refl D)) m
  rw [c₀.laid,prior (i:=0) (b:=top B) (h.bound _ z),h.live _ z l,
    c₀.ready.issued.start m]

theorem Fabric.colors (m : j < L.length) :
    Paint shade (cell B j).2 (route (compute x y v) L[j].1) := by
  have q := c₀.legal L[j] (List.getElem_mem _)
  have n : L[j].1.1 ∈ y.named ∪ D :=
    mem_union.mpr (q.imp (fun a => a.refs.1) And.left)
  rw [cell,c₀.listed _ m,lamp]
  simp only
  rw [show (names B L[j].1.1).2 = _ from ((c₀.ribbon false).bound _ n).2]
  exact c₀.ready.paint.output c₀.ready.issued c₀.ready.grows c₀.legal (List.getElem_mem _)

end NR15.Root.Loom

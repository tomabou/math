import NR15.Flag.SwallowStart
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ} {v : Fin N → F} {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}


namespace News
abbrev Job (F : Type) := ℕ × State F × Grid F
def panel (u : Job F) := u.2.1.1.1.2.2 u.1
def audience (u : Job F) :=
  if Sail.white u.2.1.1.1.1.1.1.1 u.1 then (panel u).2 else (panel u).1
def fresh (u : Job F) : Mix.Shelf × Bundle.Packet :=
  (u.2.1.2.2.1.2.1,u.2.1.2.1.2.2.2.2.2)
def shelf (u : Job F) := Mix.extendShelf (fresh u)
def area (u : Job F) := Tile.cells (audience u) (shelf u).1
def copy (u : Job F) :=
  Tile.paste (audience u) (shelf u).1 u.2.1.2.1.2.2.1 u.2.2

structure Cost (u : Job F) (w : ℝ) : Prop where
  unit : 1 ≤ w
  cells : (area u:ℝ) ≤ w
  labels : ((Bundle.count (fresh u).2 + 1:ℕ):ℝ) ≤ w
  walls : ∀ c, ((Mix.get (fresh u).1 c).1:ℝ) ≤ w

variable {ι : Type} {T : ι → ℝ}
theorem paid {u : ι → Job F}
    (h : ∀ i, Cost (u i) (T i)) : Paid F u (copy ∘ u) T := by
  have b : Budget T := fun i => (h i).unit
  have g := ((show Fixed F (fresh (F:=F)) by circuit).paid u b).seq
    (Mix.paid_extendShelf b (fun i => (h i).labels) (fun i => (h i).walls))
  have y : Fixed F (audience (F:=F)) := by circuit
  let t := Fixed.var.paid (F:=F) u b
  let v := fun i => ((audience (u i),(shelf (u i)).1),(u i).2.1.2.1.2.2.1,(u i).2.2)
  have z : Paid F u v T :=
    ((y.paid u b).pair g.fst).pair (t.snd.fst.snd.fst.snd.snd.fst.pair t.snd.snd)
  exact z.seq (Tile.paid (a:=v) Fixed.var.fst.fst Fixed.var.fst.snd
    (show Fixed F (fun p : (((Ids × Ids) × Grid F × Grid F) × ℕ) × ℕ =>
      p.1.1.2.1 p.1.2 p.2) by circuit) Fixed.var.snd.snd b (fun i => (h i).cells))
end News

namespace Receipt
variable (a)
def story : News.Job F := (q.val,a.state,a.u.L)
def newGrid := News.copy a.story
theorem audience : News.audience a.story = Torch.audience q (late q) := by
  change (if Sail.white (Ridge.index x) q.val then (queues (Fold.book x) q.val).2
    else (queues (Fold.book x) q.val).1) = _
  rw [queues_at,Sail.tint]
  cases late q <;> rfl

theorem size : Bundle.count a.out.packet + 1 ≤ Ridge.rows e.p q false :=
  a.finished.ready.size (by rw [final_area a.finished])

theorem rate : News.Cost a.story (e.fee q) := by
  have z := e.env.means
  have b := a.done.course.stored (e.nonempty q)
  have y := a.size
  constructor
  · exact_mod_cast (Liner.unit (q:=q) z)
  · apply Nat.cast_le.mpr
    apply Liner.piece z
    rw [News.area,a.audience]
    have m : (News.shelf a.story).1.1 ≤ 2*Ridge.rows e.p q false := by
      refine (Ramp.Pocket.joined a.w.1.2.1 (Mix.armShelf a.out.packet) false).trans ?_
      rw [Ramp.Pocket.arm,two_mul]
      exact Nat.add_le_add (b.width false) (final_pool e.env a.finished false)
    exact (Nat.mul_le_mul (z.audience q _) m).trans (by
      rw [show e.S * e.h * (2*Ridge.rows e.p q false) =
        2*(e.S*e.h*Ridge.rows e.p q false) by ring]
      exact Nat.mul_le_mul_right _ (by decide))
  · exact Nat.cast_le.mpr (Liner.count_rows z (y.trans (Nat.le_mul_of_pos_left _ (by decide))))
  intro c
  exact Nat.cast_le.mpr (Liner.count_rows z ((b.width c).trans
    ((show Ridge.rows e.p q c ≤ Ridge.rows e.p q false by cases c;exact le_rfl;exact dark_rows e.p q false).trans (Nat.le_mul_of_pos_left _ (by decide)))))

theorem member (i : ℕ) : i ∈ Tile.names (News.shelf a.story).1 ↔
    (∃ j ∈ Body e.p q, e.uid j = i) ∨ i ∈ Crossing.support a.out.packet false := by
  have r := (a.done.course.stored (e.nonempty q)).rows false
  change Mix.member (Mix.union a.w.1.2.1 (Mix.armShelf a.out.packet)) false i ↔ _
  rw [Mix.union_mem,Mix.armShelf_mem]
  apply or_congr_left
  constructor
  · intro w
    obtain ⟨j,h⟩ := r.named i w
    have t := ((r.covered j).mp (by rw [h];exact w)).1
    rw [a.full_area] at t
    exact ⟨j,t,h⟩
  rintro ⟨j,w,rfl⟩
  exact (r.covered _).mpr ⟨by rw [a.full_area];exact w,.inl rfl⟩

end Receipt
end NR15.Flag.Aux.Vessel.Win

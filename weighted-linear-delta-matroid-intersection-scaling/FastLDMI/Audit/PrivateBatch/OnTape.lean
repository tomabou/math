import FastLDMI.Audit.PrivateBatch.Mounted
import FastLDMI.Audit.PrivateBatch.Layout

/-! # Receipts for the physical exchanges in each concrete batch -/

open LDMI LDMI.Check Matrix
namespace FastLDMI.Audit.PrivateBatch
open Global Global.Marked Polar Numeric Numeric.Dynamic Arbor CellOrigin
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 2500
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Field K]
    (w : Worker T I K)

omit [DecidableEq T] [Field K] in
theorem perform_visible (v : Axis (Axes T I)) (b : Axis I) (α : I → ℤ)
    (L : Mat (Axes T I) K) (t : Finset T) (d : Finset I)
    (o : Instruction T I K) (x : Band T I K) :
    Visible w (perform w v b α L t d o x) := by
  unfold perform
  apply Visible.seq (.paid _); intro p
  apply Visible.seq (.paid _); intro y
  apply Visible.seq (.paid _); intro s
  apply Visible.seq (.paid _); intro X
  apply Visible.seq (.paid _); intro G
  apply Visible.seq (.paid _); intro C
  apply Visible.seq (.paid _); intro A
  apply Visible.seq (.paid _); intro u
  apply Visible.seq (.paid _); intro z
  apply Visible.seq (.paid _); intro D
  apply Visible.seq (.paid _); intro k
  apply Visible.seq (.paid _); intro m
  apply Visible.seq (.send _); intro a
  exact .paid _

variable [DecidableEq K] (c : Controller T I K) (α : I → ℤ)

theorem positive_visible (x : Band T I K) (t : Finset T) (d : Finset I) :
    Visible w (positive w c α x t d) := by
  unfold positive
  apply Visible.seq (.paid _); intro p
  apply Visible.seq (.paid _); intro A
  apply Visible.seq (.paid _); intro L
  apply Visible.seq (.paid _); intro B
  apply Visible.seq (.paid _); intro o
  exact perform_visible _ _ _ _ _ _ _ _ _

theorem swap_visible (x : Packet T I K) (t : Finset T) (d : Finset I) :
    Visible w (swap w c α x t d) := by
  unfold swap
  apply Visible.seq (.paid _); intro r
  apply Visible.seq (.paid _); intro e
  apply Visible.seq (.paid _); intro C
  apply Visible.seq (positive_visible _ _ _ _ _ _); intro y
  apply Visible.seq (.paid _); intro U
  apply Visible.seq (.paid _); intro k
  exact .paid _

theorem answer_visible (x : Packet T I K) (p : Answer T I) :
    Visible w (answer w c α x p) := by
  unfold answer
  apply Visible.cases _ (.paid _)
  intro z
  apply Visible.seq (.paid _); intro t
  apply Visible.seq (.paid _); intro u
  apply Visible.seq (.paid _); intro d
  apply Visible.seq (.paid _); intro g
  apply Visible.seq (swap_visible _ _ _ _ _ _); intro y
  exact .paid _

section Transfer
open Subcalls
variable {O A B U V X J : Type} {n : ℕ}
    {f : O → Isolated.Trace B} {j : List O} {l : Tape}

theorem trial_layout {s : Search O A U V X} {d : Data (Fin n) J}
    (h : ∀ x q, Visible f (s.respond x q)) {x y : A}
    (r : trials s.run d x y j l) : Layout f j l := by
  have attempt {z u i k} (e : s.run z u i k) : Layout f i k := by
    obtain ⟨p,t,_,_,rfl,rfl⟩ := e
    exact Layout.prepend (h _ _) _
  obtain ⟨k,b,rfl⟩ := r
  suffices a : Layout f j k from (a.prepend Trial.setup).finish Trial.endTape
  generalize e : start = q at b
  clear e
  induction b with
  | done go _ =>
    exact Layout.finish (Layout.prepend (attempt go) _) _
  | more go _ _ _ ih =>
    exact Layout.link (Layout.finish (Layout.finish (Layout.prepend (attempt go) _) _) _) ih
end Transfer

open Concrete Tier.Emit
variable {m i N u b : ℕ} {data : Label m i}
    (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Finder.Tied.Source K) (a : Fin i → ℤ) {p r : Bundle m i K}
    {j : List (Offers m i K)} {l : Subcalls.Tape}

theorem mounted_layout (x : Spiral.Controls b N m i data.M) (z : mounted g v h s a x p r j l) :
    Layout (worker g h x.maxDepth) j l := by
  let rig := Spiral.resize x.slots_ok (g.raw K h x)
  let find := Platter.Concrete.search (g.plan m i N x.useTies s)
    (ordinal _) (ordinal _) v.functional x.width
  let ctl := strip (Marked.control g.kernels (handler g h x.maxDepth)
    (rig.side (Platter.procedure find)))
  exact trial_layout (s:=queries (worker g h x.maxDepth) ctl rig find a)
    (d:=data) (x:=p) (y:=r) (answer_visible _ ctl a) z

theorem batch_layout (z : batch g v h s a p r j l) :
    Layout (worker g h (largeLimit N)) j l := by
  obtain ⟨k,t,rfl⟩ := z
  have e : (Spiral.stamp g.threshold N m i data.M).val.maxDepth = largeLimit N := by
    rw [Spiral.stamp_val]
    rfl
  rw [← e]
  exact Layout.prepend (mounted_layout g v h s a _ t) _


end
end FastLDMI.Audit.PrivateBatch

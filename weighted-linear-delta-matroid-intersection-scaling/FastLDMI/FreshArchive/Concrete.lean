import FastLDMI.FreshArchive.Rig
import FastLDMI.Global.Concrete.Dispatch

/-! The three replacement methods of the installed controller, including its concrete solver. -/

namespace FastLDMI.FreshArchive
open LDMI Global Global.Finder Steps
open scoped Matrix

noncomputable section
variable {V U W R K : Type}

open PressAudit Global.Concrete
variable {T I : Type} {m i u N B n : ℕ} {data : Global.Label m i}
  [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I] [DecidableEq R]

/-- Every produced plan, including one produced during a revision. -/
def Packets (R : Type) [DecidableEq R] (r : Cache.Rig T I K n) : Prop :=
  ∀ d t p s,
    let q := r.machine d t
    let y := emitter q.c.v q.ω r.solver p s
    y = charge (Slate.emitter q.c.v q.ω r.solver p s) ∧ Registered R p.1 y.value

theorem packets [Fintype T] [Fintype I] [Fintype R]
    (r : Cache.Rig T I K n) (w : ℕ) (h : r.solver = fun _ => Falcon.solve w) : Packets R r := by
  intro d t p s
  dsimp only
  rw [h]
  exact ⟨emitter_ok _ _ _ p s, registered _ _ w p s⟩

omit [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K] in
theorem solver_resize {b : ℕ} (e : n = b) (r : Cache.Rig T I K n) :
    (Spiral.resize e r).solver = r.solver := by
  cases e
  rfl

structure Methods (r : Cache.Rig T I K n) (s : Marked.Side T I K) : Prop where
  initial : ∀ X A, install r X A = charge (s.install X A)
  advance : ∀ Y t d G, pivot r Y t d G = charge (s.next Y t d G)
  refresh : ∀ l Y G, update r l Y G = charge (s.update l Y G)

theorem methods (r : Cache.Rig (Term m i) (Fin i) K n)
    (p : Plate.Process (Term m i) (Fin i) K)
    (g : MM.Kernels) (t : Marked.Handler (Term m i) (Fin i) K) :
    Methods r (strip (Marked.control g t (r.side p))).side :=
  ⟨install_ok r,pivot_ok r,update_ok r⟩

/-- Same rack and same three cache operations, measured as value and time.
The packet guarantee is uniform in both inputs and the chosen right-hand-side type. -/
theorem hardware (R : Type) [DecidableEq R] [Fintype R] (z : Hardware) (v : z.Valid)
    (h : Geometry m i N u data) (s : Tied.Source K) (x : Spiral.Controls B N m i data.M) :
    let r := Spiral.resize x.slots_ok (z.raw K h x)
    let p := z.root v m i N x.useTies s x.width
    let t : Marked.Handler (Term m i) (Fin i) K :=
      Summit.handler z.kernels (both m i) data.M x.maxDepth h.size.pos
    let c := strip (Marked.control z.kernels t (r.side p))
    z.dispatch v h s x = clear (Marked.high c data) ∧ Methods r c.side ∧ Packets R r :=
  ⟨rfl,methods _ _ _ _,packets _ x.localDepth (solver_resize x.slots_ok (z.raw K h x))⟩

end
end FastLDMI.FreshArchive

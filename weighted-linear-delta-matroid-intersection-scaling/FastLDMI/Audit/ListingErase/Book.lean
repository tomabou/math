import FastLDMI.Audit.ListingErase.Motion
import FastLDMI.Audit.ChoiceErase.Program
import FastLDMI.Execution.Subcall.Book
import FastLDMI.Audit.ListingErase.Counter

/-! # A service table without the inventory potential and with scalar motions

No auxiliary price or account is reconstructed by the upper service
translations. These use ChoiceErase.working directly. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.ListingErase
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic Subcalls ChoiceErase
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 360000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false

variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

open Concrete Spiral Tier.Emit
variable [Field K] [DecidableEq K] {data : Label m i} {b : ℕ}

def scalarExpr {f : A → Pulse B} (g : A → Pulse B) (e : g = f) :
    Translation (Platter.procedure f) :=
  ⟨.expr g,by subst f; exact direct_exact g⟩

theorem scalarExpr_eq {f : A → Pulse B} (g : A → Pulse B) (e : g = f) :
    scalarExpr g e = Translation.expr f := by
  subst f
  rfl

def routes (g : MM.Kernels) (h : Geometry m i N u data) :
    Moves ((Gliding.Convoy.program g K m i N u data h).complete (unitMotion g h)) := by
  let w := Tier.Emit.ordinal m
  let k := Tier.Emit.ordinal i
  let t := Tier.Emit.ordinal (Numeric.Entry.Code.width m i)
  let v := Global.both m i
  let seed := Global.terminal h.vertex_pos i
  constructor
  · exact Translation.graph (fun a => do
      let B ← Pulse.fst a
      let j ← Pulse.snd a
      let D ← Pulse.fst j
      let l ← Pulse.snd j
      Gliding.Stations.assess w v t data.M B D l)
  · exact fun _ => Translation.graph (fun a => Pulse.invoke (Gliding.Ruler.quoteAll w k t v g.menu a))
  · exact Translation.graph (fun a => Pulse.invoke (Gliding.Ship.quote w v g.menu a))
  · exact fun _ => Translation.graph (fun a => Pulse.invoke (Gliding.Ruler.raiseAll w t v seed g.menu a))
  · exact scalarExpr (high t w v seed g.menu) (high_eq t w v seed g.menu)
  · exact Translation.graph (fun a => Pulse.invoke (Gliding.Convoy.perform w v seed g.menu a))


theorem routes_eq (g : MM.Kernels) (h : Geometry m i N u data) :
    routes (K:=K) g h = convoy g h := by
  simp only [routes,convoy,scalarExpr_eq]

/-- The result of an actual count can be used as a static index.
This is equality transport and does not inspect either result. -/
def transport {D : Type*} {P : D → Type*} (f : ∀ x, P x) {x y : D} (e : x = y) :
    P y := e ▸ f x

theorem transport_eq {D : Type*} {P : D → Type*} (f : ∀ x, P x) {x y : D} (e : x = y) :
    transport f e = f y := by cases e; rfl

def serve (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Finder.Tied.Source K) (x : Controls b N m i data.M)
    (r : Cache.Rig (Term m i) (Fin i) K x.slots) :
    let t : Marked.Handler (Term m i) (Fin i) K :=
      Summit.handler g.kernels (both m i) data.M x.maxDepth h.size.pos
    let p := g.root v m i N x.useTies s x.width
    Upper (clear (Marked.high (Marked.control g.kernels t (working r p)) data)) := by
  let find := Platter.Concrete.search (g.plan m i N x.useTies s)
    (ordinal _) (ordinal _) v.functional x.width
  let t : Marked.Handler (Term m i) (Fin i) K :=
    Summit.handler g.kernels (both m i) data.M x.maxDepth h.size.pos
  let c := Marked.control g.kernels t (working r (Platter.procedure find))
  exact Upper.clear (Upper.make c data r find rfl)

def accountFree (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Finder.Tied.Source K) (x : Controls b N m i data.M) :
    Upper (directDispatch g v h s x) :=
  transport (serve g v h s x) (runtime_eq g K h x)

theorem accountFree_eq (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Finder.Tied.Source K) (x : Controls b N m i data.M) :
    accountFree g v h s x = Subcalls.dispatch g v h s x := by
  rw [accountFree,transport_eq]
  rfl

def stages (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Finder.Tied.Source K) : Upper (staged (stamp g.threshold N m i data.M) (directDispatch g v h s)) :=
  Upper.staged (stamp g.threshold N m i data.M) (directDispatch g v h s)
    (accountFree g v h s)


theorem stages_eq (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Finder.Tied.Source K) : stages g v h s = Subcalls.device g v h s := by
  have e : accountFree (b:=g.threshold) g v h s = Subcalls.dispatch g v h s :=
    funext (accountFree_eq g v h s)
  rw [stages,e]
  rfl

variable {g : Hardware} (v : g.Valid)

def mount (P : Program) (h : Geometry m i N u data)
    (s : Margin.Settings) (r : Finder.Tied.Source K) :
    Book (P.controller h s (directEquipment g v h r)) :=
  ⟨stages g v h r,routes g.kernels h⟩

theorem mount_eq (P : Program) (h : Geometry m i N u data)
    (s : Margin.Settings) (r : Finder.Tied.Source K) :
    mount v P h s r = Book.mounted v P h s r := by
  rw [mount,routes_eq,stages_eq]
  rfl

end
end FastLDMI.Audit.ListingErase

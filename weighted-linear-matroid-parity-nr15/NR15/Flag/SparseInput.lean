import NR15.Flag.Sparse
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Sparse
open Ordered.Pale
variable {u₁ : Task F} {a₁ : State F} {g₁ : Gift F} {s₁ : Warm.Feed F}

def control (u : Warm.Control F) : Warm.Control F := (u.1,u.2.1,history u.2.2)
def work (v : Warm.Work F) : Warm.Work F := (control v.1,v.2.1,state v.2.2)
def req (a : Liner.Request F) : Liner.Request F :=
  (((schedule a.1.1.1,a.1.1.2),a.1.2),a.2)
def pass (a : Warm.Pass F) : Warm.Pass F := (req a.1,control a.2)
def aboard (a : Warm.Aboard F) : Warm.Aboard F := (a.1,a.2.1,state a.2.2)

theorem click {u v : Warm.Work F} (h : Warm.click δ u v w) :
    Warm.click δ (work u) (work v) w := by
  obtain ⟨l,g,k,p⟩ := h
  exact ⟨l,congrArg control g,k,repeated p⟩

theorem replay {v₀' : State F} {u : Warm.Control F} (h : Warm.replay δ (u,a₁) v₀' w) :
    Warm.replay δ (control u,state a₁) (state v₀') w := by
  have transit {u v : Warm.Work F} {y : ℝ} {k : ℕ}
      (p : Run.Walk (Warm.click δ) u v y k) :
      Run.Walk (Warm.click δ) (work u) (work v) y k := by
    induction p with
    | nil => exact .nil _
    | cons a _ h => exact .cons (click a) h
  obtain ⟨t,l,r⟩ := h
  exact ⟨_,l,transit r⟩

theorem names (u : Wharf.Form F) (i : ℕ) : Wharf.item (form u) i = Wharf.item u i := rfl

theorem inspect (a : Liner.Request F) : Liner.packet (req a) = Liner.packet a :=
  congrArg Prod.snd (names (Liner.route a) _)

theorem sides (a : Liner.Request F) : (Liner.request (req a)).2.1 = (Liner.request a).2.1 :=
  congrArg (fun v => (a.2.2.1,Mix.armShelf v)) (inspect a)

theorem ready {a : Liner.Request F} (h : Liner.Ready a w) :
    Liner.Ready (req a) w := by
  obtain ⟨⟨t,c,d,e,f,g,k⟩,u,v,b⟩ := h
  refine ⟨?_,u,?_,b⟩
  · constructor
    · exact t
    · rw [sides];exact c
    · rw [sides];exact d
    · rw [sides];exact e
    · unfold Splice.join;rw [sides];exact f
    · exact g
    · rw [sides];exact k
  rw [inspect];exact v

theorem prepared (a : Warm.Pass F) :
    (Warm.prepare (pass a)).1 = (Warm.prepare a).1 := by
  unfold Warm.prepare Liner.enter
  dsimp only
  rw [show Warm.count (pass a) = Warm.count a from rfl,show (pass a).1 = req a.1 from rfl]
  split
  · unfold Splice.join Splice.effect
    rw [sides];rfl
  · rfl

theorem listed (u : Sail.Agenda F) (v : Sail.Table) :
    Sail.listing (schedule u,v) = Sail.listing (u,v) := by
  have r : Sail.seats (schedule u,v) = Sail.seats (u,v) := rfl
  rw [Sail.listing,Sail.listing,r]

theorem first (a : Liner.Request F) :
    Liner.front (req a) = header (Liner.front a) := by
  unfold Liner.front head header
  dsimp only
  change (_,Sail.listing (schedule (Liner.survey a).1,(Liner.survey a).2),_) = _
  rw [listed];rfl

theorem start (a : Liner.Request F) :
    Liner.state (req a) = state (Liner.state a) := by
  unfold Liner.state state
  dsimp only
  unfold Splice.carry
  rw [sides,inspect,first]
  rfl

theorem board {a : Warm.Pass F} {b : Warm.Aboard F}
    (h : Warm.board δ a b w) : Warm.board δ (pass a) (aboard b) w := by
  obtain ⟨⟨t,c,d⟩,u,v,g,k,h₀,y⟩ := h
  refine ⟨⟨t,c,ready d⟩,u,v.trans (prepared a).symm,g,k,h₀,?_⟩
  have r := replay (u:=(Warm.prepare a).2.1) (a₁:=(Warm.prepare a).2.2) y
  change Warm.replay δ (control (Warm.prepare a).2.1,Liner.state (req a.1)) _ _
  rw [start]
  exact r

theorem path {a : Warm.Pass F} {b : Warm.Aboard F}
    (h : Warm.path C δ a b w) : Warm.path C δ (pass a) (aboard b) w := by
  obtain ⟨s,c,y,l,g⟩ := h
  exact ⟨state s,board c,y,l,solved g⟩

def plan (a : Transit.Job F) : Transit.Job F :=
  (a.1,a.2.1,a.2.2.1,a.2.2.2.1,state a.2.2.2.2)
theorem seen (a : Transit.Job F) : Signal.seen (Transit.tour (plan a)) = Signal.seen (Transit.tour a) := by
  have r : Signal.frames (Transit.tour (plan a)) = Signal.frames (Transit.tour a) := by
    unfold Signal.frames
    rw [show (fun i => Signal.packet (Signal.atInput (Transit.tour (plan a)) i)) =
        (fun i => Signal.packet (Signal.atInput (Transit.tour a) i)) from rfl]
    rfl
  unfold Signal.seen;rw [r];rfl

theorem paid {a : Transit.Job F} {z : Cargo F}
    (h : Transit.run δ a z w) : Transit.run δ (plan a) z w := by
  rw [Transit.run,show Transit.test (plan a) = Transit.test a from rfl]
  rw [Transit.run] at h
  by_cases t : Transit.test a = true
  · rw [ite_eq_left t] at h ⊢
    obtain ⟨p,⟨n,l,s,q⟩,v,g,k⟩ := h
    obtain ⟨⟨r,y,⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈⟩⟩,u,z⟩ := k
    refine ⟨p,⟨n,l,s,q⟩,?_,?_,?_⟩
    · unfold Transit.prep;rw [seen];exact v
    · unfold Transit.prep;rw [seen];exact g
    unfold Transit.prep;rw [seen]
    exact ⟨⟨r,y,⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈⟩⟩,u,z⟩
  rw [ite_eq_right t] at h ⊢
  exact h
end Sparse
end NR15.Flag.Aux.Vessel.Win

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Sparse
open Ordered.Pale
variable {u₁ : Task F} {a₁ : State F} {g₁ : Gift F} {s₁ : Warm.Feed F}

def dossier (v : Dossier F) : Dossier F :=
  (v.1,v.2.1,v.2.2.1,state ∘ v.2.2.2)
def output (v : Sweep.Output F) := (dossier v.1,v.2)
def prior' (p : Sweep.Past F) : Sweep.Past F := (p.1,p.2.1,p.2.2.1,state ∘ p.2.2.2)
def setup' (u : Sweep.Control F) : Sweep.Control F :=
  (u.1,(u.2.1.1,Slip.clear u.2.1.2.1,u.2.1.2.2),u.2.2)
def input (u : Sweep.Input F) : Sweep.Input F :=
  (((setup' u.1.1.1,prior' u.1.1.2),u.1.2),output u.2)
def depart (u : Sweep.Input F × ℕ) := (input u.1,u.2)

theorem filed (v : Dossier F) (i : ℕ) (a : State F) :
    dossier (file v i a) = file (dossier v) i (state a) := by
  unfold dossier file
  dsimp only
  rw [store_map];rfl

def route (g : Sweep.Route F) :=
  ∀ u v w, g u v w → g (input u) (output v) w

theorem forward (C : Relay.Solver F) (δ : ℝ) : route (Sweep.advance C δ) := by
  rintro u v w ⟨p,s,y,⟨z,a,b,c⟩,e,⟨t,k,f⟩,m,l,r⟩
  refine ⟨p,s,aboard y,⟨z,a,b,c⟩,?_,⟨t,k,path f⟩,m,l,paid r⟩
  change dossier v.1 = _
  rw [e,filed];rfl

theorem back (δ : ℝ) : route (Sweep.undo (F:=F) δ) := by
  rintro u v w ⟨p,s,y,e,m,l,r⟩
  exact ⟨p,s,y,congrArg dossier e,m,l,paid r⟩

theorem stage (d : Bool) (g : route p) {u v : Sweep.Input F} (h : Sweep.stage d p u v w) :
    Sweep.stage d p (input u) (input v) w := by
  refine ⟨h.1,?_,fun t => congrArg input (h.2.2 t)⟩
  intro t
  obtain ⟨l,b,c⟩ := h.2.1 t
  exact ⟨l,congrArg input b,g _ _ _ c⟩

theorem fly (d : Bool) (g : route p) {u : Sweep.Input F × ℕ} (h : Sweep.fly d p u v w) :
    Sweep.fly d p (depart u) (output v) w := by
  have lifted {u v : Sweep.Input F} {t : ℝ} {n : ℕ}
      (m : Run.Walk (Sweep.stage d p) u v t n) :
      Run.Walk (Sweep.stage d p) (input u) (input v) t n := by
    induction m with
    | nil => exact .nil _
    | cons first _ ih => exact .cons (stage d g first) ih
  obtain ⟨z,t,k,m⟩ := h
  exact ⟨_,t,lifted k,m⟩
end Sparse
end NR15.Flag.Aux.Vessel.Win

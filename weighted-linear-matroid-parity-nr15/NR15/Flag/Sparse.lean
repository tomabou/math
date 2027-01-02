import NR15.Flag.CreditMeter
/-! Erase the offline contact grid everywhere in the numerical state.
The dynamic loop takes both its cross and its internal products from
the mixed rectangles. Only the physical names and the trial rows of
an offline panel survive this projection. -/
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

def form (w : Wharf.Form F) : Wharf.Form F :=
  (((Slip.clear w.1.1.1,w.1.1.2),w.1.2),w.2)
def job (v : Hearth.Job F) : Hearth.Job F := ((form v.1.1,v.1.2),v.2)
def mask (v : Hearth.Demand F) : Hearth.Demand F := ((job v.1.1,v.1.2),v.2)
def blackPage (v : Hearth.Demand F × Copper.Reply F) := (mask v.1,v.2)
def history (w : Cassette.History F) : Cassette.History F :=
  (blackPage ∘ w.1,w.2)
def note' (v : Note F) : Note F := (blackPage v.1,v.2)
def packet (u : Gift F) : Gift F := (u.1,history u.2)
def schedule (u : Sail.Agenda F) : Sail.Agenda F := (u.1,Slip.clear u.2.1,u.2.2)
def header (u : Header F) : Header F :=
  (((schedule u.1.1.1,u.1.1.2),u.1.2),u.2)
def state (v : State F) : State F :=
  (header v.1,v.2.1,v.2.2.1,history v.2.2.2)
def task (u : Task F) : Task F := (u.1,state u.2)
def feed (w : Warm.Feed F) : Warm.Feed F := (task w.1,note' w.2)

theorem store_map {X Y : Type} (f : X → Y) (m : Mem X) (i : ℕ) (v : X) :
    f ∘ store m i v = store (f ∘ m) i (f v) := by
  ext j;by_cases b : j=i
  · rw [b,Function.comp_apply,store_same,store_same]
  rw [Function.comp_apply,store_other _ _ b,store_other _ _ b];rfl

theorem black_packet (u : Task F) (g : Hearth.Seal F × Copper.Reply F) :
    packet (black u g) = black (task u) g := by
  unfold packet black history
  dsimp only
  rw [store_map];rfl

theorem launched (h : launch C δ u₁ g₁ w) :
    launch C δ (task u₁) (packet g₁) w := by
  unfold launch at *
  rw [show pale (task u₁) = pale u₁ from rfl]
  by_cases l : pale u₁ = true
  · rw [ite_eq_left l] at h ⊢
    obtain ⟨y,g,t,s,rfl⟩ := h
    exact ⟨y,g,t,s,rfl⟩
  rw [ite_eq_right l] at h ⊢
  obtain ⟨v,y,g,t,s,rfl⟩ := h
  exact ⟨v,y,g,t,s,(black_packet ..).symm⟩

theorem saved (h : act C δ u₁ a₁ w) :
    act C δ (task u₁) (state a₁) w := by
  obtain ⟨u,l,s,rfl⟩ := h
  exact ⟨_,launched l,s,rfl⟩

theorem dark {f : Warm.Feed F} :
    Warm.dark (demand (feed f).1,(feed f).2.1.2) = Warm.dark (demand f.1,f.2.1.2) := rfl

theorem price {f : Warm.Feed F} (t : Warm.Price (demand f.1,f.2.1.2) δ w) :
    Warm.Price (demand (feed f).1,(feed f).2.1.2) δ w :=
  ⟨t.one,t.order,t.frame,t.seats,t.trial⟩

theorem repeated {P : Mem ℕ} (h : Warm.repeatAt δ P s₁ a₁ w) :
    Warm.repeatAt δ P (feed s₁) (state a₁) w := by
  unfold Warm.repeatAt at *
  rw [show pale (feed s₁).1 = pale s₁.1 from rfl]
  by_cases l : pale s₁.1 = true
  · rw [ite_eq_left l] at h ⊢
    obtain ⟨u,⟨y,k,t,r,m,rfl⟩,s,rfl⟩ := h
    exact ⟨_,⟨y,k,t,r,m,rfl⟩,s,rfl⟩
  rw [ite_eq_right l] at h ⊢
  obtain ⟨u,⟨y,k,t,rfl⟩,s,rfl⟩ := h
  refine ⟨packet (black s₁.1 (Warm.dark (demand s₁.1,s₁.2.1.2))),⟨y,k,price (f:=s₁) t,?_⟩,s,rfl⟩
  rw [dark];exact (black_packet ..).symm

theorem solved (h : Cascade.Solve (act C δ) (Ramp.Bridge.move view δ) u₁ a₁ w) :
    Cascade.Solve (act C δ) (Ramp.Bridge.move view δ) (task u₁) (state a₁) w := by
  induction h with
  | nil o G x t => exact .nil o G _ t
  | one r t u => exact .one (saved r) t u
  | fork l _ b w _ p h k => exact .fork l h b w k p
end Sparse
end NR15.Flag.Aux.Vessel.Win

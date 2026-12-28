import GMP.Third.Transition

/-! # Physical and virtual access to the corrected registry -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names UMP.HI
open GMP.Trail GMP.Shell.Meta GMP.Cost GMP.Queries GMP.Plugs Commit
open GMP.Tour.History (Data)
open GMP.Queries.Anchor (tokens Within)
open GMP.Queries.Channels
open scoped Classical Matrix

variable {n m k c i j d lane limit cap amount fee : ℕ}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit}
  {a : Frozen.Archive} {h : FrozenChart G s t k a}
  {W : Type} {F : Thick.Device W Data} {ask : Shelf.Get W}
  {B A : h.Bag} {T : h.Itinerary} {ℓ ℓ' : Tracks.Ledger G}
  {Z : Positions (Row n m)} {front : Front (Row n m)}
  {r w r₃ : Row n m} {e f : h.Badge}
  {sel : ℕ} {ban : Classes.Ban} {slot : Tracks.Badge}
  {tab : Classes.Table Tracks.Badge} {array : Posts.ArrayOf Tracks.Badge}
  {b : Bool} {N : ℕ} {β : Fin 2} {v : Plugs.Units}
  {L : Library} {S : Plugs.Store} {P : Tour.Points} {w₀ : W} {data : Data}
  {roll : Press.Roll W} {ids : Array ℕ} {bits : Array Bool}

attribute [local irreducible] pack

namespace Station

variable {M : h.Station F ask c (Capped.cap n k)} {y : h.Dated F}
  (cpu : Vault.Service F) (start : M.Good h.emptyBag y)

noncomputable def registry :
    h.RegistryPlan true (cpu.dispatch (Vault.writer cpu.total ask)) where
  X := h.Dated F
  valid := M.Good
  start := y
  ready := start
  catalog B x := (M.stage cpu B x).site.catalog (cpu.driver (Vault.writer cpu.total ask))
  movePrice := Charge.expense F n k (Capped.cap n k) c
  tariff := 7*(M.batch cpu).plan.price+80
  level := fun _ _ _ => rfl
  rate := fun _ _ _ => le_rfl
  moves := by
    intro B x ok _ free Z Y paired
    obtain ⟨z,new,step⟩ := ok.final Y free paired
    refine ⟨z,new,rfl,?_⟩
    intro _ bits lo _ _
    exact moves Y ok free paired new step lo cpu bits

theorem offers :
    ∀ B i, (registry cpu start).valid B i → B.Bounded true →
      Shelf.Offers (cpu.dispatch (Vault.writer cpu.total ask)) (B.view true).virtual
        ((registry cpu start).catalog B i) k none := by
  intro B x ok _
  exact (show M.Good B x from ok).supports cpu _

theorem matches_start :
    Shelf.Matches (M.stage cpu h.emptyBag y).site (registry cpu start) :=
  fun _ ok => ⟨ok,le_rfl⟩

theorem probe (w : W) (pay : Console.quote F n ≤ d) :
    (registry cpu start).ProbeLaw cpu.contact (h.stems M.library a.rows M.point w) M.store d := by
  apply (registry cpu start).thick_law M.exactAt M.lib M.stored cpu.scope pay
  intro B x ok _ _ _ _ _ ready
  exact (show M.Good B x from ok).probe cpu ready

end Station
end GMP.Panels.FrozenChart

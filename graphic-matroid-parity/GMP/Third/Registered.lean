import GMP.Third.Access

/-! # Complete virtual queries at an arbitrary registered date -/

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
variable {M : h.Station F ask c cap} {y y' : h.Dated F}
variable {cpu : Vault.Service F} {desk : Vault.Desk F}
  {put : Posts.Writer (Vault.Desk F)}

namespace Good
variable (ok : M.Good B y)
include ok

theorem registered (cpu : Vault.Service F) (step : Posts.Step cpu.engine.sys) :
    B.Registered true (M.stage cpu B y).site (cpu.control step) := by
  have bal := M.balance cpu
  rw [← Vault.cost_le] at bal
  constructor
  · intro a log
    exact (show h.Printed M.store a from log).tags.tags
  · omega
  · intro D r w sel ban msg v a conf log
    exact ⟨_,ok.requested msg conf log,
      B.points _ _ _ _ _ _ (show h.Printed M.store a from log).tags⟩
  · intro D r w sel ban msg v a conf log b i valid u hold
    have tags := (show h.Printed M.store a from log).tags
    exact ⟨_,ok.hit step msg conf tags valid hold,by omega⟩
  intro r w l s same pos v conf
  exact ok.route l s same pos conf

theorem supports (cpu : Vault.Service F) (put : Posts.Writer (Vault.Desk F)) :
    Dispatch.Supports (cpu.dispatch put) (B.view true).virtual
      ((M.stage cpu B y).site.catalog (cpu.driver put)) :=
  (ok.registered cpu _).supports rfl rfl

theorem probe (cpu : Vault.Service F) {v : Posts.State cpu.engine.sys}
    (day : Posts.Good (M.stage cpu B y).site front v) :
    B.Current F Tour.History.current rankBudget 2 M.copy M.point M.words
      (cpu.scope.split v).2 := by
  obtain ⟨desk,conf,eq⟩ := (Vault.currentDesk F).active day
  rw [Vault.Service.scope,eq]
  exact ok.current conf

end Good
end Station
end GMP.Panels.FrozenChart

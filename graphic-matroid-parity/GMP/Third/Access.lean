import GMP.Third.Request

/-! # Decoding a successful row and reading the current two-bit verdict -/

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

theorem hit (step : Posts.Step cpu.engine.sys)
    (msg : B.Inquiry true front r w sel ban)
    (inDate : (M.stage cpu B y).site.config desk)
    (print : Bag.ListedRows h M.store tab) (valid : Posts.Permitted front ban r₃)
    (hold : Posts.HoldsRow tab (Posts.block (B.inquiry true r w sel ban) b) r₃ slot) :
    B.LocalHit true (cpu.control step) r w sel ban desk slot r₃ (Console.cost F n) := by
  obtain ⟨level,_⟩ := msg.location print.tags hold
  have addr : slot.1 / 1 = r₃.val := by rw [print.slot hold,Nat.div_one]; rfl
  have read := B.gatherT (sel := sel) (ban := ban) (R := a.rows)
    M.exactAt M.lib M.stored M.known ok.today ok.flight.today (on_rank ok.seen) rfl
    msg.first msg.second msg.same (B.kept_at msg.refines valid.1) level addr
  exact ⟨false,false,(Vault.currentShelf F).reads (environment inDate) read⟩

theorem route (l : B.sense true r) (s : B.sense true w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (inDate : (M.stage cpu B y).site.config desk) :
    Posts.Reads (Records.computed (Vault.route F)) desk
      (Dispatch.keys (B.view true).virtual r w) (B.verdict r w) (M.batch cpu).plan.price := by
  have read := Records.computed_reads (Vault.route F) (Vault.route F).bounded.choose_spec
    desk (Dispatch.keys (B.view true).virtual r w)
  have eq : Vault.switch (desk,Dispatch.keys (B.view true).virtual r w) = B.verdict r w := by
    obtain ⟨_,rfl⟩ := live inDate
    exact B.ledger_route ok.localAt.2.2.2 l s same pos
  rw [eq] at read
  have paid := M.balance cpu
  rw [← Vault.cost_le] at paid
  exact ⟨read.1,read.2.trans (by omega)⟩

theorem current (inDate : (M.stage cpu B y).site.config desk) :
    B.Current F Tour.History.current rankBudget 2 M.copy M.point M.words
      ((Vault.currentDesk F).split desk).2 :=
  ⟨_,_,_,_,_,address inDate,M.known,ok.today,ok.flight.today,on_rank ok.seen⟩

end Good
end Station
end GMP.Panels.FrozenChart

import GMP.Third.Service

/-! # The upper and lower replies of one request -/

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

open Bag (tagNo)

theorem upper (cpu : Vault.Service F) (msg : B.Inquiry true front r w sel ban)
    (print : Bag.ListedRows h M.store tab) (hj : j < 2*Tracks.span n)
    (lc : tagNo h r b j < (Thresholds.frameFor n m k (cap+1)).C) :
    Depth.Upper (M.stage cpu B y) (B.inquiry true r w sel ban) (tagNo h r b j)
      (Tracks.allowed (Tracks.span n) tab front ban (tagNo h r b j))
      (Classes.gate (B.filterAt r w sel b).1 j (B.markOn true front r w sel)) := by
  refine ⟨B.dispatchAt M.store r w sel b,msg.dispatch_bound M.store M.lib M.stored b,?_,?_⟩
  · have eq : Vault.ask (M.files y) (tagNo h r b j,B.inquiry true r w sel ban) =
        B.dispatchAt M.store r w sel b :=
      msg.ledger_answer ok.localAt.2.2.2 hj b M.store
    rw [← eq]
    exact Vault.asked cpu.calls _ _
  exact msg.feedback ok.flight M.lib M.stored (Nat.zero_le _) (.inr ok.flight.start)
    print hj lc M.printer

theorem lower (cpu : Vault.Service F) (msg : B.Inquiry true front r w sel ban)
    (print : Bag.ListedRows h M.store tab) (hj : j < 2*Tracks.span n)
    (lc : tagNo h r b j < (Thresholds.frameFor n m k (cap+1)).C) :
    Depth.Lower (M.stage cpu B y) (B.inquiry true r w sel ban) (tagNo h r b j)
      (Tracks.allowed (Tracks.span n) tab front ban (tagNo h r b j))
      (Classes.gate (B.filterAt r w sel b).1 j (B.markOn true front r w sel)) := by
  intro i old
  change i ≤ y.ledger.time at old
  refine ⟨M.requestAt y B i r w sel b,?_,ok.within cpu.signs msg old b,
    ok.rows cpu.signs msg old print hj b,ok.feedback cpu.signs msg old print hj lc⟩
  rw [← ok.response msg hj i b]
  exact Vault.col_spec cpu.total cpu.pay (u := M.files y) (ok.priced old) _ _

theorem requested (msg : B.Inquiry true front r w sel ban)
    (inDate : (M.stage cpu B y).site.config desk)
    (print : h.Printed M.store array) :
    Posts.Requests (M.stage cpu B y).site front desk array (B.inquiry true r w sel ban)
      (fun _ => B.markOn true front r w sel) := by
  obtain ⟨ids,rfl⟩ := live inDate
  apply Depth.requests (stage := M.stage cpu B y) msg.refines (ok.complete cpu) print
  intro b
  have addr : Posts.block (B.inquiry true r w sel ban) b < 2*(2*k+1) := by
    change 2*(h.rank r-1)+b.toNat < 2*(2*k+1)
    have := h.rank_bound r
    have := Bool.toNat_le b
    have := M.positive
    omega
  refine ⟨addr,(B.filterAt r w sel b).1,?_⟩
  intro j hj
  have lc : tagNo h r b j < (Thresholds.frameFor n m k (cap+1)).C :=
    Tracks.lane (m := m) addr hj
  exact ⟨ok.upper cpu msg print.tags hj lc,ok.lower cpu msg print.tags hj lc⟩

end Good
end Station
end GMP.Panels.FrozenChart

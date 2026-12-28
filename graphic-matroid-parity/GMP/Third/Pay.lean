import GMP.Third.Pending
import GMP.Press.Credit

/-! # Releasing the credit attached to each physical record -/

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
variable {Y : (B.view true).Day Z} {next : F.Y}

attribute [local irreducible] Press.send Tracks.commit Vault.storeDay
open Printer (resultAt wordAt)
variable (Y : (B.view true).Day Z)

def pot (M : h.Station F ask c cap) (B : h.Bag) (y : h.Dated F) :=
  Press.advance (cap-B.days) k M.fee + account cap y

noncomputable def bank (M : h.Station F ask c cap) (y y' : h.Dated F)
    (Y : (B.view true).Day Z) :=
  Press.balance k M.fee (M.pot B y) (M.pot (B.next Y) y')

theorem old (free : B.days < cap) (M : h.Station F ask c cap) (y : h.Dated F) :
    M.pot B y = Press.advance (cap-(B.next Y).days) k M.fee+(k+1)*M.fee+account cap y := by
  rw [pot,Press.decline free]
  rfl

theorem Updated.pay (move : M.Updated y y' roll ids)
    (free : B.days < cap) {x : ℕ} (price : x ≤ M.fee + Printer.changes B true c) :
    x + (work y ids).2 + (M.process y roll ids).2 + 5 + M.bank y y' Y (k+1) ≤
      Charge.feeAt F n k cap c k + M.bank y y' Y k := by
  have limit := price.trans (Nat.add_le_add_left (Charge.ship_le free c) _)
  have debit := move.debit
  have saved := old Y free M y
  have nextPot : M.pot (B.next Y) y' = Press.advance (cap-(B.next Y).days) k M.fee +
    account cap y' := rfl
  rw [bank,Press.pay_end,Press.balance,ite_eq_left le_rfl,Charge.feeAt,
    ite_eq_right (lt_irrefl k),Charge.change]
  rw [Nat.succ_mul] at saved
  omega

theorem waiting.run (cpu : Vault.Service F) (free : B.days < cap)
    (ok : M.Good B y) (paired : Corridor.Paired (k+1) Z) (started : M.waiting y Z i desk)
    (new : M.Good (B.next Y) y') (move : M.Succeeds y y' Z)
    (lo : ((B.next Y).view true).initial.Refines front) (lt : i < k+1) (bits : Array Bool) :
    let v := (Vault.writer cpu.total ask).run (desk,descriptor (h.book bits) Z i)
    v.2 + M.bank y y' Y (i+1) ≤ Charge.feeAt F n k cap c i + M.bank y y' Y i ∧
      if i+1 < k+1 then v.1.2 = false ∧ M.waiting y Z (i+1) v.1.1
      else v.1.2 = true ∧ Posts.Change (M.batch cpu).plan (M.stage cpu B y).site
        (M.stage cpu (B.next Y) y').site front v.1.1 := by
  obtain ⟨ids,rfl⟩ := started
  rw [Printer.same_descriptor]
  by_cases before : i < k
  · obtain ⟨no,fee₀⟩ := Printer.early Y paired M.makes ok.localAt before
    unfold resultAt at no
    simp only [Vault.wait_eq _ no,ite_eq_left (show i+1 < k+1 by omega),Charge.feeAt,
      ite_eq_left before]
    have saved := old Y free M y
    exact ⟨Press.pay_wait before (by rw [saved];omega) fee₀,True.intro,_,rfl⟩
  have hi : i = k := by omega
  subst i
  obtain ⟨yes,_,_,_,fee₀⟩ := Printer.last Y paired M.makes ok.localAt
  unfold resultAt at yes
  simp only [Vault.done_eq _ yes,ite_eq_right (lt_irrefl (k+1))]
  have change := move.change Y cpu new lo
  have final : M.Updated y y' (resultAt h ask Z y.roll k).1.1 (resultAt h ask Z y.roll k).1.2.2 :=
    move
  exact ⟨final.pay Y free fee₀,True.intro,change⟩

end Station
end GMP.Panels.FrozenChart

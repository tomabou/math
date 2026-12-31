import Rank2.OnlineInner.Reply

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Internal.Star.Board
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Names

def refreshEC (S : Supply) (d m L : ℕ) :
    EC (Board.refresh (S.kit d m L).rebuild (d:=d)) permit 512 := by
  unfold Supply.kit
  dsimp only
  emit_ec [@rebuildEC,@Ordinal.mul]

@[macro_inline] def nextEC (S : Supply) (d : ℕ) (i : Fin L) (u : Bool)
    (l : Fin m) {P : Tail d m L} (e : Unit → EC P permit 16384) :
    EC (Board.turn (S.kit d m L).avoid i u l P) permit 32 :=
  (turnEC S d i u l (Guard.wrap P) (fun _ =>
    (e ()).adjust (Guard.spec_wrap _).symm)).adjust (by rw [Guard.spec_wrap])

@[macro_inline] def growEC (S : Supply) (d m L : ℕ) (hL : 0 < L)
    {q : Tail d m L} (base : Unit → EC q permit 16384) :
    ∀ s (hs : s ≤ 2*m),
    EC (Board.grow (S.kit d m L).rebuild (S.kit d m L).avoid hL q s hs) permit 16384 :=
  descend (P:=fun n => ∀ h : n ≤ 2*m,
      EC (grow (S.kit d m L).rebuild (S.kit d m L).avoid hL q n h) permit 16384)
    (fun _ _ => by rw [grow]; exact base ())
    (fun n ih h => by
      rw [grow]
      let i : Fin L := ⟨n%L,Nat.mod_lt _ hL⟩
      have a := nextEC S d i (target m n) (current h) (fun _ => ih () (by omega))
      split
      · exact ((refreshEC S d m L).seq a).up (by decide)
      · exact a.up (by decide))

end Names

end Rank2.OnlineInner

import Rank2.OnlineLocal.Trails
import Rank2.OnlineLocal.Needs
import Rank2.OnlineLocal.Must
import Rank2.Internal.YardRoom

/-! The size of an evolving trail is cached by the sparse set.
Every visit to a nonterminal round executes this comparison. -/
set_option autoImplicit false
namespace Rank2.Online
variable {A B : Wire} {I : Type} {p : Large.Flow A B I}

theorem Must.forest (h : Must p 1) : Needs (Local.takeFlow p) :=
  fun K _ _ f _ _ y _ D W _ k z _ => h K f y W D z k

end Rank2.Online

namespace Rank2.OnlineLocal.Visit
open Online Local Local.Round
variable {m : ℕ}

@[macro_inline] def roomAt (W : Wire) (k : ℕ) (S : Bag (Fin m)) :
    FF' (Yard.room (W:=W) k S.view) id 64 1 := by
  rw [Yard.room,S.card]
  exact (EF'.test (view:=id) (EC.le (.plus (.number S.count) (.number 1)) (.number (k^2)))
    (fun _ => EF.ret true) (fun _ => EF.ret false)).forest

theorem room_paid (W : Wire) (k : ℕ) (S : Area m) : Needs (Yard.room (W:=W) k S) :=
  Must.forest (Must.start _ _)

end Rank2.OnlineLocal.Visit

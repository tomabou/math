import Rank2.OnlineBatch.DyeQuery
import Rank2.Large.Colour

/-! Lazy DFS over an alternating forest. Each stack frame pays for both
possible recursive returns at its own edge scan. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

@[macro_inline] def record {X Y : Type} [Fintype X] (x : X) (y : Y) (hc : 0<c := by decide) :
    EF (Paint.record (W:=W) x y) c 1 :=
  EF.note (EC.addr x hc) y

@[noinline, nospecialize] def dfs (l : Reader E ℕ) (p : Prices n I) (o : OwnerMap n I E)
    (s fuel : ℕ) (x : E) (D : Finset E)
    (hc : 3*charge n I E ≤ c := by decide) :
    EF (Paint.dfs l.view p.view o.view (Cache.entry s) fuel x D) c 1 := by
  refine descend (P:=fun n => ∀ x D, EF (Paint.dfs l.view p.view o.view
    (Cache.entry s) n x D) c 1)
    (fun _ _ _ => EF.ret _) (fun a go x D => ?_) fuel x D
  have h := hc
  unfold charge at h
  let u := c/2
  rw [Paint.dfs]
  refine EF'.mount (k:=limit (Fintype.card (Slot n I))+6)
    (visit (c:=u) l p D o s x (by unfold u charge;omega)) ?_
    (Toll.finish (Toll.weaken (edges_lower _ _ _ _ _ _) (by
      have := Fintype.card_pos_iff.mpr (Nonempty.intro x)
      omega))) (by unfold u;omega) (by unfold u;omega)
  rintro ⟨_|j,b,hb⟩
  · dsimp only
    rw [← hb]
    exact (record x (b,none) (by omega)).mono le_rfl (by omega)
  dsimp only
  let e := o.access (p:=fun y => Paint.record (W:=Paint.Book n I E s) y y)
    (v:=id) (c:=c) (a:=1) j (fun y => record y y (by omega))
  refine EF'.bind (b:=3) e ?_
  rintro (_|y)
  · exact (record (x,j) (D,some [(x,j)]) (by omega)).mono le_rfl (by omega)
  refine EF'.bind (b:=1) (go () y D) ?_
  rintro ⟨B,_|r⟩
  · exact go () x B
  exact record (x,j) (B,some ((x,j)::r)) (by omega)

end Rank2.Online.Batch.Dye

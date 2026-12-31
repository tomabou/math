import Rank2.UniformForest.Schedule
import Rank2.UniformForest.Recipe
import Rank2.UniformForest.Connect

/-! Online services and ordinal panel readers for rebuilding a forest. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest Online
namespace Activation
open Rebuild
variable {A : Wire} {c d : ℕ}
    {M : Memory m p} {T : Task A d m p} {D : Sheet m}
    {E : Support m} {pins : Pointers E p} {a : Spots m p}
    {G : Kit d m} {r : Bank A (Line m) (Fin n)} {e : Fin n → Fin p}

structure Machine (G : Kit d m) (c : ℕ) where
  avoid : EC G.avoid c 512
  apart : ∀ n, EC (G.apart n) c 32

def machine (d m : ℕ) (hk : 2 ≤ k) (hc : 2048 ≤ c) :
    Machine (recipe d m k) c where
  avoid := OnlineFast.avoidRun hk d (m*4) 2 (by omega)
  apart n := OnlineFast.separateRun hk d (m*2) n hc

structure Desk (T : Task A d m p) (c b : ℕ) where
  alphabet : EC T.alphabet c b
  probe : EC T.probe c b
  live : EC T.live c b
  base : Reader T.depot.base c b
  room : 2*b+72 ≤ c

structure PanelData (e : Fin n → Fin p) (r : Bank A (Line m) (Fin n)) (c b : ℕ) where
  columns : Fin n → Fin p
  spec : ∀ j, columns j = e j
  read : ∀ i j, EC (r i j) c b

noncomputable def panel (G : Kit d m) (M : Memory m p) (T : Task A d m p)
    (s : Pointers E p) (e : Fin n → Fin p) (r : Bank A (Line m) (Fin n)) :
    Flow A (fun _ : Expansion m p => Expansion.Columns m p) :=
  .keep (.matrix r) (Expansion.run M s (.seq .fst T.alphabet)
    e .snd (.seq .fst T.probe) (Bank.pull .fst (Code.get T.live))
    (Bank.pull .fst T.core) (G.apart n) G.avoid)

@[macro_inline] def runPanel (x : Machine G c) (t : Desk T c b)
    (u : PanelData e r c b) (hd : Describes D M) (ha : a.Model pins) :
    FF' (panel G M T pins e r)
      (Stamp.view (M:=M) (pins:=pins) (e:=e)) c (98*m+3*b+680) := by
  have hc := t.room
  let w : Feeds (.seq .fst T.alphabet) e (.snd (B:=Mat (Line m) (Fin n)))
      (.seq .fst T.probe) (Bank.pull .fst (Code.get T.live))
      (Bank.pull .fst T.core) (G.apart n) G.avoid c (b+2) :=
    { alphabet := by emit_ec [t.alphabet]
      map := u.columns
      spec := u.spec
      panel := by emit_ec
      probe := by emit_ec [t.probe]
      live := by intros; emit_ec [t.live]
      core := by intros; emit_ec [t.base.slot]
      apart := x.apart n
      avoid := x.avoid
      floor := by omega }
  have hr : EC (Code.matrix r) c 6 := by emit_ec [u.read]
  exact (FF'.keep hr (w.expand hd ha)).pad (by omega)

end Activation
end Rank2.UniformForest

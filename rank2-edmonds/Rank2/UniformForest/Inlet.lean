import Rank2.UniformForest.Shield

/-! An ordinal count is a runtime natural, with a proof that it is
the size of the implicit (and possibly nested) pivot-index type. -/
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
    {G : Kit d m}

variable {I : Type} [Fintype I] {f : I → Fin p} {s : Bank A (Line m) I}

structure Inlet (f : I → Fin p) (s : Bank A (Line m) I) (c b : ℕ) where
  size : ℕ
  count : size = Fintype.card I
  columns : Fin size → Fin p
  spec : ∀ j, columns j = Rebuild.map f (Fin.cast count j)
  read : ∀ i j, EC (Rebuild.arrange f s i (Fin.cast count j)) c b

theorem Inlet.identify {g : Fin n → Fin p} {h : Bank A (Line m) (Fin n)}
    (hn : n = Fintype.card I)
    (hg : ∀ j, g j = Rebuild.map f (Fin.cast hn j))
    (hh : ∀ i j, h i j = Rebuild.arrange f s i (Fin.cast hn j))
    {P : ∀ k, (Fin k → Fin p) → Bank A (Line m) (Fin k) → Type 1}
     : P n g h = P (Fintype.card I) (Rebuild.map f) (Rebuild.arrange f s) := by
  subst n
  rw [← show g = Rebuild.map f from funext hg,
    ← show h = Rebuild.arrange f s from funext fun i => funext (hh i)]

@[macro_inline] def wakeRun (x : Machine G c) (t : Desk T c b)
    (u : Inlet f s c b) (hd : Describes D M) (ha : a.Model pins) :
    FF' (Rebuild.wake G M T pins f s)
      (Stamp.view (M:=M) (pins:=pins) (e:=Rebuild.map f)) c (98*m+3*b+680) := by
  exact Eq.mp (Inlet.identify (g:=u.columns) (h:=fun i j => Rebuild.arrange f s i (Fin.cast u.count j)) (P:=fun _ a r =>
    FF' (panel G M T pins a r) (Stamp.view (M:=M) (pins:=pins) (e:=a))
      c (98*m+3*b+680)) u.count u.spec (fun _ _ => rfl))
      (drive (r:=fun i j => Rebuild.arrange f s i (Fin.cast u.count j)) (e:=u.columns) x t ⟨u.columns,fun _ => rfl,u.read⟩ hd ha)

end Activation
end Rank2.UniformForest


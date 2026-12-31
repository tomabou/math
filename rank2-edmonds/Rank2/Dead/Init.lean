import Rank2.Internal.DeltaRetire
import Rank2.Internal.DeltaEnabled
import Rank2.Dead.Repair
import Rank2.IndexTree.Init
/-! A pair of indices for the two read-only tests. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}
open Finset
open scoped Classical
variable {s : Shelf m k} {f f' : Jobs m}

namespace Lens
variable {E E' : Finset (Line m)} {z : Fin d → K} {V V' : Line m → Line m → K}
  {a₀ b₀ y₀ : Index m K} {R : Fin (2*m) → Fin (2*m) → Fin (2*m)}
  {P₀ : ℕ[X]} {label : Fast.Labels d (2*m)}
open Internal Code
variable [DecidableEq K] {b : ℕ}

abbrev Banks (m : ℕ) := Both (Index m) (Index m)
abbrev Std (d m : ℕ) := Both (Keys.Tree.Aux d (2*m)) (Source m)
abbrev Edit (d m : ℕ) := Both (Std d m) (Banks m)

def pairOK (g : Gauge K) (h : ℕ) (B : Mid m K) (l : Log m K)
    (E : Finset T) (t : Banks m K) :=
  Indexed g h B (dormant l.flat.toRoute K) t.1 ∧
  Indexed g h B (enabled l (l.page.active \ E)) t.2



variable {X : Wire} {t₀ : Banks m K}

def init (X : Wire) (m : ℕ) : Code X (Banks m) :=
  .pair ((tree m).init (2*m)) ((tree m).init (2*m))

def initW (m : ℕ) := 2*((tree m).count*(6*(2*m)+1))

theorem init_ok (hh : 2 ≤ h) (x : X K) (B : Mid m K) (g : Gauge K) :
    ∃ t, Cost g (init X m) x t (initW m) h ∧
      pairOK g h B (Book.fresh m (Handle m) K) ∅ t := by
  obtain ⟨y,hy,hs⟩ := Keys.Tree.init_ok (A:=X) hh g x (2*m) (tree m)
  refine ⟨(y,y),(hy.pair hy).weaken (by unfold initW;omega) (by omega),?_,?_⟩
  · apply hs.change
    intro e _ i
    rw [off_entry]
    simp [Book.fresh,Flat.unit]
  · apply hs.change
    intro e _ i
    simp [outgoingTable,enabled,Book.fresh,Book.page]

def bake (a : Fast.Labels d (2*m)) (u u' : Cover m) (E : Finset T) :
    Code (Edit d m) (Banks m) :=
  .pair (.seq (.pair .fst (.seq .snd .fst)) (Delta.recover a u.route u'.route))
    (.seq (.pair .fst (.seq .snd .snd)) (Delta.applyAll a u u' E))

def cleanCount (l l' : Log m K) (E : Finset T) :=
  2*(l'.flat.toRoute.dead \ l.flat.toRoute.dead).card +
  (diff (l.page.active \ E) l'.page.active).card

omit [DecidableEq K] [Field K] in
theorem cleanCount_le (l l' : Log m K) (f : Jobs m) :
    cleanCount l l' f.skip + (l'.page.stored \ l.page.stored).card ≤ alterations l l' f := by
  have := size_diff (l.page.active \ f.skip) l'.page.active
  unfold cleanCount alterations;omega

end Lens
end Rank2.Local

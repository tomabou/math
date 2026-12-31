import Rank2.OnlineLocal.Partition
import Rank2.Internal.SeatLinks
import Rank2.Probe.Math
import Rank2.IndexQuery.Multi

/-! Test the outgoing columns of the small system by the dynamic index. -/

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

namespace Lens
variable {s : Layout m q} {H : Flat q K} {u₀ v₀ : Line q → K} {g : Gauge K} {h h' : ℕ}
  {z : Fin d → K} {α β : Fin 2}

open Code Internal Large Large.Flow
variable [DecidableEq K] {vT : Line m → Line m → K}
  {E : Finset (Line m)} {A₀ : Wire}

abbrev tree (m : ℕ) := OnlineLocal.tree m
abbrev Index (m : ℕ) := (tree m).Bank (2*m)

def outgoingTable (B : Mid m K) (V : T → T → K) : Matrix (Fin (2*m)) T K :=
  of fun i e => (B *ᵥ V e) ((Square.equiv m).symm i)

def Indexed (g : Gauge K) (h : ℕ) (B : Mid m K) (V : T → T → K) (u : Index m K) :=
  Keys.Tree.Sound g h (outgoingTable B V) (tree m) u

def Success (B : Mid m K) (a : T → K) (P : Area m) (V : T → T → K) (E : Finset T) :
    Option T → Prop
  | none => ∀ e ∉ E, Stops B P a (V e)
  | some e => e ∉ E ∧ ¬ Stops B P a (V e)

abbrev Question (m q : ℕ) := Both (Flat.Weights q) (Index m)

open Layout.Seat

def look (s : Layout m q) (C : Route q) (E : Finset T) :
    Flow (Question m q) (Question m q) (Option T) :=
  (Layout.Seat.links s C).bind fun l =>
    Keys.Tree.many (tree m) E (fun i : Position s => Square.equiv m (source s i))
      (fun i => Square.equiv m (l.2 i))
      (fun i => .atIdx (.seq .arg .fst) i.val) (.seq .arg .snd) l.1

variable {b₀ : Index m K}

def depth (m : ℕ) := Keys.Tree.limit (Line m) + 1
def findW (m q e : ℕ) := 2*q*(14+260*depth m*(e+1))

theorem look_ok (hs : Correct s B a H) (hb : Indexed g h B vT b₀)
    (hw : ∀ i, height g (H.wt i) ≤ h) (E : Finset T) :
    ∃ o, Success B a s.area vT E o ∧
      Holds (look s H.toRoute E) (height g) (H.wt,b₀) (H.wt,b₀) o
        (findW m q E.card) (Keys.Tree.checkH h) := by
  let x := fun i : Position s => Square.equiv m (source s i)
  let y := fun i : Position s => Square.equiv m (partner s H.toRoute i)
  have hscan := Layout.Seat.links_ok (W:=Index m) s b₀ hs.valid hw
  have hh : Low g h (Question m q) (H.wt,b₀) := ⟨hw,Keys.Tree.Sound.low hb⟩
  have ht := Cost.arg hh
  have hu := OnlineLocal.built m
  obtain ⟨o,ho,hp⟩ := Keys.Tree.many_ok hu.1 hb x y
    (fun i : Position s => ht.left.get i.val) ht.right E (positions s)
  refine ⟨o,?_,(hscan.bind hp).weaken ?_ (by unfold Keys.Tree.checkH;omega)⟩
  · have he (e : T) :
        (∀ j ∈ positions s, outgoingTable B vT (x j) e =
          H.wt j.val*outgoingTable B vT (y j) e) ↔ Stops B s.area a (vT e) := by
      rw [←hs.out,←hs.rules]
      constructor
      · intro hy i
        obtain ⟨u,rfl⟩ := onto s i
        simpa only [x,y,outgoingTable,of_apply,Equiv.symm_apply_apply,
          partner_eq,pin_index,show (pin s u).val = source s u from rfl] using hy u (mem_positions s u)
      · intro hi u _
        simpa only [x,y,outgoingTable,of_apply,Equiv.symm_apply_apply,
          partner_eq,pin_index,show (pin s u).val = source s u from rfl] using hi (pin s u)
    cases o with
    | none =>
      intro e hn
      exact (he e).mp (ho _ (by rw [hu.2.1];simp) hn)
    | some e =>
      obtain ⟨_,hn,j,hj,hh'⟩ := ho
      exact ⟨hn,fun h => hh' ((he e).mpr h j hj)⟩
  · have hcost := Nat.mul_le_mul (length_le s) (Nat.add_le_add_left
      (Nat.mul_le_mul_right (E.card+1) (Nat.mul_le_mul_left 260 (Nat.succ_le_succ hu.2.2))) 2)
    rw [show findW m q E.card = 24*q+2*q*(2+260*depth m*(E.card+1)) by
      unfold findW;ring]
    exact Nat.add_le_add_left hcost _

end Lens
end Rank2.Local

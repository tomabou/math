import NR53.SeatPrice
import NR53.FastFirst

/-! The first maximum tie and its signed dictionary are read from
the same normalization. Normalizing the two legs never changes any
completed selection on the original input. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew Wedge
variable {F : Type} [Field F] {r p m : ℕ} {A B : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
  {a : Fin r → ℤ} {b : Fin p × Bool → ℤ} {w : Fin p → ℤ} {L : Prices r m}
open Front Skew.Hubs
variable {n : ℕ} {D : Family F (Fin n) (Name p S)} {H : Type}
  {R : Hubs D H} {x : PricedData F} {g : Fin n → Prop}
  {place : End p S → Fin n}

abbrev Key (F : Type) := PricedData F × Mem ℕ

def Presents (A : Mat F r p) (J : Selection p) (S : Selection r) (w : Fin p → ℤ)
    (L : Prices r m) (y : Key F) :=
  ∃ (B : Mat F r p) (n : ℕ) (D : Family F (Fin n) (Name p S))
    (R : Hubs D (Name p S)) (e : LocalAxes J S ≃ Fin r)
    (place : End p S → Fin n) (g : Fin n → Prop),
    (∀ K T, Completed B K T ↔ Completed A K T) ∧ SignedChart B e w L R place g y.1 ∧
      ∀ i : ↥S, y.2 i.val.val = (R.tip (.inr i)).val

variable [DecidableEq F]

def post (s : State F) (u v : Mem ℤ) : Key F :=
  let o := roster s
  ((materialize o (coords s.1 o),pivotCosts o u v),slots s.1.rows o)

theorem post_spec (s : State F) {m : ℕ} {L : Prices s.1.rows m}
    {A : Mat F s.1.rows s.1.pairs} {u v : Mem ℤ}
    (h : Axial A s.1.weight s.1.matrix (fun i => u i.val)
      (fun j => v (2*j.1.val+leg j.2)))
    (t : ∀ i, u i.val = -(2*L.price i))
    (b : Tight A s.1.weight L ∅ univ (s.1.decode s.2.1) (singles s)) :
    Presents A (s.1.decode s.2.1) (singles s) s.1.weight L (post s u v) := by
  have valid : Valid s := (same_completed h.plane _ _).mpr b.basis
  obtain ⟨o⟩ := valid.order
  have p := Order.physical s.1 o valid
  refine ⟨_,_,_,_,_,_,_,same_completed h.plane,
    signed_price h t b p o.place.surjective (o.flat _).input (o.pivot_cost u v),?_⟩
  intro i
  rw [p.tip_slot]
  exact o.slot i

end NR53.Ordinary

namespace NR53.Legs
open Finset Ordinary
variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}

def normalized (x : Data F) : Input F := (x.1.1,(beginTable x).1,x.1.2.2)

def solved (x : Data F) : State F := (normalized x,initialPeak x)

def dictionary (x : Data F) : Key F := post (solved x) (beginTable x).2.1 (beginTable x).2.2

theorem start_spec (x : Data F) (D : Prices x.1.rows m) (pos : 0 < x.1.rows)
    (eq : ∀ i, D.price i = x.2 i.val) (w : Weak x.1.matrix x.1.weight D) :
    Valid (solved x) ∧ MaxTie x.1.matrix x.1.weight D ∅ univ (x.1.decode (initialPeak x).1)
      (singles (x.1,initialPeak x)) ∧
    Presents x.1.matrix (x.1.decode (initialPeak x).1) (singles (x.1,initialPeak x))
      x.1.weight D (dictionary x) := by
  obtain ⟨h,t⟩ := correct x D pos eq w
  have q := initial_correct x D pos eq w
  refine ⟨(same_completed h.plane _ _).mpr q.1.basis,q,?_⟩
  exact post_spec (solved x) (L := D) h (fun i : Fin x.1.rows => by rw [eq]; exact t i) q.1

end NR53.Legs

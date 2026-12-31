import NR53.Curved
import NR53.PinGuide
import NR53.Earliest

/-! Root input, its tight subproblem and the available time window.
The length limit of each axis is the horizon for ordinary or growing
parts and the remaining length for a shrinking part. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution}
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n}

/-- Data and axis prices, followed by the source price, the horizon
and the available contraction lengths. -/
abbrev Drive (F : Type) := PricedData F × ℤ × ℕ × Mem ℕ

def lightSource (y : Drive F) (i : ℕ) :=
  if y.2.1 + y.1.2 i = 0 then y.1.1.2.2.2 i else 0

def litData (y : Drive F) : Data F :=
  let z := trim y.1.1 y.1.2
  (z.1,z.2.1,z.2.2.1,tab 0 y.1.1.1.1 (lightSource y))

def rootMap (y : Drive F) := guided (litData y)
def eqRow (D : Family F (Fin n) U) (y : Drive F) (i : Fin n) :=
  if y.2.1 + y.1.2 i = 0 then D.c i else 0
def startHubs (R : Hubs D H) (y : Drive F) :=
  (newHubs R y.1.2).inputRow (eqRow D y)

structure OnRoot (R : Hubs D H) (y : Drive F) : Prop where
  data : InputOK R y.1.1
  pair : Covers D y.1.2
  base : ∀ i : Fin n, D.c i ≠ 0 → 0 ≤ y.2.1 + y.1.2 i
  same : ∀ i : Fin n, tint (y.1.2 (R.hub (R.ofAxis i))) = tint (y.1.2 i)

namespace OnRoot
variable {y : Drive F} (h : OnRoot R y)
include h

omit [DecidableEq F] [Fintype U] in
theorem scene :
    Scene (startHubs R y) D.B D.c (evalAt n y.1.2) y.2.1 :=
  ⟨D.form,h.pair,h.base,trim_at D y.1.2,fun _ => rfl,h.same⟩

omit [DecidableEq F] [Fintype U] in
theorem lit : InputOK (startHubs R y) (litData y) := by
  have z := h.data.trimmed_ok y.1.2
  refine ⟨z.length,z.bound,z.hub,z.mat,?_,z.color,?_⟩
  · intro i
    change tab 0 y.1.1.1.1 (lightSource y) i.val = eqRow D y i
    rw [tab_in _ _ (show i.val < y.1.1.1.1 by rw [h.data.length]; exact i.isLt),
      lightSource,eqRow,h.data.input]
  · obtain ⟨q,v⟩ := h.data.mono
    refine ⟨q,fun i e => v i ?_⟩
    change eqRow D y i ≠ 0 at e
    unfold eqRow at e
    split at e
    · exact e
    · exact (e rfl).elim

theorem guide [Fintype H] :
    ∃ E : (startHubs R y).Resolution, ∃ g : Guide E, Shows (rootMap y) g :=
  guided_map h.lit

end OnRoot

theorem lit_cost {I : Type*} (y : I → Drive F) :
    Paid F y (fun k => litData (y k)) (fun k => aspect (y k).1.1) := by
  have b : Budget (fun k => aspect (y k).1.1) := fun _ => aspect_bound _
  have u := Paid.input (F := F) (a := y) (T := fun k => aspect (y k).1.1)
  have d := u.fst.seq (paid_trim _)
  have a := Fixed.var (F := F) (X := Drive F)
  have v := Fixed.var (F := F) (X := Drive F × ℕ)
  have f := v.fst.fst
  have e := (v.fst.snd.fst.plus (f.snd.get v.snd)).sameInt (.int 0)
  have t := Fixed.by_test e (f.fst.snd.snd.snd.get v.snd) (.lit 0)
  have q := a.fst.fst.fst.fst.payTab (.lit 0) t y b (fun _ => (aspect_box _).2.1)
  exact d.fst.pair (d.snd.fst.pair (d.snd.snd.fst.pair q))

theorem root_cost {I : Type*} (y : I → Drive F) :
    Paid F y (fun k => rootMap (y k)) (fun k => aspect (y k).1.1) :=
  (lit_cost y).seq (guided_cost _)

end NR53.Front

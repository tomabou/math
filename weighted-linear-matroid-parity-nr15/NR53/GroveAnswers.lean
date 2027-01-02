import NR53.GroveAscend

/-! A table indexed by original slot numbers. Each returned row has a single witness in its own odd kernel. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested
open Finset

namespace Grove
variable {w : Grove} {r t i j k m : ℕ}
open Matrix Skew Wedge Wedge.Spin
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] {X : List I}
  {e : I ≃ Fin w.width} {A : Form F (I → F)} {C G : Grid F}

abbrev Value (F : Type) := Mem ℕ × Grid F
abbrev Request (F : Type) := Grove × Grid F × Grid F

def pack (w : Grove) (C G : Grid F) (t : ℕ) : Value F :=
  let v := w.piece t
  (bucket v.slot (fun _ => true) v.len,v.serve C G)

def logbook (w : Grove) (C G : Grid F) :=
  scan ((fun _ => ((fun _ => 0),fun _ _ => 0)) : Mem (Value F))
    (fun t a => store a (w.roots.2 t) (w.pack C G t))

def answers (w : Grove) (C G : Grid F) : Grid F :=
  let table := w.logbook C G w.roots.1
  tab (fun _ => 0) w.count (fun o =>
    let z := table (w.tops o)
    z.2 (z.1 o - 1))

theorem recorded (a : t < m) (b : m ≤ w.roots.1) :
    w.logbook C G m (w.roots.2 t) = w.pack C G t := by
  induction m with
  | zero => omega
  | succ m ih =>
    change store (w.logbook C G m) (w.roots.2 m) (w.pack C G m) _ = _
    by_cases u : t = m
    · rw [u,store_same]
    · rw [store_other _ _ (fun h => u (root_inj (a.trans_le b) b h)),ih (by omega) (by omega)]

theorem index_at (a : r < (w.piece t).len) :
    (w.pack C G t).1 ((w.piece t).slot r) = r+1 := by
  rcases bucket_good (w.piece t).slot (fun _ => true) (w.piece t).len ((w.piece t).slot r)
    with ⟨_,u⟩|⟨j,b,_,e,f⟩
  · exact (u _ a rfl rfl).elim
  · have d : j = r :=
      (enumerate_spec (fun i => decide (w.tops i = w.roots.2 t)) w.count).inject _ b _ a e
    subst j
    exact f

theorem answer_at (a : t < w.roots.1) (b : r < (w.piece t).len) :
    w.answers C G ((w.piece t).slot r) = (w.piece t).serve C G r := by
  obtain ⟨l,p⟩ := is_slot b
  rw [answers,tab_in _ _ l,p,recorded a le_rfl]
  change (w.pack C G t).2 ((w.pack C G t).1 ((w.piece t).slot r)-1) = _
  rw [index_at b,Nat.add_sub_cancel]
  rfl

theorem Sound.response (g : w.Sound) (a : i < w.count)
    (m : ∀ v, v ∈ X ↔ (w.chosen (e v).val && w.mask i (e v).val) = true)
    (b : ∀ i ∈ X, ∀ j, C (e i).val (e j).val = physical A i j)
    {f : Module.Dual F (I → F)} (u : ∀ v, G i (e v).val = f (axis F v))
    {y : Option (Chosen X) → F} (v : oddMatrix A X f *ᵥ y = 0) (z : y ≠ 0) :
    ∃ q, oddMatrix A X f *ᵥ q = 0 ∧ q ≠ 0 ∧
      ∀ j, w.answers C G i (e j).val = raised A X f q j := by
  obtain ⟨t,l,h⟩ := g.listed a
  obtain ⟨r,d,p⟩ := occurs a
  rw [← h] at d p
  change (w.piece t).slot r = i at p
  have c : Strip.At (w.piece t) e r X := by
    refine ⟨g.ascends _,d,fun j => ?_⟩
    rw [Strip.hit,p]
    exact m _
  rw [← p,answer_at l d]
  exact c.hit_at b (by rw [p];exact u) v z

end Grove
end NR53.Nested

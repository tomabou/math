import GMP.Compact.Certificate

/-!
# Completing an execution after removing repeated labels

Three copies of a four-label graph are accompanied by eleven isolated
vertices. The cutoff of eight is below the original number of labels
and above the number of surviving types. The key cover is used only
to prove termination at a visible exit. The input is a flat array.
-/

namespace GMP.Repeated

open Finset Execution

/-- Any list of at most L labels covering the input's key classes
suffices, even if some of the covering labels will be discarded. -/
theorem covered {n m k L : ℕ} {a : Array ℕ} (h : Endpoints.Valid n m a)
    (which : Fin k → Fin m) (cover : ∀ p, ∃ i,
      (Endpoints.graph h).key p = (Endpoints.graph h).key (which i)) (bound : k ≤ L) :
    ∃! z : Log Shortcut.Answer, Compact.Certificate L (Endpoints.graph h) (n,a) z := by
  let H := Endpoints.graph h
  have sub : H.retained ⊆ univ.image (fun i => H.representative (which i)) := by
    intro p hp
    obtain ⟨i,eq⟩ := cover p
    exact mem_image.mpr ⟨i,mem_univ _,
      (H.representative_eq_iff.mpr eq.symm).trans (H.mem_retained.mp hp).2⟩
  apply Compact.complete L h
  exact (card_le_card sub).trans (card_image_le.trans
    ((card_univ.trans (Fintype.card_fin k)).le.trans bound))

def data : Array ℕ := #[
  0,4,1,4, 0,1,0,2, 1,3,3,4, 1,2,2,4,
  0,4,1,4, 0,1,0,2, 1,3,3,4, 1,2,2,4,
  0,4,1,4, 0,1,0,2, 1,3,3,4, 1,2,2,4]

theorem valid : Endpoints.Valid 16 12 data := by decide

def G := Endpoints.graph valid

private def label (i : Fin 4) : Fin 12 := ⟨i.val,by omega⟩
private def base (p : Fin 12) : Fin 4 := ⟨p.val % 4,by omega⟩

/-- The returned mask and all events constitute the execution of the
compiled algorithm for every choice of the general continuation. -/
theorem full {L : ℕ} (lo : 4 ≤ L) :
    ∃! z : Log Shortcut.Answer, Compact.Certificate L G (16,data) z := by
  have copy : ∀ p b, G.edge (p,b) = G.edge (label (base p),b) := by decide
  exact covered valid label (fun p => ⟨base p,G.key_eq_of_raw_eq (copy p)⟩) lo

example : ∃! z : Log Shortcut.Answer, Compact.Certificate 8 G (16,data) z :=
  full (by decide)

#print axioms full

-- Execute both observers. Only the second trace includes a lifted answer.
#guard
  let z := Shortcut.inspect (Shortcut.tests 8) (16,data)
  z.parts.map List.length == [1530,2439,2349,45] && match z.answer with
    | .inl _ => false
    | .inr x => x == (16,data)

#guard
  let z := Compact.probe 8 (16,data)
  z.2.length == 15466 && match z.1 with
    | .inl a => a == #[false,true,true,false,false,false,false,false,false,false,false,false]
    | .inr _ => false

end GMP.Repeated


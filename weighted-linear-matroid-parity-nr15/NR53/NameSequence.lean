import NR53.PreimageNames
import NR53.ReelRange
import NR53.ReelRemap

/-! Recovering a list in storage order from a certified directory of addresses. -/
set_option autoImplicit false
noncomputable section
namespace NR53

variable {F X : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}

namespace Names
variable {b : Ids} {v : X → ℕ} (h : Names b v)

def seq : List X := List.ofFn h.choose

theorem length : h.seq.length = b.1 := List.length_ofFn

theorem all (x : X) : x ∈ h.seq := by
  rw [seq,List.mem_ofFn]
  exact h.choose.surjective x

theorem distinct : h.seq.Nodup := by
  rw [seq,List.nodup_ofFn]
  exact h.choose.injective

theorem encoded :
    Reel.image 0 v h.seq = Reel.image 0 id ((List.range b.1).map b.2) := by
  have e : h.seq.map v = (List.range b.1).map b.2 := by
    apply List.ext_getElem
    · simp only [List.length_map,h.length,List.length_range]
    intro i hi _
    simp only [List.length_map,h.length] at hi
    simp only [seq,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact h.choose_spec ⟨i,hi⟩
  rw [← e,Reel.remap];rfl

theorem paid {D : I → Type} {a : I → Ids} {e : ∀ i, D i → ℕ}
    (p : ∀ i, Names (a i) (e i)) (u : Budget T) (q : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => Reel.image 0 (e i) (p i).seq) T := by
  have z := (Paid.input (a := a)).fst.seq (Reel.paid_range (F := F) (n := fun i => (a i).1) u q)
  have r : Paid F a (fun i => Reel.image 0 id ((List.range (a i).1).map (a i).2)) T :=
    Reel.map (a := a) (l := fun i => List.range (a i).1) (f := fun _ => id) (d := fun _ => 0)
      (e' := fun _ => id) (m := fun i => (a i).2) u
      (fun i => by rw [List.length_range];exact q i) z (.num 0)
      (Fixed.var.fst.snd.get Fixed.var.snd) (fun _ _ _ => rfl)
  exact r.congr fun i => (p i).encoded.symm

end Names

end NR53

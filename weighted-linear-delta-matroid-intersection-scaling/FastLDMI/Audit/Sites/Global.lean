import FastLDMI.Audit.Sites.Fork
import FastLDMI.Gale.Sheet

/-!
The only global ambient scan on Gale's print path is the pre-existing
`Gale.write` on the supplied axis. Its charged loop produces both a
list and an addressable bit mask. Even arbitrary initial contents are
overwritten at every queried address.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

def writeBoth (p : V → Measured Bool) (old : V → Bool) :
    List V → Measured (List V × (V → Bool))
  | [] => ⟨([],old),steps [.read,.jump,.write]⟩
  | i::l =>
    let b := p i
    let z := writeBoth p old l
    ⟨(if b.result then i::z.result.1 else z.result.1,Function.update z.result.2 i b.result),
      b.time+z.time+steps [.read,.jump,.read,.read,.jump,.read,.jump,.read,.write,
        .read,.jump,.read,.write,.write,.add,.write]⟩

theorem writeBoth_exact (p : V → Measured Bool) (old : V → Bool) (l : List V) :
    let t := writeBoth p old l
    let w := Gale.write p l
    t.result.1 = w.result ∧ t.time = w.time ∧ ∀ i ∈ l, t.result.2 i = (p i).result := by
  induction l with
  | nil => exact ⟨rfl,rfl,by simp⟩
  | cons x l ih =>
    obtain ⟨a,b,c⟩ := ih
    simp only [writeBoth,Gale.write,a,b,true_and]
    intro i h
    by_cases e : i = x
    · subst i; simp
    rw [Function.update_of_ne e]
    exact c i ((List.mem_cons.mp h).resolve_left e)

theorem emitted (d : Axis V) (p : V → Measured Bool) :
    Ready d (Gale.write p d.indices).result := by
  rw [Gale.write_val]
  have v : Ready d d.indices := by
    unfold Ready order
    exact (List.filter_eq_self.mpr (fun i h => by simpa using h)).symm
  exact v.filter _

theorem written (d : Axis V) (p : V → Measured Bool) (old : V → Bool) :
    let t := writeBoth p old d.indices
    let w := Gale.write p d.indices
    t.result.1 = w.result ∧ t.time = w.time ∧ Ready d w.result ∧
      ∀ i, t.result.2 i = decide (i ∈ w.result.toFinset) := by
  obtain ⟨a,b,c⟩ := writeBoth_exact p old d.indices
  refine ⟨a,b,emitted d p,fun i => ?_⟩
  rw [c i (d.contains i)]
  apply Bool.eq_iff_iff.mpr
  simp [Gale.write_val,d.contains]

end FastLDMI.Audit.Sites

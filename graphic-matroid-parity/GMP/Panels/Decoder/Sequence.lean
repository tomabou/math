import GMP.Panels.Decoder.Written
import GMP.Tour.Indexing

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


open GMP.Tour.Order GMP.Shell

variable {key : Digit} {idx : Array ℕ} {S : Stroke p}

/-- The indexing routine induces an honest permutation, including
when several keys coincide. -/
theorem permutation (ord : Indexing key p idx) :
    ∃ π : Equiv.Perm (Fin p), Encodes idx (Fin.val ∘ π) ∧
      Monotone (fun i => (key (π i).val).1) := by
  let f : Fin p → Fin p := fun i => ⟨load idx i.val,ord.bound i.isLt⟩
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.ext (ord.inj i.isLt j.isLt (congrArg Fin.val eq))
  let π := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  refine ⟨π,⟨ord.size,fun i => ?_⟩,fun _ j le => ord.le le j.isLt⟩
  change idx[i.val]? = some (load idx i.val)
  simpa using get_load idx i.val (by rw [ord.size]; exact i.isLt)

theorem timeline (ord : Indexing key (2*p) idx)
    (correct : ∀ e, (key (address e)).1 = S.rank e) :
    ∃ U : S.Timeline, U.order idx := by
  obtain ⟨π,read,inc⟩ := permutation ord
  let C := π.trans (labels p)
  have eq (i) : (key (π i).val).1 = S.rank (C i) := by
    simpa [C] using correct (C i)
  have strict : StrictMono (S.rank ∘ C) := by
    intro i j lt
    have le := inc lt.le
    simp only [eq] at le
    exact le.lt_of_ne (fun h => lt.ne (C.injective (S.rank_inj h)))
  refine ⟨⟨C,strict⟩,read.1,?_⟩
  intro i
  simpa [C,Function.comp_def] using read.2 i

end GMP.Panels.Decoder

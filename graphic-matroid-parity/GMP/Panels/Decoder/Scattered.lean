import GMP.Panels.Decoder.Scatter

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


theorem scatter_step (hT : EdgesOf T I) (hu : Bits u M)
    (ha : Bits a L) (x : Fin p) :
    let z := scatterAt x.val ((p,I,M),L)
    z.1.1 = (p,I,M) ∧ Bits (fun v => a v + incidence T v x * u x) z.1.2 ∧ z.2 ≤ 15 := by
  obtain ⟨l,hl⟩ := bump_spec ha (T x).1 (u x)
  obtain ⟨r,hr⟩ := bump_spec l (T x).2 (u x)
  simp only [scatterAt,frame,Cost.bind,Cost.read,hT.2 x,hu.2 x,Option.getD_some]
  refine ⟨trivial,?_,by omega⟩
  simpa only [incidence,one,add_mul,add_assoc] using r

theorem scatter_spec (hT : EdgesOf T I) (hu : Bits u M) :
    let z := Decoder.scatter (p,I,M)
    z.1.1 = (p,I,M) ∧ Bits (demand T u) z.1.2 ∧ z.2 ≤ 8+p*20 := by
  let d (i : ℕ) (v : Fin (p+1)) := part (fun x => incidence T v x * u x) i
  let P := fun i (s : Scatter) => s.1 = (p,I,M) ∧ Bits (d i) s.2
  have init : P 0 ((p,I,M),Array.replicate (p+1) 0) := by
    refine ⟨rfl,by simp,?_⟩
    intro j
    rw [Array.getElem?_eq_getElem (by simpa using j.isLt)]
    simp [d,part_zero]
  have step (i) (hi : i < p) (s : Scatter) (old : P i s) :
      P (i+1) (scatterAt i s).1 ∧ (scatterAt i s).2 ≤ 15 := by
    rcases s with ⟨h,l⟩
    obtain ⟨rfl,hs⟩ := old
    obtain ⟨eq,ok,c⟩ := scatter_step hT hu hs ⟨i,hi⟩
    have next : d (i+1) = fun v => d i v + incidence T v ⟨i,hi⟩ * u ⟨i,hi⟩ :=
      funext fun v => part_next (fun x => incidence T v x * u x) ⟨i,hi⟩
    exact ⟨⟨eq,next.symm ▸ ok⟩,c⟩
  obtain ⟨ok,tm⟩ := loop_bound P init step
  have eq : d p = demand T u := by funext v; simp [d,demand,part_last]
  simp only [P,eq] at ok
  simp only [Decoder.scatter,scatterInit,scatterLoop,Cost.bind,Cost.extend,alloc,add]
  refine ⟨ok.1,ok.2,?_⟩
  omega

end GMP.Panels.Decoder

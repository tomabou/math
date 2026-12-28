import GMP.Panels.KeyLoad

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)


open Matrix

theorem wave_here {i : ↥B.U} (w : Harmonic.Wave t h.K0 i.val C) : B.Here C := by
  intro x nz
  rw [B.W_iff]
  exact (w.pure _ nz).imp_left (fun (e : x = i.val) => e.symm ▸ i.property)

theorem restriction (here : B.Here C) (i : ↥B.U) (w : Harmonic.Wave t h.K0 i.val E) :
    (B.K *ᵥ fun j : ↥B.U => C j.val) i = ∑ x, C x * Harmonic.face t E x := by
  have term (x : Node n m) :
      C x * Harmonic.face t E x = h.majorPart C x * h.K0 x i.val := by
    rw [w.image,majorPart]
    split
    · rfl
    next m => simp [h.K0_minor m]
  simp only [term]
  rw [B.original_sum here (fun x => h.K0 x i.val),Matrix.mulVec,dotProduct]
  exact sum_congr rfl fun j _ => by rw [mul_comm,h.K0_symm]; rfl

theorem solve_K (run : Change.Lineage G.matrix s t h.code)
    (valid : B.Unused c₁) (sol : B.Solves c₁ C) :
    B.K *ᵥ (fun j : ↥B.U => C j.val) = B.vector c₁ := by
  funext i
  let E := h.wave run (B.U_major i.property)
  have w := h.waveform run (B.U_major i.property)
  have area : B.Here E := B.wave_here w
  have kill : h.Killed E := fun _ me => h.reply_nil w me
  rw [B.restriction sol.here i w,Harmonic.symmetric]
  have eq : ∑ x, E x * Harmonic.face t C x = ∑ x, E x * B.load c₁ x := by
    apply sum_congr rfl
    intro x _
    by_cases nz : E x = 0
    · simp [nz]
    rw [sol.solves x (area x nz)]
  rw [eq,B.sum_load run area kill valid]
  rw [sum_eq_single i]
  · rw [show E i.val = 1 from w.unit,one_mul]
  · intro j _ diff
    apply mul_eq_zero_of_left
    by_contra nz
    exact h.major_dummy ((w.pure _ nz).resolve_left (fun e => diff (Subtype.ext e)))
      (B.U_major j.property)
  simp


end Bag
end GMP.Panels.FrozenChart

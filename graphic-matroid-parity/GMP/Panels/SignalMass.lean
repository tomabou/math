import GMP.Panels.SignalResponse
import GMP.Panels.UnlistedTrace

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

def symbol : Option (Node n m) → SignalSpace n m
  | none => 0
  | some x => atom x

noncomputable def clear (_h : FrozenChart G s t k a) (C : SignalSpace n m) (x : Node n m) :=
  if t.Sealed x then 0 else C x

noncomputable def mass (C : SignalSpace n m) : Option (Node n m) → Bit
  | none => 1 - ∑ x, h.clear C x
  | some x => h.clear C x

theorem normalized (C : SignalSpace n m) : ∑ q, h.mass C q = 1 := by
  rw [Fintype.sum_option]
  exact sub_add_cancel _ _

theorem atom_sum (C : SignalSpace n m) : ∑ x, C x • atom x = C := by
  ext y
  rw [Finset.sum_apply,sum_eq_single y]
  · simp [atom]
  · intro x _ ne
    simp [atom,ne]
  simp

theorem named_mass (nz : h.mass C (some x) ≠ 0) : C x ≠ 0 ∧ ¬t.Sealed x := by
  rw [mass,clear] at nz
  split at nz
  · contradiction
  exact ⟨nz,by assumption⟩

theorem clear_eq (f : SignalSpace n m →ₗ[Bit] Bit) (sealed : ∀ x, t.Sealed x → f (atom x) = 0)
    (C : SignalSpace n m) : f C = ∑ q, h.mass C q * f (symbol q) := by
  rw [Fintype.sum_option,symbol,map_zero,mul_zero,zero_add]
  have e := congrArg f (atom_sum C)
  rw [map_sum] at e
  exact e.symm.trans (sum_congr rfl (fun x _ => by
    rw [mass,symbol,map_smul,smul_eq_mul,clear]
    split
    · next t => rw [sealed _ t,mul_zero,zero_mul]
    rfl))

theorem mix {A : h.Plate} (a : h.Reduced A) (c : h.Terminal) (g : h.Group) (j : ℕ)
    (C : SignalSpace n m) :
    A c (h.outlet g j C) = ∑ q, h.mass C q * A c (h.outlet g j (symbol q)) := by
  obtain ⟨f,e,off⟩ := a.line c g j
  rw [e C,h.clear_eq f off C]
  simp only [e (symbol _),mul_add,sum_add_distrib,← sum_mul,h.normalized,one_mul]

end GMP.Panels.FrozenChart

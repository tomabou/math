import GMP.Panels.SignalForm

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

open UMP.Shell.Chain

def future (p : h.Plug) := later (fun p => p.2.1) p

def projectPlug (p : h.Plug) : h.Trace := project Prod.fst p

noncomputable def adjust : h.Terminal → h.Group → ℕ → (SignalSpace n m →ₗ[Bit] Bit)
  | none, _, _ => 0
  | some p, g, j =>
    if h.future p then 0 else h.ordinary (h.projectPlug p) g j

noncomputable def ripple (c : h.Terminal) (g : h.Group) (j : ℕ) :=
  if h.age c + h.age (h.outlet g j 0) = 2*k+1 then h.adjust c g j else 0

theorem on_future (c : h.Plug) (e : h.future c = true)
    (g : h.Group) (j : ℕ) (C : SignalSpace n m) :
    h.expand (.some c) (h.outlet g j C) = h.expand (.some c) (h.outlet g j 0) := by
  unfold future at e
  rw [outlet,outlet,expand,expand,full,expanded,Matrix.of_apply,Matrix.of_apply,
    ite_eq_left e,ite_eq_left e]
  cases c <;> rfl

theorem on_now (c : h.Plug) (e : ¬h.future c = true)
    (g : h.Group) (j : ℕ) (C : SignalSpace n m) :
    h.expand (.some c) (h.outlet g j C) = h.ordinary (h.projectPlug c) g j C := by
  unfold future at e
  rw [outlet,expand,full,expanded,Matrix.of_apply,ite_eq_right e]
  exact h.ordinary_apply _ _ _ _

theorem plate_out (c : h.Terminal) (g : h.Group) (j : ℕ) (C : SignalSpace n m) :
    h.plate c (h.outlet g j C) = h.plate c (h.outlet g j 0) + h.ripple c g j C := by
  have same : h.age (h.outlet g j C) = h.age (h.outlet g j 0) := rfl
  simp only [plate,Matrix.of_apply,same,ripple]
  split
  · rcases c with _|c
    · exact (add_zero _).symm
    rw [adjust]
    split
    · next e => rw [h.on_future c e,LinearMap.zero_apply,add_zero]
    · next e => rw [h.on_now c e,h.on_now c e,map_zero,zero_add]
  simp

theorem ripple_sealed (c : h.Terminal) (g : h.Group) (j : ℕ) (e : t.Sealed x) :
    h.ripple c g j (atom x) = 0 := by
  rw [ripple]
  split
  · rcases c with _|c
    · rfl
    rw [adjust]
    split
    · rfl
    exact h.ordinary_sealed _ _ _ e
  rfl

end GMP.Panels.FrozenChart


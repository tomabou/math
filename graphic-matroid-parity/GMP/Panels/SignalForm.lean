import GMP.Panels.VirtualSignal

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

abbrev Trace := Face.Stair.Coord h.Group (SignalSpace n m) n

def gate (g : h.Group) (j : ℕ) (x : Node n m) :=
  h.ports.allowed (.inr (.inl (g,j-1,0))) x

noncomputable def scale (g : h.Group) (j : ℕ) : SignalSpace n m →ₗ[Bit] SignalSpace n m where
  toFun C x := if h.gate g j x then C x else 0
  map_add' C E := by funext x; simp only [Pi.add_apply]; split <;> simp
  map_smul' c E := by funext x; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

theorem scale_apply (g : h.Group) (j : ℕ) (C : SignalSpace n m) :
    h.ports.vector (.inr (.inl (g,j-1,C))) = h.scale g j C := by
  funext x
  unfold Layout.Ports.vector
  change (if _ then C x else 0) = (if h.gate g j x then C x else 0)
  exact if_congr Iff.rfl rfl rfl

noncomputable def columnForm (v : h.Trace) : SignalSpace n m →ₗ[Bit] Bit where
  toFun C := Layout.Ports.form (Pf.contact h.grid) (h.ports.vector v) C
  map_add' C E := by simp [Layout.Ports.form,mul_add,sum_add_distrib]
  map_smul' c E := by
    simp only [Layout.Ports.form,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_left_comm _ _ _))

theorem columnForm_atom (v : h.Trace) (sealed : t.Sealed x) : h.columnForm v (atom x) = 0 := by
  change (∑ i, ∑ j, _ * _ * atom x j) = (0 : Bit)
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
    by_cases e : x = j
    · subst j
      have zero : Pf.contact h.grid i x = 0 := by
        by_contra nz
        obtain ⟨_,ne,d⟩ := h.grid_contact nz
        exact ne (sealed i d.symm).symm
      simp only [zero,mul_zero,zero_mul]
    simp [atom,e]

theorem scaled_atom (g : h.Group) (j : ℕ) (x : Node n m) :
    h.scale g j (atom x) = if h.gate g j x then atom x else 0 := by
  funext y
  change (if h.gate g j y then atom x y else 0) = _
  by_cases e : x = y
  · subst y; split <;> rfl
  split_ifs <;> simp [atom,e]

noncomputable def ordinary (v : h.Trace) (g : h.Group) (j : ℕ) :
    SignalSpace n m →ₗ[Bit] Bit := (h.columnForm v).comp (h.scale g j)

theorem ordinary_apply (v : h.Trace) (g : h.Group) (j : ℕ) (C : SignalSpace n m) :
    h.rootTable v (.inr (.inl (g,j-1,C))) = h.ordinary v g j C := by
  change h.columnForm v (h.ports.vector (.inr (.inl (g,j-1,C)))) = _
  rw [h.scale_apply]
  rfl

theorem ordinary_sealed (v : h.Trace) (g : h.Group) (j : ℕ) (sealed : t.Sealed x) :
    h.ordinary v g j (atom x) = 0 := by
  rw [ordinary,LinearMap.comp_apply,h.scaled_atom]
  split
  · exact h.columnForm_atom _ sealed
  exact map_zero _

end GMP.Panels.FrozenChart

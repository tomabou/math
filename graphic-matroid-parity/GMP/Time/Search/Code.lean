import GMP.Time.Search.Numeric

/-!
# Two original units per position

Each position stores two optional original units. Physical values are
evaluated in the initial chart by four scalar probes. Only a fresh bud,
a fresh tip and the two candidate entrances can be written at a pivot.
-/

namespace GMP.Search.Physical

open UMP UMP.HI GMP.Graphic

abbrev Code (V : Type) := Option V × Option V

variable {V : Type} {A M : V → V → Bit} {base : V → Bool} {d : Step2 V} {x y b : V}

def nil : Code V := (none,none)
def unit (x : V) : Code V := (some x,none)
def both (u v : Code V) : Code V := (u.1,v.1)

def probe (M : V → V → Bit) : Option V → Option V → Bit
  | some x, some y => bit M x y
  | _,_ => 0

def value (M : V → V → Bit) (u v : Code V) : Bit :=
  (probe M u.1 v.1 + probe M u.1 v.2) + (probe M u.2 v.1 + probe M u.2 v.2)

theorem probe_symm (M : V → V → Bit) (x y : Option V) : probe M x y = probe M y x := by
  cases x <;> cases y <;> simp [probe,bit_symm]

theorem value_symm (M : V → V → Bit) (u v : Code V) : value M u v = value M v u := by
  unfold value
  rw [probe_symm M u.1 v.1,probe_symm M u.1 v.2,probe_symm M u.2 v.1,probe_symm M u.2 v.2]
  ac_rfl

@[simp] theorem value_nil (M : V → V → Bit) (v : Code V) : value M nil v = 0 := by
  simp [value,nil,probe]

@[simp] theorem value_unit (M : V → V → Bit) (x y : V) :
    value M (unit x) (unit y) = bit M x y := by simp [value,unit,probe]

theorem value_both {u v : Code V} (hu : u.2 = none) (hv : v.2 = none) (w : Code V) :
    value M (both u v) w = value M u w + value M v w := by
  simp [value,both,hu,hv,probe]

/-- Distinct current blocks are the exact domain of the specification. -/
def Sound (M A : V → V → Bit) (block : V → V) (p : V → Code V) : Prop :=
  ∀ ⦃x y⦄, block x ≠ block y → value M (p x) (p y) = bit A x y

theorem start (M : V → V → Bit) (block : V → V) : Sound M M block unit :=
  fun _ _ _ => value_unit _ _ _

variable [DecidableEq V] {p : V → Code V}

/-- The second arm may be empty. Test its candidate only if it is
distinct from the retiring entrance and belongs to the mask. -/
def shift (d : Step2 V) (M : V → V → Bit) (p : V → Code V) (b : V) : Bool :=
  b != d.g && d.inside b && value M (p b) (p d.c) != 0

/-- Simultaneous four-cell assignment with the old values on the
right. Older scan positions will be proved untouched. -/
def patch (d : Step2 V) (M : V → V → Bit) (p : V → Code V) (b x : V) : Code V :=
  if x = d.bud then p d.g
  else if x = d.tip ∨ x = d.g then nil
  else if x = b ∧ shift d M p b then both (p b) (p d.g)
  else p x

@[simp] theorem patch_bud : patch d M p b d.bud = p d.g := by simp [patch]

theorem patch_tip (h : d.Valid base A) : patch d M p b d.tip = nil := by
  have ne := h.preserved.flip h.bud_tip
  have neq : d.tip ≠ d.bud := fun e => ne (congrArg base e.symm)
  simp [patch,neq]

theorem patch_g (h : d.Valid base A) : patch d M p b d.g = nil := by
  simp [patch,h.old_g.1]

theorem patch_old (hx : d.old x) (ne : x ≠ d.g) :
    patch d M p b x = if x = b ∧ shift d M p b then both (p b) (p d.g) else p x := by
  simp [patch,hx.1,hx.2,ne]

theorem patch_out (h : d.Valid base A) (out : d.inside x = false) :
    patch d M p b x = p x := by
  have ne : x ≠ d.g := fun e => Bool.noConfusion (h.gone.symm.trans (e ▸ out))
  rw [patch_old (h.outside out) ne]
  by_cases e : x = b
  · subst b
    simp [shift,out]
  · simp [e]

/-- The old partition is respected by the mask. -/
def Whole (d : Step2 V) (block : V → V) :=
  ∀ x y, block x = block y → d.inside x = d.inside y

variable {block : V → V}

omit [DecidableEq V] in
theorem Whole.ne (w : Whole d block) (hx : d.inside x = true) (hy : d.inside y = false) :
    block x ≠ block y :=
  fun e => Bool.noConfusion (hx.symm.trans ((w x y e).trans hy))

theorem shift_iff (h : d.Valid base A) (s : Sound M A block p) (w : Whole d block) :
    shift d M p b = true ↔ b ≠ d.g ∧ d.inside b = true ∧ Adj A b d.c := by
  simp only [shift,Bool.and_eq_true,bne_iff_ne,and_assoc]
  by_cases inside : d.inside b = true
  · rw [s (w.ne inside h.pred),bit_ne]
  · simp [inside]

theorem unchanged (h : d.Valid base A) (s : Sound M A block p) (w : Whole d block)
    (hx : d.old x) (quiet : ¬Adj A x d.c) : patch d M p b x = p x := by
  have ne : x ≠ d.g := by
    rintro rfl
    exact quiet h.arc.symm
  rw [patch_old hx ne,ite_eq_right]
  rintro ⟨rfl,e⟩
  exact quiet ((shift_iff h s w).mp e).2.2

theorem patch_second (h : d.Valid base A) (s : Sound M A block p) (w : Whole d block)
    (two : d.Two A d.g b) (inside : d.inside x = true) (touch : Adj A x d.c)
    (ne : x ≠ d.g) :
    patch d M p b x = both (p x) (p d.g) := by
  obtain rfl := (two x (h.old_of_adj touch) inside touch).resolve_left ne
  rw [patch_old (h.old_of_adj touch) ne,ite_eq_left ⟨rfl,(shift_iff h s w).mpr ⟨ne,inside,touch⟩⟩]

end GMP.Search.Physical


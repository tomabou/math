import WeightedEdmonds.Model.Loops

noncomputable section
namespace Cost

variable {K : Type} {H : K → ℕ} [Field K] {k : Type} [Field k]

/-- Algebraic height, grid and representation of a single working field.
The uniform program laws belong to UCost.Work. -/
class Work {K : Type} [Field K] (H : K → ℕ) (k : Type) [Field k] where
  repr : k → Val K
  ht : k → ℕ
  node : ℕ → k
  integral : k → Prop
  injective : Function.Injective node
  cover : ∀ a, (repr a).height H ≤ ht a
  zero : ht 0 ≤ 2
  one : ht 1 ≤ 2
  grid : ∀ n, ht (node n) ≤ n+2
  neg : ∀ a, ht (-a) ≤ ht a
  inv : ∀ a, ht a⁻¹ ≤ ht a
  add : ∀ a b, ht (a+b) ≤ ht a + ht b + 1
  mul : ∀ a b, ht (a*b) ≤ ht a + ht b
  wz : integral 0
  wo : integral 1
  wa : ∀ {a b}, integral a → integral b → integral (a+b)
  wm : ∀ {a b}, integral a → integral b → integral (a*b)
  wn : ∀ {a}, integral a → integral (-a)
  wbound : ∀ {a b}, integral a → integral b → ht (a+b) ≤ max (ht a) (ht b) + 1
  clear : ∀ a, ∃ u v : k, integral u ∧ integral v ∧ v ≠ 0 ∧ a = u/v ∧ ht u ≤ ht a ∧ ht v ≤ ht a

section
variable (H : K → ℕ) [Work H k]

def hgt (a : k) := Work.ht H a
def Whole (a : k) := Work.integral H a
def grid (n : ℕ) : k := Work.node H n
def enc (a : k) : Val K := Work.repr H a

theorem hgt_zero (k : Type) [Field k] [Work H k] : hgt H (0:k) ≤ 2 := Work.zero
theorem hgt_one (k : Type) [Field k] [Work H k] : hgt H (1:k) ≤ 2 := Work.one
theorem whole_zero (k : Type) [Field k] [Work H k] : Whole H (0:k) := Work.wz
theorem whole_one (k : Type) [Field k] [Work H k] : Whole H (1:k) := Work.wo
theorem hgt_grid (k : Type) [Field k] [Work H k] (n : ℕ) : hgt H (grid H n : k) ≤ n+2 :=
  Work.grid n
theorem grid_inj (k : Type) [Field k] [Work H k] : Function.Injective (grid H : ℕ → k) :=
  Work.injective
theorem height_enc (a : k) : (enc H a).height H ≤ hgt H a := Work.cover a
theorem hgt_neg (a : k) : hgt H (-a) ≤ hgt H a := Work.neg a
theorem hgt_inv (a : k) : hgt H a⁻¹ ≤ hgt H a := Work.inv a
theorem hgt_add (a b : k) : hgt H (a+b) ≤ hgt H a + hgt H b + 1 := Work.add a b
theorem hgt_mul (a b : k) : hgt H (a*b) ≤ hgt H a + hgt H b := Work.mul a b
theorem hgt_sub (a b : k) : hgt H (a-b) ≤ hgt H a + hgt H b + 1 := by
  rw [sub_eq_add_neg]
  exact (hgt_add H ..).trans (Nat.add_le_add_right (Nat.add_le_add_left (hgt_neg H b) _) _)
theorem hgt_div (a b : k) : hgt H (a/b) ≤ hgt H a + hgt H b := by
  rw [div_eq_mul_inv]
  exact (hgt_mul H ..).trans (Nat.add_le_add_left (hgt_inv H b) _)
theorem hgt_fraction (a : k) : ∃ u v : k, Whole H u ∧ Whole H v ∧ v ≠ 0 ∧ a = u/v ∧
    hgt H u ≤ hgt H a ∧ hgt H v ≤ hgt H a := Work.clear a
end

variable [Work H k] {a b : k}

theorem Whole.add (ha : Whole H a) (hb : Whole H b) : Whole H (a+b) := Work.wa ha hb
theorem Whole.mul (ha : Whole H a) (hb : Whole H b) : Whole H (a*b) := Work.wm ha hb
theorem Whole.neg (ha : Whole H a) : Whole H (-a) := Work.wn ha
theorem Whole.hgt_add (ha : Whole H a) (hb : Whole H b) :
    hgt H (a+b) ≤ max (hgt H a) (hgt H b) + 1 := Work.wbound ha hb

end Cost

end

noncomputable section
namespace UCost

export Cost (Val Op Prog Result nb ib enc hgt grid Whole hgt_zero hgt_one hgt_grid
  whole_zero whole_one grid_inj hgt_add hgt_neg hgt_mul hgt_inv hgt_div hgt_sub
  hgt_fraction height_enc)

/-- One family of physical instruction implementations. The only class
which requires programs for working-field operations. -/
class Work (S : Spec) where
  field : ∀ i, Cost.Work (S.H i) (S.k i)
  cz : ∀ {X : Type} {χ : X → S.I} {E : Env S χ}, P E (fun x => (field (χ x)).repr 0)
  co : ∀ {X : Type} {χ : X → S.I} {E : Env S χ}, P E (fun x => (field (χ x)).repr 1)
  cg : ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {n : X → ℕ}, N E n → P E (fun x => (field (χ x)).repr ((field (χ x)).node (n x)))
  cn : ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {f : (x : X) → S.k (χ x)},
    P E (fun x => (field (χ x)).repr (f x)) → Bits E (fun x => (field (χ x)).ht (f x)) →
    P E (fun x => (field (χ x)).repr (-f x))
  ci : ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {f : (x : X) → S.k (χ x)},
    P E (fun x => (field (χ x)).repr (f x)) → Bits E (fun x => (field (χ x)).ht (f x)) →
    P E (fun x => (field (χ x)).repr (f x)⁻¹)
  ct : ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {f : (x : X) → S.k (χ x)},
    P E (fun x => (field (χ x)).repr (f x)) → Bits E (fun x => (field (χ x)).ht (f x)) →
    B E (fun x => f x = 0)
  ca : ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {f g : (x : X) → S.k (χ x)},
    P E (fun x => (field (χ x)).repr (f x)) → Bits E (fun x => (field (χ x)).ht (f x)) →
    P E (fun x => (field (χ x)).repr (g x)) → Bits E (fun x => (field (χ x)).ht (g x)) →
    P E (fun x => (field (χ x)).repr (f x + g x))
  cm : ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {f g : (x : X) → S.k (χ x)},
    P E (fun x => (field (χ x)).repr (f x)) → Bits E (fun x => (field (χ x)).ht (f x)) →
    P E (fun x => (field (χ x)).repr (g x)) → Bits E (fun x => (field (χ x)).ht (g x)) →
    P E (fun x => (field (χ x)).repr (f x * g x))

attribute [instance] Work.field

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

def F (E : Env S χ) [Work S] (f : (x : X) → S.k (χ x)) :=
  P E (fun x => enc (S.H (χ x)) (f x)) ∧ Bits E (fun x => hgt (S.H (χ x)) (f x))

variable [Work S]
namespace F
variable {f g : (x : X) → S.k (χ x)} {p : X → Prop}

theorem code (h : F E f) : P E (fun x => enc (S.H (χ x)) (f x)) := h.1
theorem bits (h : F E f) : Bits E (fun x => hgt (S.H (χ x)) (f x)) := h.2
theorem comp (h : F E f) (e : From E σ D) : F D (fun y => f (σ y)) :=
  ⟨h.code.comp e,h.bits.comp e⟩

theorem congr (h : F E f) (e : ∀ x, f x = g x) : F E g := (funext e) ▸ h

theorem split (h : B E p)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → F D (fun y => f (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → F D (fun y => f (σ y))) :
    F E f := ⟨P.split h (fun e a => (l e a).code) (fun e a => (r e a).code),
      Bits.split (p := p) (fun e a => (l e a).bits) (fun e a => (r e a).bits)⟩

theorem ite [DecidablePred p] (h : B E p)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → F D (fun y => f (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → F D (fun y => g (σ y))) :
    F E (fun x => if p x then f x else g x) := by
  apply F.split h
  · intro _ _ _ e a
    exact (l e a).congr fun y => (if_pos (a y)).symm
  · intro _ _ _ e a
    exact (r e a).congr fun y => (if_neg (a y)).symm

theorem branch [DecidablePred p] (h : B E p) (l : F E f) (r : F E g) :
    F E (fun x => if p x then f x else g x) :=
  F.ite h (fun e _ => l.comp e) (fun e _ => r.comp e)

theorem zero : F E (fun x => (0:S.k (χ x))) := ⟨Work.cz, (Bits.const (E := E) 2).mono
  fun x => hgt_zero (S.H (χ x)) (S.k (χ x))⟩
theorem one : F E (fun x => (1:S.k (χ x))) := ⟨Work.co, (Bits.const (E := E) 2).mono
  fun x => hgt_one (S.H (χ x)) (S.k (χ x))⟩
theorem grid {n : X → ℕ} (h : N E n) : F E (fun x => (Cost.grid (S.H (χ x)) (n x) : S.k (χ x))) :=
  ⟨Work.cg h,(h.small.bits.add (.const 2)).mono fun x => hgt_grid (S.H (χ x)) (S.k (χ x)) _⟩
theorem neg (h : F E f) : F E (fun x => -f x) :=
  ⟨Work.cn h.code h.bits,h.bits.mono fun x => hgt_neg (S.H (χ x)) _⟩
theorem inv (h : F E f) : F E (fun x => (f x)⁻¹) :=
  ⟨Work.ci h.code h.bits,h.bits.mono fun x => hgt_inv (S.H (χ x)) _⟩
theorem add (h : F E f) (j : F E g) : F E (fun x => f x + g x) :=
  ⟨Work.ca h.code h.bits j.code j.bits,
    ((h.bits.add j.bits).add (.const 1)).mono fun x => hgt_add (S.H (χ x)) ..⟩
theorem mul (h : F E f) (j : F E g) : F E (fun x => f x * g x) :=
  ⟨Work.cm h.code h.bits j.code j.bits,
    (h.bits.add j.bits).mono fun x => hgt_mul (S.H (χ x)) ..⟩
theorem sub (h : F E f) (j : F E g) : F E (fun x => f x - g x) :=
  (h.add j.neg).congr (fun _ => (sub_eq_add_neg ..).symm)
theorem div (h : F E f) (j : F E g) : F E (fun x => f x / g x) :=
  (h.mul j.inv).congr (fun _ => (div_eq_mul_inv ..).symm)
theorem isZero (h : F E f) : B E (fun x => f x = 0) := Work.ct h.code h.bits
theorem eq (h : F E f) (j : F E g) : B E (fun x => f x = g x) :=
  (h.sub j).isZero.congr fun _ => sub_eq_zero
theorem ne (h : F E f) (j : F E g) : B E (fun x => f x ≠ g x) :=
  (h.eq j).not
theorem const (n : ℕ) : F E (fun x => (n:S.k (χ x))) := by
  induction n with
  | zero => simpa using (zero (E := E))
  | succ n ih => exact (ih.add one).congr (fun _ => (Nat.cast_succ n).symm)

end F
end UCost

end

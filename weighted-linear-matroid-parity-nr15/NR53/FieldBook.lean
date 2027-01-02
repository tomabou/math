import NR53.PlugShear

/-! The metric on the actual axes. A wire adds exactly one
cut and it splits its own pair of auxiliary axes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] {A B C : Matrix I I F} {c : I → F}
  {j : I} {p s : I → ℤ} {a : I → I} {G : Set I} {d : ℕ}

section

structure Cuts (E V : Type) where
  part : E → Set V
  len : E → ℕ

namespace Cuts
variable (D : Cuts E V)

def depth (x : V) : ℤ := ∑ e, if x ∈ D.part e then (D.len e : ℤ) else 0

def dist (x y : V) : ℤ :=
  ∑ e, if (x ∈ D.part e ↔ y ∈ D.part e) then 0 else (D.len e : ℤ)

def Nested : Prop :=
  ∀ e f, D.part e ⊆ D.part f ∨ D.part f ⊆ D.part e ∨ Disjoint (D.part e) (D.part f)

def Together (x y : V) := ∀ e, x ∈ D.part e ↔ y ∈ D.part e

omit [Fintype V] [DecidableEq V] in
theorem even_walk (x y : V) : Even (D.depth x + D.depth y - D.dist x y) := by
  unfold depth dist
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply Finset.even_sum
  intro i _
  by_cases u : x ∈ D.part i <;> by_cases v : y ∈ D.part i <;> simp [u,v]

def extend (L : Set V) (d : ℕ) : Cuts (Option E) (Extended V) where
  part := fun
    | none => {v | v = some none ∨ ∃ x ∈ L, v = oldAt x}
    | some e => oldAt '' D.part e
  len := fun
    | none => d
    | some e => D.len e

variable {L : Set V}

omit [Fintype V] [DecidableEq V] in
theorem depth_old (x : V) :
    (D.extend L d).depth (oldAt x) = D.depth x + if x ∈ L then (d : ℤ) else 0 := by
  rw [depth,Fintype.sum_option]
  simp [depth,extend,oldAt,add_comm]

omit [Fintype V] [DecidableEq V] in
theorem depth_head : (D.extend L d).depth none = 0 := by
  rw [depth,Fintype.sum_option]
  simp [extend,oldAt]

omit [Fintype V] [DecidableEq V] in
theorem depth_tip : (D.extend L d).depth (some none) = d := by
  rw [depth,Fintype.sum_option]
  simp [extend,oldAt]

omit [Fintype V] [DecidableEq V] in
theorem dist_old_any (x y : V) :
    (D.extend L d).dist (oldAt x) (oldAt y) =
      D.dist x y + if (x ∈ L ↔ y ∈ L) then 0 else (d:ℤ) := by
  rw [dist,Fintype.sum_option]
  simp [dist,extend,oldAt,add_comm]

omit [Fintype V] [DecidableEq V] in
theorem dist_wire : (D.extend L d).dist none (some none) = d := by
  rw [dist,Fintype.sum_option]
  simp [extend,oldAt]

end Cuts

end

/-! Indices of ordinary axes and the two ends of each wire. -/
section

abbrev Names (I E V : Type) := Terminal I E ≃ V
namespace Names
variable (L : Names I E V)

def first (i : I) := L (.inl i)
def extra (e : E) (b : Bool) := L (.inr (e,b))

def grow : Names I (Option E) (Extended V) where
  toFun
    | .inl i => oldAt (L.first i)
    | .inr (some e,b) => oldAt (L.extra e b)
    | .inr (none,false) => none
    | .inr (none,true) => some none
  invFun
    | none => .inr (none,false)
    | some none => .inr (none,true)
    | some (some x) => Sum.map id (Prod.map some id) (L.symm x)
  left_inv := by
    rintro (i|⟨(_|e),(_|_)⟩) <;> simp [oldAt,first,extra]
  right_inv := by
    rintro (_|(_|x))
    · rfl
    · rfl
    obtain ⟨i,rfl⟩ := L.surjective x
    rcases i with i|⟨e,b⟩ <;> simp [oldAt,first,extra]

def keep (S : Set I) := {v | ∀ i, v = L.first i → i ∈ S}

omit [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype E] in
theorem keep_grow (S : Set I) : L.grow.keep S = requireBoth (L.keep S) := by
  ext x
  rcases x with _|(_|x) <;> simp [grow,keep,requireBoth,first,oldAt]

omit [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype E] in
theorem keep_first (S : Set I) (i : I) : L.first i ∈ L.keep S ↔ i ∈ S := by
  simp [first,keep]

omit [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype E] in
theorem keep_extra (S : Set I) (e : E) (b : Bool) : L.extra e b ∈ L.keep S := by
  simp [first,extra,keep]

end Names

end

/-! A physical record with a prescribed price at each ordinary
axis. Each installed wire contributes exactly its length to the
sum of the two auxiliary prices. -/
section
variable {L : Set V} {D : Cuts E V} {i k : I}
  {w : I → ℤ} {root : I → I} {u t : ℤ} {m : V → F}

namespace Cuts

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem nested_extend (h : D.Nested)
    (f : ∀ e, ∀ x ∈ D.part e, ∀ y ∈ D.part e, x ∈ L ↔ y ∈ L) :
    (D.extend L d).Nested := by
  have m (e : E) : D.part e ⊆ L ∨ Disjoint L (D.part e) := by
    by_cases a : ∃ x ∈ D.part e, x ∈ L
    · obtain ⟨x,u,v⟩ := a
      exact Or.inl fun y b => (f e x u y b).mp v
    exact Or.inr (Set.disjoint_left.mpr fun x v u => a ⟨x,u,v⟩)
  have r (e : E) : (D.extend L d).part (some e) ⊆ (D.extend L d).part none ∨
      Disjoint ((D.extend L d).part none) ((D.extend L d).part (some e)) := by
    rcases m e with g|g
    · left
      rintro _ ⟨x,w,rfl⟩
      exact Or.inr ⟨x,g w,rfl⟩
    right
    apply Set.disjoint_left.mpr
    rintro _ v ⟨x,w,rfl⟩
    exact Set.disjoint_left.mp g (by simpa [extend,oldAt] using v) w
  rintro (_|e) (_|k)
  · exact Or.inl (le_refl _)
  · exact Or.inr (r k)
  · exact (r e).imp_right fun h => Or.inr h.symm
  rcases h e k with b|b|b
  · exact Or.inl (Set.image_mono b)
  · exact Or.inr (Or.inl (Set.image_mono b))
  right; right
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,v,rfl⟩ ⟨y,w,e⟩
  have a : y = x := by simpa [oldAt] using e
  exact Set.disjoint_left.mp b v (a ▸ w)

omit [Fintype V] [DecidableEq V] in
theorem swap (D : Cuts E V) (x y : V) : D.dist x y = D.dist y x := by
  unfold dist
  apply sum_congr rfl
  intro i _
  exact if_congr (iff_comm) rfl rfl

end Cuts

structure FieldBook (F I E V : Type) where
  names : Names I E V
  side : V → ℤ
  fee : V → ℤ
  cuts : Cuts E V
  mat : Matrix V V F

variable {Z : FieldBook F I E V}

namespace FieldBook

structure Fits (Z : FieldBook F I E V) (s w : I → ℤ) (root : I → I) : Prop where
  realSide : ∀ i, Z.side (Z.names.first i) = s i
  realPrice : ∀ i, Z.fee (Z.names.first i) = w i
  together : ∀ i k, root i = root k → Z.cuts.Together (Z.names.first i) (Z.names.first k)
  signs : ∀ e, Z.side (Z.names.extra e false) = 1 ∨ Z.side (Z.names.extra e false) = -1
  across : ∀ e, Z.side (Z.names.extra e true) = -Z.side (Z.names.extra e false)
  raised : ∀ e, Z.fee (Z.names.extra e false) + Z.fee (Z.names.extra e true) = Z.cuts.len e
  split : ∀ e f, (Z.names.extra e false ∈ Z.cuts.part f ↔ Z.names.extra e true ∈ Z.cuts.part f) ↔ e ≠ f
  nested : Z.cuts.Nested
  alt : Alt Z.mat
  legal : ∀ x y, Z.mat x y ≠ 0 →
    Z.side x + Z.side y = 0 ∧ Z.cuts.dist x y ≤ Z.fee x + Z.fee y

def decorate (Z : FieldBook F I E V) (L : Set V) (d : ℕ) (u t : ℤ) (m : V → F) :
    FieldBook F I (Option E) (Extended V) where
  names := Z.names.grow
  side := cons u (cons (-u) Z.side)
  fee := cons (t+d) (cons (-t) Z.fee)
  cuts := Z.cuts.extend L d
  mat := stopper Z.mat m 0

def keepAt (Z : FieldBook F I E V) (S : Set I) :=
  NonsingularOn Z.mat (Z.names.keep S)

end FieldBook

end

end NR53.Phys

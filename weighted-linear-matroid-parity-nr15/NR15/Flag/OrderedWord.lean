import NR15.Flag.OrderedFlat

/-! A tuple with explicit blank entries and an at-most-one list of
nonempty choices describe the same ordered product. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

open NR15.Tier NR15.Root.Slots
variable [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {K : Type} [LinearOrder K]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  {key : (∀ i,U i) → K}

def active (seed a : ∀ i,U i) : List ↥T → List (All seed)
  | [] => []
  | i :: l => if n : a i = seed i then active seed a l
    else ⟨i,⟨a i,n⟩⟩ :: active seed a l

theorem mem_active (seed a : ∀ i,U i) (k : All seed) (l : List ↥T) :
    k ∈ active seed a l ↔ k.1 ∈ l ∧ k.2.val = a k.1 := by
  induction l with
  | nil => simp [active]
  | cons i l ih =>
    rw [active,List.mem_cons]
    split
    next h =>
      rw [ih]
      exact ⟨fun r => ⟨Or.inr r.1,r.2⟩,fun r =>
        ⟨r.1.resolve_left fun e => k.2.prop (r.2.trans (e.symm ▸ h)),r.2⟩⟩
    next h =>
      rw [List.mem_cons,ih]
      constructor
      · rintro (rfl|t)
        · exact ⟨Or.inl rfl,rfl⟩
        exact ⟨Or.inr t.1,t.2⟩
      rintro ⟨e|m,n⟩
      · subst i
        exact Or.inl (Sigma.eq rfl (Subtype.ext n))
      exact Or.inr ⟨m,n⟩

theorem clean (seed a : ∀ i,U i) (l : List ↥T) (d : l.Nodup) :
    ((active seed a l).map (owner seed)).Nodup := by
  induction l with
  | nil => simp [active]
  | cons i l ih =>
    obtain ⟨n,m⟩ := List.nodup_cons.mp d
    rw [active]
    split
    · exact ih m
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih m⟩
    intro h
    obtain ⟨k,g,e⟩ := List.mem_map.mp h
    exact n ((Subtype.ext e : k.1 = i) ▸ ((mem_active _ _ _ _).mp g).1)

def select (seed a : ∀ i,U i) :=
  fromList (owner seed) (active seed a univ.toList) (clean _ _ _ (nodup_toList _))

theorem mem_select (seed a : ∀ i,U i) (k : All seed) :
    k ∈ (select seed a).val ↔ k.2.val = a k.1 := by
  simp [select,fromList,mem_active]

theorem word (seed a : ∀ i,U i) (stem : H → N) (v : ∀ i,U i → N → F)
    (l : List ↥T) :
    ((active seed a l).map (letter (owner seed) stem (vector seed v))).prod =
    (l.map (evaluate (codes stem seed v) a)).prod := by
  induction l with
  | nil => simp [active]
  | cons i l ih =>
    rw [active,List.map_cons,List.prod_cons]
    split
    next h =>
      rw [ih]
      simp [evaluate,codes,code,h]
    next h =>
      rw [List.map_cons,List.prod_cons,ih]
      have e : evaluate (codes stem seed v) a i = spoke F (stem i.val) (v i (a i)) :=
        ite_eq_right (Ne.symm h)
      rw [e]
      rfl

theorem product_eq (seed a : ∀ i,U i) (stem : H → N) (v : ∀ i,U i → N → F)
    (M : Channel F N →ₗ[F] Channel F N) :
    matrix M stem seed v a =
    M (product (letter (owner seed) stem (vector seed v)) (select seed a)) := by
  rw [select,product_list,word]
  rfl

end NR15.Flag.Ordered

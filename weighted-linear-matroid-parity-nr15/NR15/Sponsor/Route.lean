import NR15.Sponsor.Cached

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}

def up (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (t : ℕ) (a : Mem Bool) (p : Mem ℕ) (i : ℕ) :=
  if a i then i else wait w e t p i

def dest (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (t : ℕ) (a : Mem Bool) (p : Mem ℕ) (h : ℕ)
    (b : Pin) (i : ℕ) : ℕ × ℕ :=
  let u := up w e t a p i
  let j := lead h b u
  let k := wait w e t p j
  let l := up w e t a p k
  if a u then (if a l then (j,l) else (l,l)) else (u,u)

theorem SetUp.rise (D : SetUp S H w e n h t a) (z : i ∈ S) :
    let j := up w e t a p i
    Path S w e t p i j ∧ (j ∈ H ∨ Free w e t p j) := by
  unfold up; dsimp; split
  next m => exact ⟨.refl z,.inl ((D.mask _ z).mp m)⟩
  next m =>
    refine ⟨Path.next z,?_⟩
    by_cases g : Free w e t p i
    · rw [show wait w e t p i = i from g]; exact .inr g
    exact .inl ((D.blocked z g).2.2.2.2.2.resolve_left (mt (D.mask _ z).mpr m))

def Arrived (S H : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (n h t : ℕ)
    (p : Mem ℕ) (b : Pin) (i : ℕ) (r : ℕ × ℕ) :=
  (r.1 = r.2 → Path S w e t p i r.1 ∧ Free w e t p r.1) ∧
  (r.1 ≠ r.2 → Cache S H w e n h t p (link h b r.1 r.2) ∧
    (stems H h (link h b r.1 r.2)).card < (stems H h b).card)

theorem Arrived.pay (g : Path S w e t p i j) (z : Free w e t p j) :
    Arrived S H w e n h t p b i (j,j) := ⟨fun _ => ⟨g,z⟩,fun x => (x rfl).elim⟩

theorem SetUp.route (D : SetUp S H w e n h t a) (C : Cache S H w e n h t p b)
    (v : i ∈ S) : Arrived S H w e n h t p b i (dest w e t a p h b i) := by
  let u := up w e t a p i
  let j := lead h b u
  let k := wait w e t p j
  let l := up w e t a p k
  change Arrived _ _ _ _ _ _ _ _ _ _ (if a u then (if a l then (j,l) else (l,l)) else (u,u))
  obtain ⟨f,g⟩ := D.rise (p:=p) v
  have zu : u ∈ S := (f.short D.toDAG).1
  split
  next hu =>
    have m := (D.mask _ zu).mp hu
    have y : j ∈ H := C.heavy _ m
    have w₀ : Path S w e t p i j := f.trans (C.path _ m)
    have w₁ : Path S w e t p j k := .next (D.sub y)
    have y₁ : k ∈ S := (w₁.short D.toDAG).1
    obtain ⟨w₂,h₂⟩ := D.rise (p:=p) y₁
    have y₂ : l ∈ S := (w₂.short D.toDAG).1
    split
    next h₃ =>
      have uy := (D.mask _ y₂).mp h₃
      have prev : l ≤ k := (w₂.short D.toDAG).2.1
      have e₀ : k ≤ j := (w₁.short D.toDAG).2.1
      refine ⟨fun z => ⟨w₀,?_⟩,fun z => C.join D y uy (C.root (D.inside _ zu))
        (lt_of_le_of_ne (prev.trans e₀) (Ne.symm z)) (w₁.trans w₂)⟩
      change j = l at z
      exact le_antisymm e₀ (z ▸ prev)
    next h₃ =>
      exact Arrived.pay (w₀.trans (w₁.trans w₂))
        (h₂.resolve_left (mt (D.mask _ y₂).mpr h₃))
  next hu => exact Arrived.pay f (g.resolve_left (mt (D.mask _ zu).mpr hu))


end NR15.Sponsor

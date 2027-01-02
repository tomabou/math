import NR15.Tier.TaRows
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR15.Solo
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}
variable {d₀ : ℕ} {fire : Prop}
variable {G M : Matrix I I F} {z y : I → F}
variable {A : ArrayIn F} {s : State F} {r₁ : Arc F} {m : Mode F} {n : ℕ}

theorem Outer.other' (t : Outer R color h i j) : ¬ InCore R h j :=
  fun y => t.other (t.right.symm.trans y)

theorem Merge.visible (u : Merge R σ color p α K c h i j A s)
    (v : Panel R K B) (q : Handle R color h σ) (t : Outer R color h i j) :
    Merge R σ color p α B c h i j A s := by
  have r (k) (b : localArm R color h k) (a : ℕ)
      (m : Read s i j (A.2 a) (p k) (offset σ K c h k)) :
      Read s i j (A.2 a) (p k) (offset σ B c h k) := by
    rw [Read,q.row v b.1 t.other,q.row v b.1 t.other']
    exact m
  refine ⟨u.one,u.two,?_,u.head,?_⟩
  · intro a y
    exact (u.full _ y).imp_right (Or.imp_left fun ⟨k,b,l⟩ => ⟨k,b,r _ b _ l⟩)
  intro k b
  obtain ⟨a,h,m⟩ := u.arm k b
  exact ⟨_,h,r _ b _ m⟩

theorem Merge.slacks (u : Merge R σ color p α B c h i j A s) (k : ℕ) :
    slack (A.2 k) (left s) (time s) = ((A.2 k).1 - time s) + p i ∧
    slack (A.2 k) (right s) (time s) = ((A.2 k).1 - time s) + p j := by
  rw [slack,slack,u.one,u.two]
  omega

theorem Merge.weak (u : Merge R σ color p α B c h i j A s)
    (q : Handle R color h σ) (v : Scene R B c p α) :
    Weak A s a b ↔ Quiet R color h (flash σ B c p h) i j a b := by
  let P := fun (t : ℤ) (x y : F) =>
    a * (if t+p i = 0 then x else 0) + b * (if t+p j = 0 then y else 0) = 0
  rw [q.quiet v]
  change Weak A s a b ↔ View R σ color p α B c h i j P
  rw [← u.view P (by intro l;simp [P])]
  simp only [Weak,NR15.Solo.value,(u.slacks _).1,(u.slacks _).2]
  rfl

theorem Merge.room (u : Merge R σ color p α B c h i j A s)
    (q : Handle R color h σ) (v : Scene R B c p α) :
    Room A s ↔ Free R color h (flash σ B c p h) i j := by
  simp only [Room,Free,u.weak q v]

def Scaled (s : State F) :=
  (0 < (coil s).1 → (left s).1 - (right s).1 = 2*(coil s).1) ∧
  ((coil s).1 = 0 → (coil s).2 = 0)

theorem Merge.solid (u : Merge R σ color p α B c h i j A s)
    (q : Handle R color h σ) (v : Scene R B c p α) (y : Scaled s) : Solid A s := by
  have k (l : I) (m : I) : offset σ B c h m l ≠ 0 → 0 ≤ p m + p l :=
    fun d => (q.compensated v).resolve_right d
  have h₁ := (u.view (fun t x y => (x ≠ 0 → 0 ≤ t+p i) ∧ (y ≠ 0 → 0 ≤ t+p j))
    (fun _ => by simp)).mpr ⟨⟨v.single _,v.single _⟩,fun _ _ => ⟨k _ _,k _ _⟩⟩
  refine ⟨fun k e => ?_,fun k e => ?_,y.1,y.2⟩
  · rw [(u.slacks _).1]
    exact (h₁ k e).1
  rw [(u.slacks _).2]
  exact (h₁ k e).2

end NR15.Petal

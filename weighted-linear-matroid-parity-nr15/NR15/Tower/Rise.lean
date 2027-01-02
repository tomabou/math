import NR15.Tower.Bay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tower

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR15.Ridge NR15.Crown
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x : Fin n} {a b : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {κ : Archive F (Fin n)} {f : ℕ → ℕ}



def addTop (m : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => m
  | l+1 => f l

theorem Node.rise (v : Node a j d s h P)
    (e : a i = j) (b : l ≤ m) (g : Route κ (child d) π i l m f)
    (z₀ : Label κ ⟨a,h⟩ π i 0 m) :
    Route κ ⟨a,h⟩ π i l (m+1) (addTop m f) := by
  constructor
  · intro k y
    cases k with
    | zero => exact ⟨b,Nat.lt_succ_self _,z₀⟩
    | succ k =>
      rw [v.height e] at y
      have t := Nat.lt_of_succ_lt_succ y
      obtain ⟨p,q,r⟩ := g.stamp _ t
      exact ⟨p,q.trans (Nat.lt_succ_self _),v.label e t r⟩
  intro k y
  cases k with
  | zero =>
    simp only [ite_true,addTop]
    exact ⟨Nat.lt_succ_self _,fun _ a b => by omega⟩
  | succ k =>
    rw [v.height e] at y
    have t := g.gap k (Nat.lt_of_succ_lt_succ y)
    cases k <;> exact t

theorem Node.next (v : Node a j d s h P) (e : a j = j)
    (b : Marked κ (child d) π (part a j) l m)
    (tag : ∀ i, a i = j → Label κ ⟨a,h⟩ π i 0 m) :
    Marked κ ⟨a,h⟩ π (part a j) l (m+1) := by
  refine ⟨b.le.trans (Nat.le_succ _),?_,?_⟩
  · intro i y
    obtain ⟨f,g⟩ := b.line _ y
    exact ⟨_,v.rise y b.le g (tag i y)⟩
  intro k u o i q
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ o) with rfl|t
  · rw [(tag j e).area,first e] at q
    exact q
  exact b.out k u t i q


end NR15.Tower

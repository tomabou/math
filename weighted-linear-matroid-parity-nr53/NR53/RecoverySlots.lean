import NR53.RecoveryRegion

/-! Partitioning the successor budget between the two orientations. A leaf slot needs one unit with no descendant region. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Contacts Substitute Branch
variable {F : Type} [Field F] {δ : ℝ}

namespace Region
variable (z : Region)

def Allocated (δ : ℝ) (n m : ℕ) (p q : ℕ → ℝ) :=
  ∃ f : Fin n ⊕ Fin m → Finset z.H, Pieces z.S z.x f ∧
    ∀ i, (Sum.elim (fun j : Fin n => p j.val) (fun j : Fin m => q j.val) i) ≤
      1 + ∑ y ∈ f i, deposit δ z.M z.S z.Y y

theorem paid {n m : ℕ} {p q : ℕ → ℝ} (h : 0 < δ)
    (u : n+m ≤ 8*(z.c+1)) (a : z.Allocated δ n m p q) :
    Batch.load (9/4+δ) * z.own δ +
      ((∑ j : Fin n, p j.val) + (∑ j : Fin m, q j.val)) ≤ z.time δ := by
  obtain ⟨f,g,b⟩ := a
  have v := terminal_slots h z.M z.S z.Y z.x (n:=n+m) u
  have k : (∑ _i : Fin n ⊕ Fin m, (1:ℝ)) = ((n+m:ℕ):ℝ) := by simp
  rw [← k] at v
  have y := g.pay (fun i => zero_le_one.trans (deposit_one h z.M z.S z.Y i))
    (fee:=Sum.elim (fun j : Fin n => p j.val) (fun j : Fin m => q j.val))
    (add:=fun _ => 1) b v
  rw [Fintype.sum_sum_type] at y
  exact y

def atNode (y : z.H) : Region :=
  { z with x := y }

theorem descend {y : z.H} (l : z.S y ⊂ z.S z.x) : (z.atNode y).level < z.mid :=
  sub_rank z.M l

def assign (p : Option z.H) : Finset z.H :=
  match p with
  | none => ∅
  | some y => below z.S y

theorem pieces {L : Type} [Fintype L] (k : L → Option z.H)
    (g : ∀ i y, k i = some y → z.S y ⊂ z.S z.x)
    (b : ∀ i j, i ≠ j → ∀ y v, k i = some y → k j = some v → Disjoint (z.S y) (z.S v))
    (p : ∀ i, (z.S i).Nonempty) :
    Pieces z.S z.x (fun i => z.assign (k i)) := by
  constructor
  · intro i
    cases e : k i with
    | none => exact empty_subset _
    | some y =>
      intro j u
      have w := mem_below.mp (show j ∈ below z.S y from u)
      exact mem_erase.mpr ⟨by rintro rfl; exact (g i y e).2 w,
        mem_below.mpr (w.trans (g _ _ e).1)⟩
  · intro i j ne
    cases e : k i <;> cases d : k j <;> simp [assign]
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨r,h⟩ := p x
    exact disjoint_left.mp (b i j ne _ _ e d) (mem_below.mp u h) (mem_below.mp v h)

end Region

end NR53.Recovery

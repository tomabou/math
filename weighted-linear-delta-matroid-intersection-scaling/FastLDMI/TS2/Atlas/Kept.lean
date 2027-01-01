import FastLDMI.TS2.Atlas.Snapshot

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Atlas

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {p : Place a n m} {z y z₀ : State a K}

def Kept (d : Fin a → V) (C : V → Prop) (z y : State a K) :=
  ∀ i, ¬ C (d i) → y.height i = z.height i ∧ ∀ j,
    Write.atCell y i j = Write.atCell z i j

def Blank (d : Fin a → V) (C : V → Prop) (z : State a K) :=
  ∀ i, C (d i) → ∀ j, z.grade i j = (1 : Clock.Surface a K) i j

theorem Blank.sub (u : Blank d C z) (p : ∀ i, U i → C i) : Blank d U z :=
  fun i b => u i (p _ b)

theorem Kept.self (d : Fin a → V) (C : V → Prop) (z : State a K) : Kept d C z z :=
  fun _ _ => ⟨rfl,fun _ => rfl⟩

theorem Kept.enlarge (u : Kept d C z y) (h : ∀ i, C i → U i) : Kept d U z y :=
  fun i b => u i (mt (h _) b)

theorem Kept.trans (u : Kept d C z₀ z) (t : Kept d C z y) : Kept d C z₀ y :=
  fun i b => ⟨(t _ b).1.trans (u _ b).1,fun j => ((t _ b).2 j).trans ((u _ b).2 j)⟩

theorem Kept.blank (u : Kept d U z y) (h : ∀ i, C i → ¬U i)
    (v : Blank d C z) : Blank d C y :=
  fun i b j => (congrArg Prod.fst ((u i (h _ b)).2 j)).trans (v i b j)

theorem kept {ρ : Fin n → Fin a} (v : Span C e) (b : ∀ i, d (ρ i) = e i)
    (u : Write.Fixed z y ρ) : Kept d C z y := by
  intro i t
  have s : ∀ j, ρ j ≠ i := by
    intro j a
    exact t ((a ▸ (b j).symm : e j = d i) ▸ v.mem j)
  exact ⟨u.age i s,fun j => u.cell i j (Or.inl s)⟩

theorem Kept.rows (b : Grid D d γ) (u : Kept d U z y)
    (w : D i) (t : ¬U i) :
    (snap d γ y).height i = (snap d γ z).height i ∧
    (snap d γ y).output i = (snap d γ z).output i ∧
    (snap d γ y).grade i = (snap d γ z).grade i := by
  obtain ⟨p,q⟩ := u (γ i) (by rw [b.right w];exact t)
  refine ⟨p,?_,?_⟩
  · ext j
    simp only [snap,mem_filter,show y.pick (γ i) (γ j) = z.pick (γ i) (γ j) from
      congrArg Prod.snd (q (γ j))]
  ext j
  simp only [snap,of_apply,show y.grade (γ i) (γ j) = z.grade (γ i) (γ j) from
    congrArg Prod.fst (q (γ j))]

end Atlas

end
end FastLDMI.TS2

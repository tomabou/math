import FastLDMI.TS2.Branch.Action

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Leaf

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

inductive Form (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (L : Matrix V V K) : Prop where
  | point (b : OrdinaryPoint P C h L)
  | pair {M J : Matrix V V K} (b : Arbor.Pair P C h q L M J)

structure Place (C : V → Prop) (d : Fin a → V) (e : Fin n → V)
    (ρ : Fin n → Fin a) (k : Fin n) (h : V) : Prop where
  span : Span C e
  root : e k = h
  table : ∀ i, d (ρ i) = e i

theorem Place.inj (u : Place C d e ρ k h) : Function.Injective ρ := by
  intro i j t
  exact u.span.inj (by rw [←u.table,t,u.table])

theorem Place.size (u : Place C d e ρ k h) (v : Form P C h q L) : n ≤ 2 := by
  have sub : univ.image e ⊆ {h,P.mate h} := by
    intro i b
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
    simp only [mem_insert,mem_singleton]
    cases v with
    | point p => exact Or.inl ((p.singleton _).mp (u.span.mem i))
    | pair p => exact (p.two _).mp (u.span.mem i)
  have w := card_le_card sub
  rw [card_image_of_injective _ u.span.inj,card_univ,Fintype.card_fin] at w
  have t := card_insert_le h {P.mate h}
  rw [card_singleton] at t
  exact w.trans t

def Pending (d : Fin a → V) (C : V → Prop) (z : State a K) :=
  Blank d C z ∧ ∀ i, C (d i) → ∀ j, z.pick i j = false

theorem Pending.sub (u : Pending d C z) (b : ∀ i, U i → C i) : Pending d U z :=
  ⟨u.1.sub b,fun i v => u.2 i (b _ v)⟩

theorem Pending.kept (u : Pending d C z) (w : Kept d U z y)
    (h : ∀ i, C i → ¬U i) : Pending d C y :=
  ⟨w.blank h u.1,fun i b j => (congrArg Prod.snd ((w _ (h _ b)).2 j)).trans (u.2 _ b j)⟩

end Leaf

end
end FastLDMI.TS2

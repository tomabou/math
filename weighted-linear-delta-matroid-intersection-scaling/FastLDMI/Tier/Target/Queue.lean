import FastLDMI.Tier.Target.Group

/-! # Every requested owner is covered in a bounded three-way schedule -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Target
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}



variable {η : Words V} {D₀ D₁ D₂ : List (V × V)} {σ₀ : Slots V}

variable {Φ : V → Finset V}

variable {r₀ : Layout V} {d₀ : ℕ}


def queue (v : Axis V) (Φ : V → Finset V) (d₀ : ℕ) (l : List V) :=
  l.foldr (fun h r => Layout.push d₀ (group v Φ h) r) (Layout.empty V)

theorem queue_cons (v : Axis V) (Φ : V → Finset V) (d₀ : ℕ) (l : List V) (h : V) :
    queue v Φ d₀ (h::l) = Layout.push d₀ (group v Φ h) (queue v Φ d₀ l) := rfl

theorem queue_length (v : Axis V) (Φ : V → Finset V) (d₀ : ℕ) (l : List V) :
    (queue v Φ d₀ l).len = (l.map fun h => (Φ h).card).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [queue_cons,Layout.len_push,group_length,ih,List.map_cons,List.sum_cons]

theorem queue_budget (v : Axis V) (u : Exact ξ α Φ) (f : Frame ξ α η)
    (y : Tiny.seats ξ.mate) (d₀ : ℕ) :
    (queue v Φ d₀ v.indices).len ≤ 2*(singles ξ.mate).card := by
  have p : v.indices.toFinset = univ := by ext i; simp [v.contains]
  rw [queue_length,← List.sum_toFinset _ v.nodup,p]
  exact u.twice f y

theorem queue_complete (v : Axis V) (u : Exact ξ α Φ) (d₀ : ℕ) (l : List V) :
    Complete ξ α (queue v Φ d₀ l) := by
  induction l with
  | nil => exact Complete.empty
  | cons i l ih => exact ih.next (group_whole v u i)

theorem queue_has (v : Axis V) (u : Exact ξ α Φ) (d₀ : ℕ) (l : List V)
    (a : h ∈ l) (t : Required ξ α h j) : (queue v Φ d₀ l).has h j := by
  induction l with
  | nil => simp at a
  | cons i l ih =>
    rw [queue_cons,Layout.push_has]
    rcases List.mem_cons.mp a with rfl|e
    · exact .inl ((group_mem ..).mpr ⟨rfl,(u _ _).mpr t⟩)
    exact .inr (ih e)

theorem queue_bound (v : Axis V) (u : Exact ξ α Φ) (y : Tiny.seats ξ.mate) (l : List V) :
    Layout.Bound (singles ξ.mate).card (queue v Φ (singles ξ.mate).card l) := by
  induction l with
  | nil => exact Layout.bound_empty _
  | cons i l ih => exact ih.next (by rw [group_length]; exact u.cap y i)

structure Plan (ξ : Base V K) (α : RestorePrice.Jobs V K) (r : Layout V) : Prop
    extends Complete ξ α r where
  one : r.a.length ≤ (singles ξ.mate).card
  two : r.b.length ≤ (singles ξ.mate).card
  three : r.c.length ≤ (singles ξ.mate).card
  cover : ∀ i, Covers ξ α r.a i ∨ Covers ξ α r.b i ∨ Covers ξ α r.c i

theorem queue_plan (v : Axis V) (u : Exact ξ α Φ) (f : Frame ξ α η) (y : Tiny.seats ξ.mate) :
    Plan ξ α (queue v Φ (singles ξ.mate).card v.indices) := by
  have a := queue_bound v u y v.indices
  have b := queue_complete v u (singles ξ.mate).card v.indices
  refine ⟨b,a.one,a.two,a.three (queue_budget v u f y _),b.covers ?_⟩
  exact fun h _ t => queue_has v u _ _ (v.contains h) t
end
end FastLDMI.Tier.Target

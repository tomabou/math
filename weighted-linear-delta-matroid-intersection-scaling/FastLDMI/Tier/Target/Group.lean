import FastLDMI.Tier.Target.Layout

/-! # Coverage and closure under every greedy batch insertion -/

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


open Pulse

theorem Whole.empty (ξ : Base V K) (α : RestorePrice.Jobs V K) :
    Whole ξ α [] := by constructor <;> simp

theorem Whole.append (p : Whole ξ α D₀) (q : Whole ξ α D₁) :
    Whole ξ α (D₀ ++ D₁) := by
  constructor
  · intro h j a
    exact (List.mem_append.mp a).elim (fun e => p.sound e) (fun e => q.sound e)
  intro h j k a b
  exact List.mem_append.mpr ((List.mem_append.mp a).imp (fun e => p.close e b)
    (fun e => q.close e b))

def group (v : Axis V) (Φ : V → Finset V) (h : V) :=
  (collect v (Φ h)).val.map fun j => (h,j)

theorem group_length (v : Axis V) (Φ : V → Finset V) (h : V) :
    (group v Φ h).length = (Φ h).card := by
  rw [group,List.length_map,(Tiny.collect_card v (Φ h)).2.2]

theorem group_mem (v : Axis V) (Φ : V → Finset V) (h i j : V) :
    (i,j) ∈ group v Φ h ↔ h = i ∧ j ∈ Φ h := by
  simp [group,(Tiny.collect_card v (Φ h)).2.1,and_comm]

theorem group_whole (v : Axis V) (u : Exact ξ α Φ) (h : V) : Whole ξ α (group v Φ h) := by
  constructor
  · intro i j a
    obtain ⟨rfl,d⟩ := (group_mem _ _ _ _ _).mp a
    exact (u h j).mp d
  intro i j k a b
  obtain ⟨rfl,d⟩ := (group_mem _ _ _ _ _).mp a
  exact (group_mem ..).mpr ⟨rfl,(u h k).mpr b⟩

structure Complete (ξ : Base V K) (α : RestorePrice.Jobs V K) (r : Layout V) : Prop where
  first : Whole ξ α r.a
  second : Whole ξ α r.b
  third : Whole ξ α r.c

theorem Complete.empty : Complete ξ α (Layout.empty V) :=
  ⟨Whole.empty _ _,Whole.empty _ _,Whole.empty _ _⟩

theorem Complete.next (p : Complete ξ α r₀) (q : Whole ξ α D₀) :
    Complete ξ α (Layout.push d₀ D₀ r₀) := by
  unfold Layout.push
  split_ifs
  · exact ⟨q.append p.first,p.second,p.third⟩
  · exact ⟨p.first,q.append p.second,p.third⟩
  exact ⟨p.first,p.second,q.append p.third⟩

theorem Complete.covers (p : Complete ξ α r₀) (w : ∀ h j, Required ξ α h j → r₀.has h j)
    (i : V) : Covers ξ α r₀.a i ∨ Covers ξ α r₀.b i ∨ Covers ξ α r₀.c i := by
  by_cases h : ∃ j, Required ξ α (α.key i) j
  · obtain ⟨j,t⟩ := h
    rcases w _ _ t with e|e|e
    · exact .inl fun _ y => p.first.close e y
    · exact .inr (.inl fun _ y => p.second.close e y)
    exact .inr (.inr fun _ y => p.third.close e y)
  exact .inl fun j y => (h ⟨j,y⟩).elim
end
end FastLDMI.Tier.Target

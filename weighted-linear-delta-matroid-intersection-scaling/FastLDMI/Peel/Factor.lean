import FastLDMI.Peel.Commute

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Peel
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing Scant
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}

theorem split_prod (L : Unroll.Path P U s)
    (d : ∀ α ∈ J \ B, ∀ γ ∈ J ∩ B, γ ≤ α → Disjoint (s α).scope (s γ).scope) :
    prod s J = prod s (J ∩ B) * prod s (J \ B) := by
  induction J using Finset.induction_on_max with
  | h0 => simp
  | step u J h ih =>
    have l : J ∩ B ⊆ insert u J ∩ B := fun _ y =>
      mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp y).1,(mem_inter.mp y).2⟩
    have r : J \ B ⊆ insert u J \ B := sdiff_subset_sdiff (subset_insert _ _) Subset.rfl
    rw [prod_cons h,ih (fun _ a _ b => d _ (r a) _ (l b))]
    by_cases e : u ∈ B
    · have p : insert u J ∩ B = insert u (J ∩ B) := by ext; simp [e] <;> grind
      have q : insert u J \ B = J \ B := by ext; simp [e] <;> grind
      rw [p,q,prod_cons (fun a b => h a (mem_inter.mp b).1),Matrix.mul_assoc]
    have p : insert u J ∩ B = J ∩ B := by ext; simp [e] <;> grind
    have q : insert u J \ B = insert u (J \ B) := by ext; simp [e] <;> grind
    have a : u ∈ insert u J \ B := mem_sdiff.mpr ⟨mem_insert_self ..,e⟩
    have m := blocks (u:=u) (J:=J ∩ B) L
      (fun b z => d _ a b (l z) (h b (mem_inter.mp z).1).le)
    rw [p,q,prod_cons (fun b z => h b (mem_sdiff.mp z).1),
      ← Matrix.mul_assoc,m.eq,Matrix.mul_assoc]

theorem factor (L : Unroll.Path P U s) (t : Latest J u) :
    prod s J = prod s (part s J u) * prod s (J \ part s J u) := by
  have r := split_prod (J:=J) (B:=part s J u) L
    (fun _ a _ b => separated L t a (mem_inter.mp b).2)
  rwa [inter_eq_right.mpr (show part s J u ⊆ J from filter_subset ..)] at r

theorem forward (L : Unroll.Path P U s) (t : Latest J u) :
    action false (tape s J) =
      action false (tape s (part s J u)) * action false (tape s (J \ part s J u)) :=
  factor L t

theorem backward (L : Unroll.Path P U s) (t : Latest J u) :
    action true (tape s J) =
      action true (tape s (J \ part s J u)) * action true (tape s (part s J u)) := by
  change (prod s J)⁻¹ = (prod s _)⁻¹ * (prod s _)⁻¹
  rw [factor L t,Matrix.mul_inv_rev]

end
end FastLDMI.Peel

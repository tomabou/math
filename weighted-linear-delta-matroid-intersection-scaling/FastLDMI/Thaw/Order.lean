import FastLDMI.Thaw.Tape

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Thaw
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable [DecidableEq K]

theorem lowers (d : ∀ a ∈ r, Disjoint o.scope a.scope) (A : Matrix V V K) :
    lower r (undo o A) = undo o (lower r A) := by
  induction r generalizing A with
  | nil => rfl
  | cons b r ih =>
    change lower r (undo b (undo o A)) = undo o (lower r (undo b A))
    rw [← switches (d _ (.head _))]
    exact ih (fun _ y => d _ (.tail _ y)) _

theorem interchange (d : ∀ a ∈ J, Disjoint o.scope (s a).scope) (A : Matrix V V K) :
    lower (tape s J) (undo o A) = undo o (lower (tape s J) A) := by
  apply lowers
  intro b q
  obtain ⟨a,x,rfl⟩ := List.mem_map.mp q
  exact d a ((mem_sort _).mp x)

theorem split_apply
    (d : ∀ α ∈ J \ B, ∀ γ ∈ J ∩ B, γ ≤ α → Disjoint (s α).scope (s γ).scope)
    (A : Matrix V V K) :
    lower (tape s J) A = lower (tape s (J \ B)) (lower (tape s (J ∩ B)) A) := by
  induction J using Finset.induction_on_max generalizing A with
  | h0 => simp [tape,lower]
  | step u J h ih =>
    have l : J ∩ B ⊆ insert u J ∩ B := fun _ y =>
      mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp y).1,(mem_inter.mp y).2⟩
    have r : J \ B ⊆ insert u J \ B := sdiff_subset_sdiff (subset_insert _ _) Subset.rfl
    rw [tape_cons h]
    change lower (tape s J) (undo (s u) A) = _
    rw [ih (fun _ a _ b => d _ (r a) _ (l b))]
    by_cases e : u ∈ B
    · have p : insert u J ∩ B = insert u (J ∩ B) := by ext; simp [e] <;> grind
      have q : insert u J \ B = J \ B := by ext; simp [e] <;> grind
      rw [p,q,tape_cons (fun a b => h a (mem_inter.mp b).1)];rfl
    have p : insert u J ∩ B = J ∩ B := by ext; simp [e] <;> grind
    have q : insert u J \ B = insert u (J \ B) := by ext; simp [e] <;> grind
    have a : u ∈ insert u J \ B := mem_sdiff.mpr ⟨mem_insert_self ..,e⟩
    have m := interchange (o:=s u) (J:=J ∩ B) (s:=s)
      (fun b z => d _ a b (l z) (h b (mem_inter.mp z).1).le) A
    rw [p,q,tape_cons (fun b z => h b (mem_sdiff.mp z).1),m];rfl

theorem apart (w₀ : Unroll.Path P U s) (t : Latest J u) (A : Matrix V V K) :
    lower (tape s J) A =
      lower (tape s (J \ part s J u)) (lower (tape s (part s J u)) A) := by
  have r := split_apply (J:=J) (B:=part s J u) (s:=s)
    (fun _ a _ b => separated w₀ t a (mem_inter.mp b).2) A
  rwa [inter_eq_right.mpr (show part s J u ⊆ J from filter_subset ..)] at r

end
end FastLDMI.Thaw

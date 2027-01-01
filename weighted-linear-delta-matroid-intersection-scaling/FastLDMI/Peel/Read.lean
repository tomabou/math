import FastLDMI.Peel.Sift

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
variable [DecidableEq K]

def marked (D : Finset V) (l h : ℕ) (C : Finset V) : Prop :=
  (D ∩ C).Nonempty ∧ l ≤ C.card ∧ C.card ≤ h

instance (D : Finset V) (l h : ℕ) (C : Finset V) : Decidable (marked D l h C) := by
  unfold marked;infer_instance

def active (s : Fin k → Event V K) (D : Finset V) (l h : ℕ) :=
  univ.filter fun a => marked D l h (s a).scope

def flag (D : Finset V) (l h : ℕ) (o : Event V K) := decide (marked D l h o.scope)

def omitFlag (D : Finset V) (l h : ℕ) (C : Finset V) := !decide (marked D l h C)

theorem convex_active (s : Fin k → Event V K) (D : Finset V) (l h : ℕ) :
    Convex s (active s D l h) := by
  intro a b c u v _ _ e j
  obtain ⟨_,d,x,_⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨mem_univ _,d.mono (inter_subset_inter_left e),
    x.trans (card_le_card e),(card_le_card j).trans (mem_filter.mp v).2.2.2⟩

theorem tape_all (s : Fin k → Event V K) : tape s univ = (List.ofFn s).reverse := by
  have e : (univ : Finset (Fin k)).sort (· ≥ ·) = (List.finRange k).reverse :=
    (sortedGT_sort _).eq_of_mem_iff (List.sortedLT_finRange k).reverse (by simp)
  rw [tape,e,List.map_reverse,List.ofFn_eq_map]

theorem tape_filter (s : Fin k → Event V K) (J : Finset (Fin k)) (f : Event V K → Bool) :
    tape s (J.filter fun i => f (s i)) = (tape s J).filter f := by
  induction J using Finset.induction_on_max with
  | h0 => simp [tape]
  | step a J h ih =>
    rw [filter_insert,tape_cons h,List.filter_cons]
    split
    next e => rw [tape_cons (fun _ x => h _ (mem_filter.mp x).1),ih]
    next e => rw [ih]

theorem active_val (s : Fin k → Event V K) (D : Finset V) (l h : ℕ) :
    tape s (active s D l h) = (List.ofFn s).reverse.filter (flag D l h) := by
  have e := tape_filter s univ (flag D l h)
  simpa [flag,active,tape_all] using e

theorem skip_val (D : Finset V) (l h : ℕ) (r : List (Event V K)) :
    ((r.filter (flag D l h)).map Veil.act).prod = (r.map (Veil.choose (omitFlag D l h))).prod := by
  induction r with
  | nil => rfl
  | cons o r ih =>
    rw [List.filter_cons,List.map_cons,List.prod_cons,← ih]
    by_cases e : marked D l h o.scope <;> simp [flag,Veil.choose,omitFlag,e]

theorem active_action (s : Fin k → Event V K) (D : Finset V) (l h : ℕ) (b : Bool) :
    action b (tape s (active s D l h)) =
      Shear.transport b (omitFlag D l h) (List.ofFn s) := by
  rw [action,active_val,skip_val];rfl

end
end FastLDMI.Peel

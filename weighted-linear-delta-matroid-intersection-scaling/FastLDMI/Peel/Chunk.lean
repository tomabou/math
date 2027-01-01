import FastLDMI.Peel.Slice
import FastLDMI.Unroll.Height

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

theorem to_window (L : Unroll.Path P U s) (t : Latest J u) (c : Convex s J) :
    ∃ i l, part s J u = window s i l (u.val+1) ∧ i ∈ (s u).scope ∧ l ≤ u.val := by
  have z := center L t
  have v : (part s J u).Nonempty := ⟨_,z⟩
  let a := (part s J u).min' v
  have e : a ∈ part s J u := min'_mem .. 
  have r := (L.step a).hub
  have p := sub L t e r
  have k := (mem_part.mp e).1
  refine ⟨(s a).hub,a.val,?_,p,t.2 a k⟩
  ext γ
  rw [Ridge.mem_window_iff]
  constructor
  · intro j
    have l : a ≤ γ := min'_le _ _ j
    exact ⟨l,Nat.lt_succ_of_le (t.2 _ (mem_part.mp j).1),included L t e j l r⟩
  rintro ⟨m,n,g⟩
  have l : a ≤ γ := m
  have b : γ ≤ u := Nat.le_of_lt_succ n
  have h := L.laminar l r g
  exact grows L t e (c k t.1 l b h (L.laminar b g p)) h

def Bounded (s : Fin k → Event V K) (n : ℕ) :=
  ∀ i, (univ.filter fun a => i ∈ (s a).scope).card ≤ n

theorem size_cut (e : Bounded s n) (a : J = window s i l h) : J.card ≤ n := by
  subst J
  exact (card_le_card (fun _ t => mem_filter.mpr
    ⟨mem_univ _,(Ridge.mem_window_iff.mp t).2.2⟩)).trans (e i)

theorem below (L : Unroll.Path P U s) (t : Latest J u) (a : α ∈ J \ part s J u)
    (b : i ∈ (s α).scope) (e : i ∈ (s u).scope) :
    2*(s α).scope.card ≤ (s u).scope.card := by
  obtain ⟨q,z⟩ := mem_sdiff.mp a
  exact le_of_not_gt fun y => z (mem_part.mpr ⟨q,L.laminar (t.2 _ q) b e (L.step _).hub,y⟩)

theorem separated (L : Unroll.Path P U s) (t : Latest J u) (a : α ∈ J \ part s J u)
    (b : γ ∈ part s J u) (v : γ ≤ α) : Disjoint (s α).scope (s γ).scope := by
  obtain ⟨y,z⟩ := mem_sdiff.mp a
  exact disjoint_left.mpr fun _ ha hb => z (grows L t b y (L.laminar v hb ha))

variable [DecidableEq K]

theorem group_ok (F : Setup T K v w M β R)
    (L : Unroll.Path P U s) (t : Latest J u) (d : Convex s J)
    (e : Bounded s (R*M)) (sh : Short s) (g : Width s D c)
    (m : ∀ a ∈ J, Mark s D a) (b : Bool) (A : Matrix V W K) :
    (perform T v w M (M^2) (s u).scope.card b (s u) (tape s (part s J u)) A).Ensures
      (fun B => Bᵀ = Aᵀ * action b (tape s (part s J u)))
      (budget M β R (s u).scope.card (part s J u).card (5 * ∑ a ∈ part s J u, c a)) := by
  obtain ⟨_,_,x,y,z⟩ := to_window L t d
  exact window_ok F L sh g x y z (size_cut e x) (fun _ h => m _ (mem_part.mp h).1) b A

end
end FastLDMI.Peel

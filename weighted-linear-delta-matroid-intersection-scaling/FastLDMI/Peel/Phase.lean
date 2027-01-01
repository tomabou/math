import FastLDMI.Peel.Program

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

theorem phase_paid {loop : List (Item V K) → Transform V W K}
    (F : Setup T K v w M β R) (L : Unroll.Path P U s) (t : Latest J u)
    (d : Convex s J) (e : Bounded s (R*M)) (sh : Short s) (g : Width s D c)
    (m : ∀ a ∈ J, Mark s D a) (j : J.card ≤ M^2)
    (p : Paid (loop (items s (J \ part s J u))) (action b (tape s (J \ part s J u)))
      (bill M β R s (J \ part s J u) c)) (A : Matrix V W K) :
    (phase T v w M (M^2) b loop (items s J) (tag (s u)) A).Ensures
      (fun B => Bᵀ = Aᵀ * action b (tape s J)) (bill M β R s J c - 4) := by
  have h := paid_join L t (group_ok F L t d e sh g m b) p A
  have x := sift_le (tag (s u)) (items s J)
  rw [items_length] at x
  have a := affordable L t j F.side β R c
  let Z := (tape s (part s J u),items s (J \ part s J u))
  unfold phase
  refine Ensures.mono (Pulse.fixed (sift_val s J u) x
    (m:=2+1+(2+1+(2+1+(2+1+(3+Scant.budget M β R (s u).scope.card
      (part s J u).card (5*∑ a ∈ part s J u, c a)+bill M β R s (J \ part s J u) c))))) ?_) ?_
  · exact Pulse.fixed rfl (show (fst Z).time ≤ 2 from le_rfl)
      (Pulse.fixed rfl (show (snd Z).time ≤ 2 from le_rfl)
        (Pulse.fixed rfl (show (fst (tag (s u))).time ≤ 2 from le_rfl)
          (Pulse.fixed rfl (show (snd (tag (s u))).time ≤ 2 from le_rfl) h)))
  omega

theorem items_front (s : Fin k → Event V K) (t : Latest J u) :
    ∃ xs, items s J = tag (s u) :: xs := by
  have d (a) (b : a ∈ J.erase u) : a < u :=
    lt_of_le_of_ne (t.2 _ (mem_erase.mp b).2) (mem_erase.mp b).1
  exact ⟨_,(congrArg (items s) (insert_erase t.1)).symm.trans (items_cons d)⟩

theorem sweep_paid (F : Setup T K v w M β R) (L : Unroll.Path P U s)
    (d : Convex s J) (e : Bounded s (R*M)) (sh : Short s) (g : Width s D c)
    (m : ∀ a ∈ J, Mark s D a) (j : J.card ≤ M^2) (b : Bool)
    (h : J.card ≤ t) :
    Paid (sweep T v w M (M^2) b t (items s J)) (action b (tape s J))
      (bill M β R s J c) := by
  induction t generalizing J with
  | zero =>
    have a := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst J; intro A; cases b <;> simp [Ensures,sweep,action,tape,bill] <;> omega
  | succ t ih =>
    rcases J.eq_empty_or_nonempty with rfl|v₀
    · intro A; cases b <;> simp [Ensures,sweep,action,items,tape,bill,inspect] <;> omega
    let u := J.max' v₀
    have y : Latest J u := ⟨max'_mem ..,fun _ k => le_max' _ _ k⟩
    have i := drop_card L y
    have a := ih (rest L y d) (fun _ v => m _ (mem_sdiff.mp v).1) (i.le.trans j) (by omega)
    intro A
    obtain ⟨x,r⟩ := phase_paid F L y d e sh g m j a A
    have p : 4 ≤ bill M β R s J c := by unfold bill;omega
    obtain ⟨xs,z⟩ := items_front s y
    rw [z] at x r
    have q := sweep_cons T v w M (M^2) b t xs (tag (s u)) A
    unfold Ensures
    rw [z,q.1,q.2]
    exact ⟨x,by omega⟩

end
end FastLDMI.Peel

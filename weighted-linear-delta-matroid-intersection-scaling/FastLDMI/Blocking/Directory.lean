import FastLDMI.Blocking.Address

/-! Scattering the unique keys once gives the two address dictionaries.
Keys include a visible step index or zero for the origin. -/
namespace FastLDMI.Blocking

open LDMI Finset Layers
noncomputable section
open scoped Classical

variable {V E U : Type} 
    {c x : V} {i j : U} {k a : ℕ} {e : Option E}
    {S B : Finset V} {n : V → ℕ} {L : V → List (ℕ × E)}

namespace Deck

variable {Z : List (Slot V E)} {p : Slot V E} {a₀ b₀ : List V}


section Index
variable {A : Type} [DecidableEq A] {f : U → Option A} {y : A} {D : List U}

def index (f : U → Option A) : List U → A → Option U
  | [] => fun _ => none
  | i::D =>
    match f i with
    | none => index f D
    | some k => Function.update (index f D) k (some i)

theorem index_value (e : index f D y = some i) : f i = some y := by
  induction D with
  | nil => contradiction
  | cons j D ih =>
    rw [index] at e
    cases a : f j with
    | none => rw [a] at e; exact ih e
    | some b =>
      rw [a] at e
      by_cases k : y = b
      · subst b
        simp only [Function.update_self,Option.some.injEq] at e
        exact e ▸ a
      rw [show (match some b with
        | none => index f D
        | some k => Function.update (index f D) k (some j)) =
          Function.update (index f D) b (some j) from rfl,Function.update_of_ne k] at e
      exact ih e

theorem index_iff (uniq : ∀ i j, f i = some y → f j = some y → i = j) (m : i ∈ D) :
    index f D y = some i ↔ f i = some y := by
  refine ⟨index_value,fun a => ?_⟩
  induction D with
  | nil => contradiction
  | cons j D ih =>
    by_cases t : f j = some y
    · have e := uniq _ _ t a
      rw [index,t]
      simp [e]
    have s := ih ((List.mem_cons.mp m).resolve_left (by rintro rfl; contradiction))
    rw [index]
    cases p : f j with
    | none => exact s
    | some b =>
      have z : y ≠ b := by rintro rfl; contradiction
      exact (Function.update_of_ne z _ _).trans s
end Index

def search (m : ℕ) : Option (Slot V E × Bool) → Option (V × ℕ)
  | some ((c,.source),false) => some (c,0)
  | some ((c,.step k),false) => if k < m then some (c,k+1) else none
  | _ => none

theorem search_zero {w : Option (Slot V E × Bool)} {m : ℕ} :
    search m w = some (c,0) ↔ w = some ((c,.source),false) := by
  rcases w with _|⟨⟨x,_|a|⟨a,e⟩⟩,b⟩
  · simp [search]
  all_goals cases b <;> simp [search]

theorem search_succ {w : Option (Slot V E × Bool)} {m : ℕ} :
    search m w = some (c,k+1) ↔ k < m ∧ w = some ((c,.step k),false) := by
  rcases w with _|⟨⟨x,_|a|⟨a,e⟩⟩,b⟩
  · simp [search]
  all_goals cases b <;> simp [search] <;> grind

theorem search_bound {w : Option (Slot V E × Bool)} {m : ℕ}
    (t : search m w = some (c,k)) : k ≤ m := by
  cases k with
  | zero => omega
  | succ k => exact Nat.succ_le_of_lt (search_succ.mp t).1

variable [DecidableEq V]

def directory (Z : List (Slot V E)) :=
  index (fun i => search Z.length (reader Z i)) (List.finRange (Z.length+Z.length+1))

def supply (Z : List (Slot V E)) : Deck V E (Addr Z.length) where
  read := reader Z
  mate := flip Z.length
  atStep c k := (directory Z (c,k+1)).getD (blank Z.length)
  origin c := directory Z (c,0)

variable {w : Addr Z.length}

theorem directory_zero (d : (Z.filter keys).Nodup) :
    directory Z (c,0) = some w ↔ reader Z w = some ((c,.source),false) := by
  refine (index_iff ?_ (by simp)).trans search_zero
  exact fun _ _ a b => reader_inj d rfl (search_zero.mp a) (search_zero.mp b)

theorem directory_succ (d : (Z.filter keys).Nodup) :
    directory Z (c,k+1) = some w ↔ k < Z.length ∧ reader Z w = some ((c,.step k),false) := by
  refine (index_iff ?_ (by simp)).trans search_succ
  exact fun _ _ a b => reader_inj d rfl (search_succ.mp a).2 (search_succ.mp b).2

end Deck
end
end FastLDMI.Blocking

import FastLDMI.Resin.Anchor

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Resin
open Global.Finder Jet
noncomputable section

variable {V K : Type} [Field K] {i j h k : V} {x : V → K}
    {s : Slots V} {q : V → ℤ} {J : List V} {u : Record V K}
    {l m n a b : ℕ} {z y : Rod V K} {D E : List (Rod V K)}

variable {O : Layout V K} {e : Note V K} {W T : List (Note V K)}
    {R S : (V → K) → Prop}

variable {r t : Tip K} {ξ : ℕ → K}

variable {v : Link O R S e a b} {g : Trail O S b W}
    {w : Ready O W D} {y₀ : Holds O R a r}
    {before : ∀ i, e.arm = some i → ∀ j, Has W j → O.slots.height j < O.slots.height i}


variable [DecidableEq V] [DecidableEq K]

def start (i : V) (e : Note V K) (r : Tip K) : Rod V K :=
  ⟨i,i,r.key,Function.update (fun _ => 0) i (gain e r)⟩

def grow (i : V) (e : Note V K) (r : Tip K) (z : Rod V K) : Rod V K :=
  ⟨i,z.stop,r.key,Function.update z.coeff i (gain e r)⟩

def add (i : V) (e : Note V K) (r : Tip K) : List (Rod V K) → List (Rod V K)
  | [] => [start i e r]
  | z::D => if z.key = r.key then grow i e r z :: D else start i e r :: z :: D

theorem value_other (n : j ≠ i) :
    value (add i e r D) ξ j = value D ξ j := by
  cases D with
  | nil => simp [add,value,start,Function.update_of_ne n]
  | cons z D =>
    rw [add]
    split
    · next h => simp [value,grow,Function.update_of_ne n,h]
    simp [value,start,Function.update_of_ne n]

theorem holds_key (D : List (Rod V K)) (i : V) (e : Note V K) (r : Tip K) :
    ∃ z E, add i e r D = z::E ∧ z.key = r.key := by
  cases D with
  | nil => exact ⟨_,_,rfl,rfl⟩
  | cons z D =>
    rw [add]
    split <;> exact ⟨_,_,rfl,rfl⟩

include before
theorem absent (p : e.arm = some i) : ¬Has W i :=
  fun h => lt_irrefl _ (before i p i h)

include w
theorem value_self (p : e.arm = some i) :
    value (add i e r D) ξ i = gain e r * ξ r.key := by
  have n := absent (before:=before) p
  have t := w.extra n ξ
  cases D with
  | nil => simp [value,add,start]
  | cons z D =>
    have u : z.coeff i = 0 := by_contra fun m => n ((w.good _ (.head _)).scope i m).1
    have a : value D ξ i = 0 := by simpa [value,u] using t
    rw [add]
    split
    · change _ + value D ξ i = _
      simp [grow,a]
    change _ + value (z::D) ξ i = _
    simp [start,t]


end
end FastLDMI.Resin

import FastLDMI.Spoke.Test

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

theorem collision_ok (x : s.Valid M) (e : Fan D H) (g : i ∈ H)
    (u : ∀ j, j ∉ H → j ∈ r) :
    match collision D s i r with
    | none => ∀ a, ¬s.clash D i a
    | some a => s.earliest D i a := by
  have aux (l : List V) : s.Best D i (none :: l.map some) (collision D s i l) := by
    induction l using List.reverseRecOn with
    | nil => exact (show s.Best D i [] none by simp [Best]).snoc none
    | append_singleton l j ih =>
      simp only [collision,List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append,
        List.map_cons,List.map_nil]
      exact ih.snoc _
  have cover (a : Option V) (t : s.clash D i a) : a ∈ none :: r.map some := by
    cases a with
    | none => simp
    | some j =>
      have f : s.tag j ≠ s.tag i := t.2.1
      exact .tail _ (List.mem_map_of_mem (u j (fun y => f (x.star_tag (e.together j y i g)))))
  have h := aux r
  cases b : collision D s i r with
  | none => rw [b,Best] at h;exact fun a m => h a (cover a m) m
  | some a => rw [b,Best] at h;exact ⟨h.1,fun c j => h.2 c (cover c j) j⟩

variable [DecidableEq K]

/-- During a run of consecutive confirmations the passive coordinate
is constant on the large star. Once a nonzero coefficient has been
seen, no further first contacts can occur within that star. -/
def Paid (D : Data V K) (H : Finset V) (s : State V K) (b : Bool) :=
  b → ∀ i ∈ H, ∀ j ∈ H, D.B j (s.tag i) ≠ 0 → s.seen j = true

theorem Paid.next {b : Bool} (y : Paid D H s b)
    (x : s.Valid M) (e : Fan D H) (m : i ∈ H) :
    Paid D H (s.commit D i) (b || decide (s.ratio D i ≠ 0)) := by
  intro p j n k r g
  change D.B k (s.tag j) ≠ 0 at g
  rw [x.star_tag (e.together j n i m)] at g
  rw [Bool.or_eq_true] at p
  rcases p with a|a
  · exact seen_old (y a i m k r g)
  have q : (D.B *ᵥ s.trial D i) k ≠ 0 := by
    rw [State.trial,←Machine.Code.col_cell,e.empty _ r _ m,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (of_decide_eq_true a) g)
  simp [State.commit,q]

theorem Paid.skip {b : Bool} (y : Paid D H s b) (e : Fan D H) (m : i ∈ H)
    (c : b = true ∨ s.ratio D i = 0) (r : j ∈ H) :
    (s.commit D i).seen j = s.seen j ∧ (s.commit D i).first j = s.first j := by
  by_cases a : s.seen j = true
  · exact ⟨(seen_old a).trans a.symm,first_old a⟩
  have g : (D.B *ᵥ s.trial D i) j = 0 := by
    rw [State.trial,←Machine.Code.col_cell,e.empty _ r _ m]
    rcases c with c|c
    · have h := not_not.mp (fun z => a (y c i m j r z))
      rw [h,mul_zero,sub_zero]
    rw [c,zero_mul,sub_zero]
  simp [State.commit,g]


end
end FastLDMI.Spoke

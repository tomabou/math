import FastLDMI.Crag.Loops

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Crag
open Global.Finder Arms Polar Gale Shoal Reef
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j k p : U} {x y : U → K} {z : V} {g : V → K} {q : U → ℤ} {S : Slots U}
    {s t d : Finset V} {A X Y : Site V K} {N β b n : ℕ}

variable {C : Context U V K} {L : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K}


variable {E : Type} [DecidableEq K]

def testAt (g : E → K) (i : E) := do
  let x ← Pulse.read g i
  let b ← Pulse.fzero x
  Pulse.join b i

def next (z : Bool × E) (u : Option E) := do
  let b ← Pulse.fst z
  Pulse.test b (fun _ => Pulse.ref u) fun _ => do
    let i ← Pulse.snd z
    Pulse.ref (some i)

def locate (g : E → K) (l : List E) := Pulse.roll l (testAt g) none next

theorem locate_ok (g : E → K) (l : List E) :
    (locate g l).Ensures (Choice g l) (3+26*l.length) := by
  induction l with
  | nil => exact ⟨hush_nil,le_rfl⟩
  | cons i l ih =>
    simp only [Pulse.Ensures,locate,Pulse.roll,testAt,next,Pulse.bind_val,Pulse.bind_time,
      Pulse.join,Pulse.read,Pulse.fst,Pulse.snd,Pulse.test_val,Pulse.test_time,
      Pulse.ref_val,Pulse.ref_time,Pulse.fzero,List.length_cons,decide_eq_true_eq] at ih ⊢
    by_cases h : g i = 0
    · rw [if_pos h,if_pos h]
      refine ⟨?_,by omega⟩
      cases z : (Pulse.roll l _ _ _).val with
      | none => rw [z] at ih;exact hush_cons.mpr ⟨h,ih.1⟩
      | some a =>
        rw [z] at ih
        rw [←List.singleton_append]
        exact First.append.mpr (.inr ⟨by simp [h],ih.1⟩)
    rw [if_neg h,if_neg h]
    exact ⟨⟨[],_,rfl,hush_nil,h⟩,by omega⟩

theorem prior_fin {i : Fin n} {P R : List (Fin n)} (u : List.finRange n = P ++ i :: R) : ∀ j, j < i → j ∈ P := by
  have x := List.pairwise_lt_finRange n
  rw [u] at x
  have t := (List.pairwise_cons.mp (List.pairwise_append.mp x).2.1).1
  intro j d
  have y := List.mem_finRange j
  rw [u,List.mem_append,List.mem_cons] at y
  exact y.resolve_right (by
    rintro (rfl|m)
    · exact lt_irrefl _ d
    exact d.not_ge (t _ m).le)


end
end FastLDMI.Crag

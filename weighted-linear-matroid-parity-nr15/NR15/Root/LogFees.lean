import NR15.Root.Effects

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

theorem Known.sup (p : Known N L) (h : N ⊆ R) : Known R L := by
  intro e t
  exact (p _ t).imp_left (fun a => ⟨h a.1,h a.2⟩)

theorem Known.append (p : Known N L) (q : Known N M) : Known N (L++M) :=
  fun _ t => (List.mem_append.mp t).elim (p _) (q _)

theorem Known.raise (p : Known N L) (P : Finset ℕ) : Known N (raises P L) := by
  intro e t
  obtain ⟨e,v,rfl⟩ := List.mem_map.mp t
  exact p e v

theorem Extends.charged (p : Extends x y) (e : Refer x.named t ∨ t.2.2 = 0) :
    y.charged t = x.charged t := by
  rcases e with m|q
  · simp [Sheet.charged,black,p.mono _ m.1]
  simp [Sheet.charged,q]

theorem Extends.lights (p : Extends x y) (q : Known x.named L) :
    y.lights L = x.lights L := by
  unfold Sheet.lights
  exact congrArg List.sum (List.map_congr_left (fun _ m => p.charged (q _ m)))

@[simp] theorem lights_empty (x : Sheet F) : x.lights [] = 0 := rfl
@[simp] theorem lights_single (x : Sheet F) (e : Hint F) : x.lights [e] = x.charged e.1 := by
  simp [lights]

theorem lights_raise (x : Sheet F) (L : Log F) (P : Finset ℕ) :
    x.lights (raises P L) = x.lights L := by simp [lights,raises,Function.comp_def]
theorem lights_append (x : Sheet F) (L M : Log F) :
    x.lights (L++M) = x.lights L + x.lights M := by simp [lights]
@[simp] theorem length_raise (L : Log F) (P : Finset ℕ) :
    (raises P L).length = L.length := by simp [raises]

theorem sweepKnown (s : Sweep F p out Z Z' L) (N : Finset ℕ) : Known N L := by
  induction s with
  | stop => simp [Known]
  | fire m _ _ _ ih =>
    intro v t
    rcases List.mem_cons.mp t with rfl|g
    · exact Or.inr rfl
    exact ih _ g

theorem sweep_lights (s : Sweep F p out Z Z' L) (x : Sheet F) : x.lights L = 0 := by
  induction s with
  | stop => rfl
  | fire m _ _ _ ih =>
    simp [lights,charged,direct] at *
    exact ih

theorem fork_length (k : ℕ) (L M H : Log F) :
    (forkLog k L M H).length = L.length + (M.length + H.length) := by
  simp [forkLog]
theorem fork_lights (x : Sheet F) (k : ℕ) (L M H : Log F) :
    x.lights (forkLog k L M H) = x.lights L + (x.lights M + x.lights H) := by
  simp [forkLog,lights_append,lights_raise]

theorem Call.swap (p : Call X x i j n y L) : Call X x j i n y L :=
  ⟨p.toEffect.swap,fun k m b c d e => p.stop k m b c e d,p.budget,p.labels,
    by rw [max_comm]; exact p.paid,p.declared⟩

end Sheet
end Symbol
end NR15.Root.Flag

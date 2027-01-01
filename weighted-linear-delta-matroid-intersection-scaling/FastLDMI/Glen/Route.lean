import FastLDMI.Glen.Pass

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Glen
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}




open External
variable [DecidableEq K]

theorem localRate (g : Plan kern K v M β R) (b : C.card ≤ M)
    (p : (C ∩ D).Nonempty) : Rate v v kern K C (C ∩ D) (M^2) β := by
  have a := g.base
  exact ⟨⟨a,by omega,(Nat.pow_le_pow_left b 2).trans (by omega),inter_subset_left,p⟩,g.dense⟩

abbrev Good (P Q : Input V K) (D C : Finset V) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (τ : Twig V K) :=
  Correct (Fintype.card V+1) (4*(C ∩ D).card) P Q C (C ∩ D) h q L τ

theorem direct (u : Rate v v kern K C (C ∩ D) (M^2) β)
    (p : Old M R P Q D C h q L τ) (n₀ : (C ∩ D).Nonempty)
    (y : Good P Q D C h q L τ z₀) (A : Matrix V V K) :
    (route kern v v C (C ∩ D) 4 P.mate (tree h q τ) z₀ A).Ensures
      (Acts C A z₀.rotation) (253000*External.unit 4 β (M^2) C (C ∩ D)) := by
  obtain ⟨N,a,b⟩ := y
  unfold route
  apply Ensures.mono (n:=3+v.len*21+1+(3+v.len*21+1+(28+1+(3+1+
    (2+252000*External.unit 4 β (M^2) C (C ∩ D))))))
  · apply Pulse.fixed (External.size_val v C) (External.size_le ..)
    apply Pulse.fixed (External.size_val v _) (External.size_le ..)
    apply Pulse.fixed (fourth_val _) (fourth_le _)
    apply after_time (show (le ((C ∩ D).card^4) C.card).time ≤ 3 from le_rfl)
    apply dispatch
    · exact fun d => short_ok u d (p.brief d n₀) a b A
    · exact fun d => (dense_ok u d 4 z₀.rotation A).mono (Nat.mul_le_mul_right _ (by decide))
  have := u.pos 4
  have := u.wide 4
  have := u.size.ground
  omega

theorem stays_diag (C : Finset V) (H : Matrix V V K) : Stays C (diagonal C H) :=
  ⟨border C H,fun j a i => if_neg (fun u => a u.2)⟩

def act (kern : MM.Kernels) (v : Axis V) (C I : Finset V)
    (μ : V → V) (x : Store V K) (z₀ : Answer V K) : Engine V K :=
  fun o => do
    let A ← Small.Code.slab v v univ C o
    route kern v v C I 4 μ x z₀ A

theorem sends (u : Rate v v kern K C (C ∩ D) (M^2) β) (p : Old M R P Q D C h q L τ)
    (n₀ : (C ∩ D).Nonempty) (y : Good P Q D C h q L τ z₀) :
    Sends C (diagonal C z₀.rotation) (255000*External.unit 4 β (M^2) C (C ∩ D))
      (act kern v C (C ∩ D) P.mate (tree h q τ) z₀) := by
  refine ⟨stays_diag ..,?_⟩
  intro A o g
  apply (External.data u 4 g).then_le (m:=253000*External.unit 4 β (M^2) C (C ∩ D))
    (by have := u.pos 4;omega)
  intro X d
  apply (direct u p n₀ y X).post
  intro B a
  apply exact_column (stays_diag ..)
  intro U _ _ e s
  rw [Isle.diag_sub s]
  exact External.input d a s


end
end FastLDMI.Glen

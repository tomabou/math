import FastLDMI.Fir.Long

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Fir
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



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}

open Amber
variable {level rate : ℕ}


open Orchard
variable {c₀ c₁ : ℕ} {Z₄ : V → Matrix V V K}

open Water River
variable {w : Work V K} {v₁ v₂ : Pulse (Family V K)} {r₀ : River.Page V K}
   {rs₀ : List (River.Page V K)} {X₄ X₅ X₆ : Ink V K}

variable [DecidableEq K] {d₁ d₂ : Pulse (Vine.Roll V K)}

open Vine
variable {seed : Store V K} {job₀ job₁ : Pulse (Reply V K)}


/-- Only the nonempty, large case makes further recursive calls. -/
def choose (kern : MM.Kernels) (v : Axis V) (M : ℕ) (D : Finset V) (μ : V → V)
    (old new : V → ℤ) (big : ℕ → Work V K) : Work V K :=
  fun C h q τ X => do
    let b ← Small.Code.active v C D
    test b (fun _ => do
      let a ← External.size v C
      let c ← le a M
      test c (fun _ => Glen.short kern v μ old new D C h q τ X)
        (fun _ => big a C h q τ X))
      (fun _ => Glen.skip v h q τ X)

theorem choose_ok (s : Plan kern K v M β R) (b : Old M R P Q D C h q L τ)
    (big : ℕ → Work V K)
    (e : (C ∩ D).Nonempty → M < C.card →
      Paid v M R level β P Q D C h q L τ X₀ (big C.card C h q τ X₀)) :
    let u := choose kern v M D P.mate P.pay Q.pay big C h q τ X₀
    Finished v M D P Q C h q L τ X₀ u.val ∧
      (u.time:ℤ)+↑(1100*(v.len+1):ℕ) ≤
        (tariff β R:ℤ)*debit M R level D C (tree h q τ) u.val.1 := by
  have a := Small.Code.active_le v C D
  have c := External.size_le v C
  have p : (Small.Code.active v C D).val ↔ (C ∩ D).Nonempty := by
    rw [Small.Code.active_val]
    simp only [Finset.Nonempty,mem_inter]
  simp only [choose,bind_time,bind_val,test_val,test_time,p,External.size_val,Pulse.le,
    decide_eq_true_eq]
  by_cases t : (C ∩ D).Nonempty
  · rw [if_pos t,if_pos t]
    by_cases g : C.card ≤ M
    · rw [if_pos g,if_pos g]
      have r := cheap s b.root (Glen.short_ok s g b t X₀) level
      exact ⟨r.1,by have := r.2;omega⟩
    rw [if_neg g,if_neg g]
    exact ⟨(e t (not_le.mp g)).1,by have := (e t (not_le.mp g)).2;omega⟩
  rw [if_neg t,if_neg t]
  have g := (Glen.absent s b t X₀).mono
    (Nat.mul_le_mul_right _ (show 110 ≤ 1000000000 by decide))
  have r := cheap s b.root g level
  exact ⟨r.1,by have := r.2;omega⟩


end
end FastLDMI.Fir

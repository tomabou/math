import FastLDMI.River.Branch

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.River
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
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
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
variable [DecidableEq K]

variable {r r' : Page V K} {rs rs' rs₀ : List (Page V K)} {p₀ p₁ p₂ p₃ : ℕ} {z₀ z₁ z₂ : ℕ}
open Current

variable {run : Runner V K}


theorem bisect_ok (w₀ : Current.Layout T K v v E M a (M^2) β R)
    (good : Works M a β R D E v μ n run)
    (s : Flow M a D E v μ J x X₀ rs C y X₁ l₀ p₀ z₀)
    (e : Rows v J C X₂ X₀) (o : l₀.length ≤ R*M) (h : 1 < rs.length)
    (k : Halves rs n (rs₀,rs')) :
    ∃ m, (branch T v E M a run C x X₂ rs₀ rs').Ensures (fun t => t = (y,l₀)) m ∧
      16+(8+rs.length*20+1+(3+(3+m))) ≤ cost M β R (n+1) (C.card-J.card) p₀ z₀ := by
  have g := k.split
  change rs₀ ++ rs' = rs at g
  obtain ⟨I,u,Y,l₁,l₂,p₁,p₂,z₁,z₂,b,d,rfl,rfl,rfl⟩ :=
    Flow.divide (g.symm ▸ s) (show 0 < rs₀.length from k.left)
      (show 0 < rs'.length from k.right)
  refine ⟨_,branch_ok w₀ good b d e o k.left_le k.right_le,?_⟩
  have r := s.extend
  obtain ⟨_,a₀,a₁⟩ := b.extend
  obtain ⟨_,c₀,c₁⟩ := d.extend
  rw [List.length_append] at o
  have p : C.card-J.card = (I.card-J.card)+(C.card-I.card) := by omega
  have f := inc_cost w₀ (show 0 < I.card-J.card by omega)
    (show rs.length ≤ I.card-J.card+(C.card-I.card) by omega)
    (show l₁.length ≤ R*M by omega) n p₁ p₂ z₁ z₂
  rw [p]
  omega

theorem run_many (w₀ : Current.Layout T K v v E M a (M^2) β R)
    (good : Works M a β R D E v μ n (divide (K:=K) T v E M a μ n))
    (s : Flow M a D E v μ J x X₀ rs C y X₁ l₀ p₀ z₀)
    (e : Rows v J C X₂ X₀) (o : l₀.length ≤ R*M)
    (h : 1 < rs.length) (b : rs.length ≤ 2^(n+1)) :
    (divide T v E M a μ (n+1) C x X₂ rs).Ensures (fun t => t = (y,l₀))
      (cost M β R (n+1) (C.card-J.card) p₀ z₀) := by
  obtain ⟨m,d,r⟩ := bisect_ok w₀ good s e o h (rs₀:=(cut rs rs).val.1)
    (rs':=(cut rs rs).val.2) (halves h b)
  apply Ensures.mono _ r
  apply divide_pair h
  unfold bisect
  apply after_time (cut_ok _ _ (by omega)).2
  apply after_time (n:=2) le_rfl
  apply after_time (n:=2) le_rfl
  exact d


end
end FastLDMI.River

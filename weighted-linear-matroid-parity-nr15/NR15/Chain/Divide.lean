import NR15.Chain.Path

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chain

open NR53 Front Wedge Phys Repair NR15.Bank NR15.Ridge NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H N h J i k l m o t d R Q : ℕ}
 {a a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n} {z z' : Cabinet F}
 {p : Mouth.Scale} {S E U : Set (Fin n)} {χ : Fin n → Bool}
 {f : Mem Bool} {v w A V : Grid F} {m₀ m₁ m₂ : Mem ℕ}
 {G G₁ G₂ : Matrix (Fin n) (Fin n) F}
 {X : Type} {goal : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
 {ι : Type*} {T : ι → ℝ} {δ c₀ c₁ c₂ : ℝ} {book : Mem Page}
 {L L₁ L₂ L₃ : List (Stroke F n)}
 {κ : Spin.Archive F (Fin n)} {X₀ : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
variable {x : Task F} {y y₁ y₂ : Answer F} {s : Call F} {W : ℕ → Fin n → F}

variable {j u d₁ d₂ t₁ t₂ k₁ k₂ : ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}


namespace Path
variable (w₁ : Path χ book i k R a₂ a₁ S E t₂)
include w₁

theorem join (w₂ : Path χ book (i+k) l (R+k) a₁ a₀ U E₁ t₁) (e : U ⊆ E) :
    Path χ book i (k+l) R a₂ a₀ S E₁ (t₁+t₂) := by
  induction w₁ with
  | single w => rw [Nat.add_comm 1]; exact cons w w₂ e
  | @cons i k R j t _ _ _ _ _ _ w u h ih =>
    rw [show k+1+l=k+l+1 by omega,← Nat.add_assoc]
    apply cons w _ h
    exact ih (by simpa only [show i+1+k=i+(k+1) by omega,show R+1+k=R+(k+1) by omega] using w₂) e

theorem divide (d₀ : 0 < d) (l₀ : 0 < l) (eq : k=d+l) :
    ∃ a E₂ S₁ t₁ t₃, t₂ = t₁+t₃ ∧
      Path χ book i d R a₂ a S E₂ t₃ ∧ Path χ book (i+d) l (R+d) a a₁ S₁ E t₁ ∧
        S₁ ⊆ E₂ := by
  induction w₁ generalizing d with
  | single => omega
  | @cons i k R j t _ _ _ _ _ _ w u h ih =>
    obtain _|d := d
    · omega
    cases d with
    | zero =>
      have k₀ : k=l := by omega
      subst l
      exact ⟨_,_,_,_,_,rfl,single w,u,h⟩
    | succ d =>
      obtain ⟨a,B,C,v,v',g,a',u',h'⟩ := ih (d:=d+1) (by omega) (by omega)
      rw [show i+1+(d+1)=i+(d+2) by omega,show R+1+(d+1)=R+(d+2) by omega] at u'
      exact ⟨_,_,_,_,_,by rw [g,Nat.add_assoc],cons w a' h,u',h'⟩

end Path

end NR15.Chain

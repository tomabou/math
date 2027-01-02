import NR15.WP.Message

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Source
open Atlas
variable {x₁ x₂ : Head F} {pair : Duo F} {msg : Msg F}
  {p q o : Atlas R V A} {rows : Rows}

def focus (w : Rows) (x : Head F) : Col F :=
  vec (clean (side w (kind x),vec (col x)))

def evaluate (u : Rows × Duo F) : Query F :=
  (u.1,(kind u.2.1,focus u.1 u.2.1),kind u.2.2,focus u.1 u.2.2)

def test (w : Rows) (u : Duo F) := answer (evaluate (w,u))
def charge (w : Rows) (u : Duo F) := max (side w (kind u.1)).1 (side w (kind u.2)).1

structure Valid (R V : Finset ℕ) (γ : ℕ → Bool) (rows : Rows) : Prop where
  seen : Seen (R \ V) γ rows
  safe : ∀ b i, i < (side rows b).1 → (side rows b).2 i ∈ R \ V

structure Leaf (p : Atlas R V A) (γ : ℕ → Bool) (x : Head F) (a : Col F) : Prop where
  root : p.Agrees (name x) a
  live : Present R a
  pure : Only R γ a (kind x)
  small : Starts V a
  stored : ∀ i ∈ R \ V, vec (col x) i = a i

theorem Leaf.later (v : Leaf p γ x₁ a) (w : p.Next q) : Leaf q γ x₁ a :=
  {v with root := v.root.later w}

theorem Leaf.view (v : Leaf p γ x₁ a) (u : Valid R V γ rows) :
    focus rows x₁ = a := by
  have m : Only (R \ V) γ a (kind x₁) :=
    ⟨fun i t => mem_sdiff.mpr ⟨v.pure.1 i t,fun w => t (v.small _ w)⟩,
      fun i w => v.pure.2 _ (mem_sdiff.mp w).1⟩
  exact (fill (b:=fun i => vec (col x₁) ((side rows (kind x₁)).2 i))
    (m.lists u.seen) (fun i le => v.stored _ (u.safe _ i le))).cells


end Source
end NR15.WP

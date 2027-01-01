import FastLDMI.Tier.Contact.Pair

/-! # Recover the complete matrix after all small fan actions -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Contact
open Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


def empty (K : Type) (m : ℕ) : Record K m := Matrix.of fun _ _ => none

def active (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (o : Adapt.Output K k m) :=
  Pass.keep (live t e D F) (note e F o)

def warm (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (o : Adapt.Output K k m) (v : Visible.Inputs K m k) :=
  Pass.up (active t e D F o) k le_rfl (partialRun t e D F o (-v.leaf) k le_rfl
    (core v.grid) (empty K m))

def chronology (t : Policy) (e : V ≃ Fin m) (F : Jobs V K k)
    (o : Adapt.Output K k m) (A : Sq K m) (n : ℕ) (h : n ≤ k) :=
  Pass.up (Pass.keep (tiny t F) (note e F o)) n h (A, empty K m)

def initial (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (v : Visible.Inputs K m k) :=
  -(ideal t r e D F v.grid + v.leaf)

theorem warm_eq (d : Regular t F) (g : Sound z e D o) (c : Visible.Correct z r e D R X v) :
    warm t e D F o v = chronology t e F o (initial t r e D F v) k le_rfl := by
  have h : Sectional.Aligned (z.group e 0) (-v.leaf) := by
    rw [c.leaves,neg_neg]
    exact z.stored_grouped e (Nat.zero_le _)
  have q := (Pass.separate_tiny d e D (g:=note e F o)
    (fun _ _ _ _ _ => g.commute)).up (t:=Pass.keep (tiny t F) (note e F o))
      (by
        intro i x
        by_cases h : tiny t F i <;> by_cases p : Pass.marked e D (F i) <;>
          simp [Pass.keep,live,idle,h,p]) le_rfl
  have u : initial t r e D F v =
      Pass.down (sweep t e D F) k le_rfl (core v.grid) + -v.leaf := by
    rw [initial,neg_add,← before d r e D]; rfl
  rw [warm,g.same d h,chronology,q,u]
  rfl

theorem fst_chronology (t : Policy) (e : V ≃ Fin m) (F : Jobs V K k)
    (o : Adapt.Output K k m) (A : Sq K m) (h : n ≤ k) :
    (chronology t e F o A n h).1 = Pass.up (Pass.keep (tiny t F) (post o)) n h A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let α : Fin k := ⟨n,h⟩
    unfold chronology at *
    rw [Pass.up_step _ α,Pass.up_step _ α]
    by_cases v : tiny t F α
    · rw [keep_true v,keep_true v]
      exact congrArg (post o α) (ih _)
    rw [keep_false v,keep_false v]
    exact ih _

omit [Fintype V] [DecidableEq V] in
theorem up_alt (p : Fin k → Prop) [DecidablePred p] (o : Adapt.Output K k m)
    (a : Alt P) (h : n ≤ k) : Alt (Pass.up (Pass.keep p (post o)) n h P) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Pass.up,Function.comp_apply]
    by_cases v : p ⟨n,h⟩
    · rw [keep_true v]; exact post_alt (ih _) _ _
    rw [keep_false v]; exact ih _

end
end FastLDMI.Tier.Contact

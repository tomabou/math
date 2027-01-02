import NR53.RefillData

/-! No outside record changes a retained entry. These equalities include both counter fields and the complete saved table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill
open Matrix Finset Skew Wedge Front Phys
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

theorem untouched (e : o ≤ m) (f : ∀ a, o ≤ a → a < m → ¬(tag x n).zone a i) :
    x.cell i.val m = x.cell i.val o := by
  induction m, e using Nat.le_induction with
  | base => rfl
  | succ m h g =>
    rw [skipped (f m h (Nat.lt_succ_self _))]
    exact g (fun a b c => f _ b (Nat.lt_succ_of_lt c))

theorem before (e : (tag x n).Fresh o L) (u : i ∈ L) :
    x.cell i.val o = x.seed i.val :=
  untouched (Nat.zero_le _) (fun _ _ h => e _ h _ u)

theorem after (e : (tag x n).Span o m L) (b : o ≤ m) (u : i ∉ L) :
    x.cell i.val m = x.cell i.val o :=
  untouched b (fun _ a d t => u (e.inside _ a d _ t))

structure Live (x : File F) (n o : ℕ) (i : Fin n) (a : Fin n) (c : ℤ) : Prop where
  head : (x.cell i.val o).1 = a.val
  price : x.price n o i = c

theorem Live.pin (e : Live x n o i j l) : x.pin n o i = j := by
  rw [File.pin,dite_eq_left (e.head.trans_lt j.isLt)]
  exact Fin.ext e.head

theorem raised (e : (tag x n).Known o L π p s l j v A₀) (u : i ∈ L)
    (c : x.price n o i = p i) : Live x n (o+1) i j (stretch p j l i) := by
  constructor
  · rw [update e u]
  change (x.cell i.val (o+1)).2.1 = _
  rw [update e u]
  simp only [stretch,c]

theorem filled (e : (tag x n).Known o L π p s l j v A₀) (u : i ∈ L)
    (a : (x.cell i.val o).1 = k.val) :
    x.pile n (o+1) i =
      Pile.add (x.pile n o i) l.toNat k.val (offset j v i) (x.data o) i.val := by
  change (x.cell i.val (o+1)).2.2 = _
  rw [update e u,a]

end NR53.Branched.Refill

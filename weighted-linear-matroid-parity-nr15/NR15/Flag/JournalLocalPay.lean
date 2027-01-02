import NR15.Flag.JournalLocal

/-! The small circuit charges one pass per external probe, independent
of how many ordinary targets are currently carried by the chain. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}
variable {X : Type}
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.RangeCheck Numerical
variable {Q : Query F} {J : Ids}

variable {A : Type} {b : A → Box F} {W : A → ℝ}
    (v : ∀ i, Batch.charge (b i) ≤ W i)
include v

theorem paid_values : Paid F b (values ∘ b) W := by
  have t : Budget W := fun i => (Batch.floor _).trans (v i)
  let g := fun z : Box F × ℕ => Wires.evaluate (Query.plan z.1.1).1 (z.1.2.2 z.2)
  apply Numerical.spread (g:=g) Fixed.var.snd.fst (Fixed.lit 0).empty.empty
    t (U:=fun i => Query.charge (b i).1) (fun i => Query.floor _)
    (fun i => le_trans (le_add_of_nonneg_right zero_le_one) (v i))
  let a := fun z : Box F × ℕ => ((Query.plan z.1.1).1,z.1.2.2 z.2)
  apply ((show Fixed F a by unfold a; circuit).paid _ (fun i => Query.floor _)).seq
    (Wires.paid_evaluate (fun i => Query.floor _) ?_)
  intro i
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)) zero_le_one

theorem paid_pivots : Paid F b (pivots ∘ b) W := by
  apply Stack.pay_spread
    (show Fixed F (fun z : Box F × ℕ => z.1.2.2 z.2 (Query.origin z.1.1)) by circuit)
    Fixed.var.snd.fst (Fixed.lit 0).empty (fun i => (Batch.floor _).trans (v i))
  intro i
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (Query.floor _)).trans
    (le_trans (le_add_of_nonneg_right zero_le_one) (v i))

omit v
theorem paid_respond {a : ι → Box F × Bool} (u : ∀ i, Batch.charge (a i).1 ≤ T i) :
    Paid F a (fun i => respond (a i).1 (a i).2) T := by
  let J := {z : Box F × ℝ // Batch.charge z.1 ≤ z.2}
  let p := fun i : ι => (⟨((a i).1,T i),u i⟩ : J)
  have q : ∀ j : J, Batch.charge j.val.1 ≤ j.val.2 := fun j => j.property
  have y := Paid.input (F:=F) (a:=a) (T:=T)
  have g := y.fst.seq ((Batch.pay_run q).pull p)
  exact ((y.fst.seq ((paid_values q).pull p)).pair (y.fst.seq ((paid_pivots q).pull p))).pair
    ((y.pair g).thenFixed
      (show Fixed F (fun z : (Box F × Bool) × Grid F =>
        if z.1.2 then z.1.1.2.2 else z.2) by circuit) (fun i => (Batch.floor _).trans (u i)))

end NR15.Flag.Journal

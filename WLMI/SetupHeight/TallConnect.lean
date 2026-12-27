import WLMI.SetupHeight.TallInput

noncomputable section
namespace WLMI.TallBits
open History WeightBits Tall Gauss Twin WLMI.BodyHeight
variable {r n b a s : ℕ} (Q : MM.Square) (hn : 0 < n)
  (A B : Tab ℚ r n) (w : Fin n → ℚ)

abbrev profile : Rect ℚ (n+n) n (Rapid.reduction Q (n+n)) :=
  Gauss.fast (a:=2) (d:=1) Q (by decide) (by omega) le_rfl (by omega)

def squareInput : Input ℚ n n :=
  input (summary (profile Q hn) A) (summary (profile Q hn) B) w

def squareBits :=
  inputBits (summary (profile Q hn) A) (summary (profile Q hn) B) w

theorem square_bound (hr : n ≤ r) :
    squareBits Q hn A B w ≤ 24*(inputBits A B w)^3 :=
  summary_size _ hr A B w

theorem reduce_value :
    ((reduceCode Q hn).program.run (input A B w)).1 = squareInput Q hn A B w :=
  ((reduceCode Q hn).spec (input A B w)).1

theorem reduced_input (hr : n ≤ r) :
    let y := ((reduceCode Q hn).program.run (input A B w)).1
    y = input y.1 y.2.1 w ∧ inputBits y.1 y.2.1 w ≤ 24*(inputBits A B w)^3 := by
  dsimp only
  rw [reduce_value]
  exact ⟨rfl,square_bound Q hn A B w hr⟩

abbrev reduction (r : ℕ) := tree (reduceCode (K:=ℚ) (r:=r) Q hn).program

/-- The intermediate value of the erased command is exactly the coded
square input. This identity also accounts for the real weight vector. -/
theorem erased_input :
    out (reduction Q hn r) (inputValue (input A B w)) =
      inputValue (squareInput Q hn A B w) := by
  have hc : Twin.Program (base (@Eq ℚ)) (inputLink ℚ r n) (inputLink ℚ n n)
      (reduceCode Q hn).program (reduceCode Q hn).program :=
    Twin.Proofs.WLMI.Tall.reduceCode (base (@Eq ℚ)) Q hn
  have hi := congrArg Prod.fst (hc.erased (input A B w))
  rw [input_repr] at hi
  change _ = (inputLink ℚ n n).repr ((reduceCode Q hn).program.run (input A B w)).1 at hi
  rw [input_repr,reduce_value] at hi
  unfold out
  rw [erase_observe]
  exact hi

theorem output_free (r n : ℕ) :
    Atoms (fun a => ∀ x, charge a x = 0) (tree (outputsCode (K:=ℚ) (n:=n) r).program) := by
  repeat' first | exact fun _ => rfl | constructor

end WLMI.TallBits
end

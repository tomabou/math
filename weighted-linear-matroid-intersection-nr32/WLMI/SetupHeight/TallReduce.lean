import WLMI.SetupHeight.TallSteps

/-! # The entire tall reduction, assuming local bounds for elimination and multiplication -/
noncomputable section
namespace WLMI.TallBits
open History WeightBits Twin WLMI.BodyHeight Height PivotBits Tall Gauss
variable {r n k s b : ℕ} (Q : MM.Square) (hn : 0 < n)

theorem inv_table {X : Tab ℚ (n+n) n} (hs : n ≤ s)
    (hx : Table rational (Matrix.of X) (23*s^2)) :
    Table rational ((profile Q hn).inv (Matrix.of X)) (248*s^3) := by
  have hm := Nat.le_self_pow (by decide : 2 ≠ 0) s
  have he : PivotBits.budget rational (4*(n+n)) (23*s^2) ≤ 248*s^3 := by
    change 4*(n+n)*(23*s^2 + 0 + 4*(n+n)) ≤ _
    calc
      _ ≤ (8*s)*(31*s^2) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  obtain ⟨d,hd,hb,hy⟩ := PivotBits.eliminate_bound
    (scheme (K:=ℚ) (a:=2) (d:=1) Q (by decide) (2*(n+n))) (by omega) le_rfl (by omega) hx
  exact ⟨d,hd,rational.mono he hb,fun i j => rational.mono he (hy i j)⟩

structure Sites (s k : ℕ) : Prop where
  elim : ∀ X : Tab ℚ (n+n) n, Table rational (Matrix.of X) (23*s^2) →
    charged k (tree (profile Q hn).code.program) (encoded X)
  mul : ∀ (Y : Tab ℚ n (n+n)) (X : Tab ℚ (n+n) n),
    Table rational (Matrix.of Y) (248*s^3) → Table rational (Matrix.of X) (23*s^2) →
    charged k (tree (mult Q hn).program) (.prod (encoded Y) (encoded X))

theorem inv_value (X : Tab ℚ (n+n) n) :
    out (tree (profile Q hn).code.program) (encoded X) =
      encoded ((profile Q hn).inv (Matrix.of X)) :=
  build_out (I:=matLink (n+n) n) (J:=matLink n (n+n)) (profile Q hn).code
    (Twin.Proofs.WLMI.Gauss.fast eqQ (r:=n+n) (n:=n) (a:=2) (d:=1) Q (by decide) (by omega) le_rfl
      (by omega)).choose X

variable {Q hn}

theorem Sites.squeeze (h : Sites Q hn s k) (hs : n ≤ s)
    {X : Tab ℚ (n+n) n} (hx : Table rational (Matrix.of X) (23*s^2)) :
    charged k (tree (squeezeCode (profile Q hn) (mult Q hn)).program) (encoded X) := by
  refine charged.seq (charged.pair (h.elim X hx) (charged.of_free ?_)) ?_
  · exact fun _ => rfl
  · erw [out_pair,inv_value]
    exact h.mul _ _ (inv_table Q hn hs hx) hx

theorem Sites.summary (h : Sites Q hn s k) (hk : n ≤ 2^k) (hs : r+n+1 ≤ s)
    {A : Tab ℚ r n} (ha : Table rational (Matrix.of A) b) (hb : b ≤ s) :
    charged k (tree (summaryCode (r:=r) (profile Q hn) (mult Q hn)).program)
      (encoded A) := by
  let I : V → Prop := fun y => ∃ xs : List (Fin (blocks r n)),
    y = encoded (xs.foldr (appendRows (profile Q hn) A) 0)
  let z := tree (zeroCode (K:=ℚ) (m:=n) (n:=n) (X:=Tab ℚ r n)).program
  change charged k (.fold (blocks r n) z (advance Q hn r)) _
  refine charged.fold I (charged.of_free ?_) ⟨[],zero_value A⟩ ?_
  · exact fun _ => rfl
  rintro i _ ⟨xs,rfl⟩
  refine ⟨?_,i::xs,advance_value Q hn A _ i⟩
  change charged k (.seq (combineRows r n)
    (tree (squeezeCode (profile Q hn) (mult Q hn)).program)) _
  apply (combine_small _ hk).seq
  rw [combine_value]
  exact h.squeeze (by omega) (combined_height Q hn ha hs hb xs i)

/-- All operations of the actual preprocessing code, on both matrices.
The only remaining hypotheses concern two reusable matrix subroutines. -/
theorem reduce_charged (Q : MM.Square) (hn : 0 < n)
    (A B : Tab ℚ r n) (w : Fin n → ℚ) (hk : n ≤ 2^k)
    (h : Sites Q hn (inputBits A B w) k) :
    charged k (reduction Q hn r) (inputValue (input A B w)) := by
  obtain ⟨hA,hB⟩ := inputTables (Matrix.of A) (Matrix.of B)
  have hs : r+n+1 ≤ inputBits A B w := by unfold inputBits; omega
  have hb : matrixBits A B ≤ inputBits A B w := by unfold inputBits; omega
  rw [← input_repr]
  refine charged.pair (charged.seq (charge_fst _) (h.summary hk hs hA hb))
    (charged.pair (charged.seq (charged.of_free ?_) (h.summary hk hs hB hb))
      (charged.of_free ?_))
  all_goals repeat' first | exact fun _ => rfl | constructor

end WLMI.TallBits
end

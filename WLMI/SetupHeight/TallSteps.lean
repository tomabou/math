import WLMI.SetupHeight.TallOperations
import WLMI.PivotBits.Affine

noncomputable section
namespace WLMI.TallBits
open History Twin WLMI.BodyHeight Height PivotBits Tall Gauss
variable {r n k s b : ℕ} (Q : MM.Square) (hn : 0 < n)

abbrev mult : MM.Product ℚ n n (n+n) (sqPrice Q n) :=
  MM.square Q (by omega) (by omega) (by omega) le_rfl

abbrev combineRows (r n : ℕ) : Twin.Tree :=
  .seq (.pair (.seq (.atom .snd) (.atom .snd))
    (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst)))
      (tree (pieceCode (K:=ℚ) (r:=r) (n:=n)).program)))
    (tree (Half.concatenate (K:=ℚ) (m:=n) (n:=n) (Y:=Fin n → ℚ)).program)

theorem combine_small (x : V) (hk : n ≤ 2^k) :
    charged k (combineRows r n) x := by
  refine charged.seq (charged.pair (charged.of_free ?_)
    (charged.seq (charged.of_free ?_) (charged_piece r n hk _))) (charged.of_free ?_)
  all_goals repeat' first | exact fun _ => rfl | constructor

theorem combine_value (A : Tab ℚ r n) (P : Tab ℚ n n) (i : Fin (blocks r n)) :
    out (combineRows r n) (.prod (encoded A) (.prod (.nat i.val) (encoded P))) =
      encoded (Half.join P (piece A i)) := by
  have hp : out (tree (pieceCode (K:=ℚ) (r:=r) (n:=n)).program)
      (.prod (encoded A) (.nat i.val)) = encoded (piece A i) :=
    build_out pieceCode (Twin.Proofs.WLMI.Tall.pieceCode eqQ) (A,i)
  rw [combineRows,out_seq,out_pair,out_seq,out_seq,out_pair,out_atom,out_seq,
    out_atom,out_atom,out_atom]
  simp only [Instruction.apply,Value.fst,Value.snd,hp]
  exact build_out Half.concatenate
    (Twin.Proofs.WLMI.Half.concatenate eqQ (vec (Fin n) eqQ)) (P,piece A i)

theorem piece_height {A : Tab ℚ r n} (ha : Table rational (Matrix.of A) b)
    (i : Fin (blocks r n)) : Table rational (Matrix.of (piece A i)) b := by
  obtain ⟨d,hd,hb,h⟩ := ha
  refine ⟨d,hd,hb,fun j t => ?_⟩
  rw [Matrix.of_apply,piece]
  cases MM.inside r _ with
  | none => change rational.short b (d*0); rw [mul_zero]; exact rational.zero _
  | some u => exact h u t

theorem combined_height {A : Tab ℚ r n} (ha : Table rational (Matrix.of A) b)
    (hs : r+n+1 ≤ s) (hb : b ≤ s) (xs : List (Fin (blocks r n))) (i : Fin (blocks r n)) :
    Table rational (Matrix.of
      (Half.join (xs.foldr (appendRows (profile Q hn) A) 0) (piece A i))) (23*s^2) := by
  have ht := ((joint_cells _).mpr (prefix_height (profile Q hn) ha hs hb xs)).both
    ((joint_cells _).mpr (piece_height ha i))
  apply (joint_cells _).mp
  apply (ht.mono (a:=23*s^2) _).sub
  · rintro _ ⟨j,t,rfl⟩
    rcases finSumFinEquiv.surjective j with ⟨j|j,rfl⟩
    · exact Or.inl ⟨j,t,by simp only [Matrix.of_apply,Half.join,Equiv.symm_apply_apply,Sum.elim_inl]⟩
    · exact Or.inr ⟨j,t,by simp only [Matrix.of_apply,Half.join,Equiv.symm_apply_apply,Sum.elim_inr]⟩
  · change 22*s^2 + b + 0 ≤ 23*s^2
    have := Nat.le_self_pow (by decide : 2 ≠ 0) s
    omega

abbrev advance (r : ℕ) := tree
  (stepCode (r:=r) (profile Q hn) (mult Q hn)).program

theorem advance_value (A : Tab ℚ r n) (P : Tab ℚ n n) (i : Fin (blocks r n)) :
    out (advance Q hn r) (.prod (encoded A) (.prod (.nat i.val) (encoded P))) =
      encoded (appendRows (profile Q hn) A i P) := by
  exact build_out (stepCode (profile Q hn) (mult Q hn))
    (Twin.Proofs.WLMI.Tall.stepCode eqQ _ _
      (Twin.Proofs.WLMI.Gauss.fast eqQ (a:=2) (d:=1) Q (by decide) (by omega) le_rfl
        (by omega)) _ _
      (Twin.Proofs.WLMI.MM.square eqQ Q (by omega) (by omega) (by omega) le_rfl)) (A,i,P)

theorem zero_value (A : Tab ℚ r n) :
    out (tree (zeroCode (K:=ℚ) (m:=n) (n:=n) (X:=Tab ℚ r n)).program) (encoded A) =
      encoded (0 : Tab ℚ n n) :=
  build_out zeroCode (Twin.Proofs.WLMI.Gauss.zeroCode eqQ (matLink r n)) A

end WLMI.TallBits
end

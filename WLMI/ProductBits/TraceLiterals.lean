import WLMI.PivotBits.TraceCertain
import WLMI.ProductBits.Products

/-!
# The nonlinear charge of a coefficient lookup

No arithmetic in the literal builder or the lookup itself has a
nonzero charge. The returned field value is bounded on every runtime
handle, including a malformed address, by the full absolute weight.
-/
noncomputable section
namespace WLMI.ProductBits.Ordinary
open WLMI.History WLMI.Model WLMI.Twin WLMI.Height WLMI.BodyHeight
open WLMI.PivotBits.TraceCheck
variable {X : Type} {a b d B C : ℕ} {p q t : Twin.Tree}

def Constant (B : ℕ) (p : Twin.Tree) :=
  plain p = true ∧ ∀ x : V, Fixed.Literal B (out p x).scalar

theorem Constant.zero : Constant B (.atom .kzero) := by
  refine ⟨rfl,fun x => ⟨0,by simp,?_⟩⟩
  rw [Int.cast_zero]
  rfl

theorem Constant.one : Constant 1 (.atom .kone) := by
  refine ⟨rfl,fun x => ⟨1,by simp,?_⟩⟩
  rw [Int.cast_one]
  rfl

theorem Constant.add (hp : Constant B p) (hq : Constant C q) :
    Constant (B+C) (.seq (.pair p q) (.atom .kadd)) := by
  refine ⟨cat (fork hp.1 hq.1) rfl,?_⟩
  intro x
  obtain ⟨z,hz,he⟩ := hp.2 x
  obtain ⟨v,hv,hg⟩ := hq.2 x
  refine ⟨z+v,(Int.natAbs_add_le ..).trans (Nat.add_le_add hz hv),?_⟩
  rw [out_seq,out_pair,out_atom,Int.cast_add,←he,←hg]
  rfl

theorem Constant.neg (hp : Constant B p) :
    Constant B (.seq (.pair (.atom .kzero) p) (.atom .ksub)) := by
  refine ⟨cat (fork rfl hp.1) rfl,?_⟩
  intro x
  obtain ⟨z,hz,he⟩ := hp.2 x
  refine ⟨-z,by rwa [Int.natAbs_neg],?_⟩
  rw [out_seq,out_pair,out_atom,out_atom,Int.cast_neg,←he,←zero_sub]
  rfl

theorem Constant.select (ht : plain t = true) (hp : Constant B p) (hq : Constant B q) :
    Constant B (.branch t p q) := by
  constructor
  · rw [plain,ht,hp.1,hq.1]; rfl
  intro x
  rw [out_branch]
  split
  · exact hp.2 x
  · exact hq.2 x

theorem Constant.small (hp : Constant B p) (x : V) : Small B (out p x) :=
  magnitude_le.mpr ((Fixed.pool rational B).reduced (hp.2 x))

private theorem at_zero {f : ℕ → Type 1} (x : f 0) (u : ∀ n, f n → f n.succ) :
    @Nat.rec f x u 0 = x := rfl

theorem natural (n : ℕ) :
    Constant n (tree (MM.natLit (X:=X) (K:=ℚ) n).program) := by
  induction n with
  | zero =>
    simp only [MM.natLit,Nat.recAux,at_zero]
    rw [cast_program]
    · exact Constant.zero
    · funext x; simp
  | succ n ih => exact ih.add Constant.one

theorem integer (z : ℤ) :
    Constant z.natAbs (tree (MM.intLit (X:=X) (K:=ℚ) z).program) := by
  cases z with
  | ofNat n => exact natural (X:=X) n
  | negSucc n => exact (natural (X:=X) (n+1)).neg

theorem literal (i : MM.Address a b d) (z : ℤ) :
    Constant z.natAbs (tree (MM.literal (K:=ℚ) i z).program) := by
  apply Constant.select
  · rfl
  · apply Constant.select
    · rfl
    · apply Constant.select
      · rfl
      · exact integer z
      · exact Constant.zero
    · exact Constant.zero
  · exact Constant.zero

theorem list (P : MM.Coeff a b d) (l : List (MM.Address a b d)) :
    Constant (l.map (fun i => (P i.1 i.2).natAbs)).sum
      (tree (MM.lookupList (K:=ℚ) P l).program) := by
  induction l with
  | nil => exact Constant.zero
  | cons z l ih =>
    rw [List.map_cons,List.sum_cons]
    exact (literal z (P z.1 z.2)).add ih

theorem lookup (P : MM.Coeff a b d) :
    Constant (Fixed.weight P) (tree (MM.coeffCode (K:=ℚ) P).program) := by
  have h := list P Finset.univ.toList
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at h
  exact h

end WLMI.ProductBits.Ordinary

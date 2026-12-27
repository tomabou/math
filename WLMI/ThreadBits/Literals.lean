import WLMI.SetupHeight.ThreadMachine

/-! # Threaded fixed integer coefficients, including malformed addresses -/
noncomputable section
namespace WLMI.ThreadBits.Product
open WLMI.History WLMI.Model WLMI.Twin WLMI.Height WLMI.ProductBits
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K]
variable {X : Type} {a b d B L : ℕ} {p q t : Twin.Tree}

def Constant (C : Machine K) (B : ℕ) (p : Twin.Tree) :=
  plain p = true ∧ ∀ x : V, ∃ z : ℤ, z.natAbs ≤ B ∧ C.out p x = C.code (z:K)

variable {C : Machine K}

theorem Constant.zero : Constant C B (.atom .kzero) := by
  refine ⟨rfl,fun x => ⟨0,by simp,?_⟩⟩
  rw [Int.cast_zero]
  exact C.zero x

theorem Constant.one : Constant C 1 (.atom .kone) := by
  refine ⟨rfl,fun x => ⟨1,by simp,?_⟩⟩
  rw [Int.cast_one]
  exact C.one x

theorem Constant.add (hp : Constant C B p) (hq : Constant C L q) :
    Constant C (B+L) (.seq (.pair p q) (.atom .kadd)) := by
  refine ⟨cat (fork hp.1 hq.1) rfl,?_⟩
  intro x
  obtain ⟨z,hz,he⟩ := hp.2 x
  obtain ⟨v,hv,hg⟩ := hq.2 x
  refine ⟨z+v,(Int.natAbs_add_le ..).trans (Nat.add_le_add hz hv),?_⟩
  rw [C.out_seq,C.out_pair,Int.cast_add,he,hg]
  exact C.add _ _

theorem Constant.neg (hp : Constant C B p) :
    Constant C B (.seq (.pair (.atom .kzero) p) (.atom .ksub)) := by
  refine ⟨cat (fork rfl hp.1) rfl,?_⟩
  intro x
  obtain ⟨z,hz,he⟩ := hp.2 x
  refine ⟨-z,by rwa [Int.natAbs_neg],?_⟩
  rw [C.out_seq,C.out_pair,C.zero,Int.cast_neg,he,←zero_sub]
  exact C.sub _ _

theorem Constant.select (ht : plain t = true) (hp : Constant C B p) (hq : Constant C B q) :
    Constant C B (.branch t p q) := by
  constructor
  · rw [plain,ht,hp.1,hq.1]; rfl
  intro x
  rw [C.out_branch]
  split
  · exact hp.2 x
  · exact hq.2 x

theorem Constant.small (hp : Constant C B p) (x : V) : C.small B (C.out p x) := by
  obtain ⟨z,hz,he⟩ := hp.2 x
  rw [he]
  exact C.literal ⟨z,hz,rfl⟩

private theorem cast_program {X Y : Type} {f g : X → Y} {a : ℕ} (h : Build K f a = Build K g a)
    (p : Build K g a) (he : f = g) :
    tree (h.mpr p).program = tree p.program := by
  subst f
  rfl

variable (C)
private theorem at_zero {f : ℕ → Type 1} (x : f 0) (u : ∀ n, f n → f n.succ) :
    @Nat.rec f x u 0 = x := rfl

theorem natural (n : ℕ) :
    Constant C n (tree (MM.natLit (X:=X) (K:=K) n).program) := by
  induction n with
  | zero =>
    simp only [MM.natLit,Nat.recAux,at_zero]
    rw [cast_program]
    · exact Constant.zero
    · funext x; simp
  | succ n ih => exact ih.add Constant.one

theorem integer (z : ℤ) :
    Constant C z.natAbs (tree (MM.intLit (X:=X) (K:=K) z).program) := by
  cases z with
  | ofNat n => exact natural (X:=X) C n
  | negSucc n => exact (natural (X:=X) C (n+1)).neg

theorem literal (i : MM.Address a b d) (z : ℤ) :
    Constant C z.natAbs (tree (MM.literal (K:=K) i z).program) := by
  apply Constant.select
  · rfl
  · apply Constant.select
    · rfl
    · apply Constant.select
      · rfl
      · exact integer C z
      · exact Constant.zero
    · exact Constant.zero
  · exact Constant.zero

theorem list (P : MM.Coeff a b d) (l : List (MM.Address a b d)) :
    Constant C (l.map (fun i => (P i.1 i.2).natAbs)).sum
      (tree (MM.lookupList (K:=K) P l).program) := by
  induction l with
  | nil => exact Constant.zero
  | cons z l ih =>
    rw [List.map_cons,List.sum_cons]
    exact (literal C z (P z.1 z.2)).add ih

theorem lookup (P : MM.Coeff a b d) :
    Constant C (Fixed.weight P) (tree (MM.coeffCode (K:=K) P).program) := by
  have h := list C P Finset.univ.toList
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at h
  exact h

end WLMI.ThreadBits.Product

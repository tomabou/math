import WLMI.ThreadBits.Join

/-!
# Unrolling a recursive product at the level of erased syntax

Products at different matrix sizes have different types. Transporting
shapes or the time allowance leaves their syntax unchanged.
-/
noncomputable section
namespace WLMI.ThreadBits.Product
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K]
variable {a b c d G m n k t v r l s : ℕ}

private theorem transport
    (e : MM.Product K m n k t = MM.Product K r v l s)
    (p : MM.Product K r v l s)
    (hm : m = r) (hn : n = v) (hk : k = l) (ht : t = s) :
    tree (e.mpr p).program = tree p.program := by
  subst m n k t
  rfl

private theorem at_zero {f : ℕ → Type 1} (x : f 0) (u : ∀ n, f n → f n.succ) :
    @Nat.rec f x u 0 = x := rfl

theorem at_leaf (F : MM.Formula a b c d) (g : MM.Growth a b c d G) :
    tree (MM.powers (K:=K) F g 0).program =
      tree (MM.elementary (K:=K) (m:=1) (n:=1) (k:=1)).program := by
  simp only [MM.powers,Nat.recAux,at_zero]
  repeat' first | rfl | rw [transport] | simp only [mul_one]

theorem at_step (F : MM.Formula a b c d) (g : MM.Growth a b c d G) (h : ℕ) :
    tree (MM.powers (K:=K) F g (h+1)).program =
      tree (MM.joinProduct F (MM.powers (K:=K) F g h)).program := by
  simp only [MM.powers,Nat.recAux]
  repeat' first | rfl | rw [transport] | exact pow_succ' _ _ | rw [pow_succ']

end WLMI.ThreadBits.Product

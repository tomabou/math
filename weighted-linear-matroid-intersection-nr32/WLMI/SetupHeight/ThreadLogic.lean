import WLMI.SetupHeight.ThreadProbes

/-! # The threaded evaluation at arbitrary erased handles -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.BodyHeight WLMI.PivotBits.TraceCheck
open Twin (Instruction)
variable {k t U n : ℕ} {x y z : V} {a b c : Twin.Tree} {g : Instruction → Twin.Tree}

def safe (g : Instruction → Twin.Tree) (U : ℕ) (z : V) (k : ℕ) (a : Twin.Tree) (x : V) :=
  OK k (compile g U a) (.prod z x)

def value (g : Instruction → Twin.Tree) (U : ℕ) (z : V) (a : Twin.Tree) (x : V) :=
  out (compile g U a) (.prod z x)

theorem safe_linear (hg : ∀ o, light o = true → plain (g o) = true)
    (ha : plain a = true) : safe g U z k a x := free (compile_plain hg U ha)

theorem safe_atom {o : Instruction} (h : OK k (g o) (.prod z x)) :
    safe g U z k (.atom o) x := uniform_ok h _ _

theorem value_atom (o : Instruction) : value g U z (.atom o) x = out (g o) (.prod z x) :=
  uniform_out _ _ _ _

theorem safe_seq (ha : safe g U z k a x) (hb : safe g U z k b (value g U z a x)) :
    safe g U z k (.seq a b) x := by
  apply seq (pair (free rfl) ha)
  rw [out_pair,out_atom]
  exact hb

theorem value_seq (g : Instruction → Twin.Tree) (U : ℕ) (z : V) (a b : Twin.Tree) (x : V) :
    value g U z (.seq a b) x = value g U z b (value g U z a x) := by
  rw [value,compile,out_seq,out_pair,out_atom]
  rfl

theorem safe_pair (ha : safe g U z k a x) (hb : safe g U z k b x) :
    safe g U z k (.pair a b) x :=
  delay_ok (pair (delay_ok ha 2) (delay_ok hb 2)) _

theorem value_pair (g : Instruction → Twin.Tree) (U : ℕ) (z : V) (a b : Twin.Tree) (x : V) :
    value g U z (.pair a b) x = .prod (value g U z a x) (value g U z b x) := by
  simp only [value,compile,delay_out,out_pair,wrap]

theorem safe_branch (ha : safe g U z k a x) (hb : safe g U z k b x) (hc : safe g U z k c x) :
    safe g U z k (.branch a b c) x :=
  delay_ok (branch (delay_ok ha 2) (delay_ok hb 2) (delay_ok hc 2)) _

theorem value_branch (g : Instruction → Twin.Tree) (U : ℕ) (z : V) (a b c : Twin.Tree) (x : V) :
    value g U z (.branch a b c) x =
      if (value g U z a x).flag then value g U z b x else value g U z c x := by
  simp only [value,compile,delay_out,out_branch,wrap]
  rfl

theorem feed_ok (ha : safe g U z k a (.prod x y)) :
    OK k (feed (compile g U a) U) (.prod (.prod z x) y) := by
  apply delay_ok
  apply seq (free rfl)
  rw [shuffle,out_pair,out_pair,out_seq,out_seq,out_atom,out_atom,out_atom,out_atom]
  exact delay_ok ha 2

theorem safe_table (ha : ∀ i : Fin n, safe g U z k a (.prod x (.nat i.val))) :
    safe g U z k (.table n a) x :=
  delay_ok (table fun i => feed_ok (ha i)) _

theorem safe_fold (ha : safe g U z k a x)
    (hb : ∀ i : Fin n, ∀ y, safe g U z k b (.prod x (.prod (.nat i.val) y))) :
    safe g U z k (.fold n a b) x :=
  delay_ok (fold_all (delay_ok ha 2) fun i y => feed_ok (hb i y)) _

end WLMI.ThreadBits
end

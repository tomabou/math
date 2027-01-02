import NR15.Panel.Cost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
namespace Panel
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}


def reserve (J : ListId) (a : ℕ → Mem F) : ℕ → Grid F
  | 0 => fun _ => zeroRow F
  | k+1 => store (reserve J a k) (J.2 k) (a (J.2 k))

theorem recover (e : Entries P J) (a : ℕ → Mem F) (h : i ∈ P) :
    reserve J a J.1 i = a i := by
  obtain ⟨k,l,u⟩ := (e.mem _).mp h
  have v (n : ℕ) (w₁ : k < n) (g : n ≤ J.1) : reserve J a n i = a i := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [reserve]
      rcases (Nat.le_of_lt_succ w₁).eq_or_lt with r|r
      · subst n;rw [u,store_same]
      rw [store_other _ _ (u ▸ (e.order _ _ r g).ne)]
      exact ih r (Nat.le_of_succ_le g)
  exact v _ l le_rfl

theorem table {n b : X → ℕ} {g : X × ℕ → Y₀} {z : X → Y₀}
    (x : Fixed F n) (a : Fixed F z)
    (y : Quick F (fun w : X × ℕ => b w.1) g) :
    Quick F (fun w => n w * (b w + 1))
      (fun w => tab (z w) (n w) (fun i => g (w,i))) := by
  refine Quick.loop (n:=n) (d:=b) (s:=fun w k => tab (z w) k (fun i => g (w,i)))
    (r:=fun v => store v.2 v.1.2 (g v.1)) x (Quick.fixed _ ?_) ?_ ?_ (fun _ => le_rfl)
  · exact a.empty
  · have u := Quick.fixed (F:=F) (fun v : (X × ℕ) × Mem Y₀ => b v.1.1) Fixed.var
    exact (u.pair (u.first.after y (fun _ => le_rfl))).thenFixed
      (g:=fun w => store w.1.2 w.1.1.2 w.2) (by circuit)
  intro w k _;exact tab_succ ..

theorem scatter {J : X → ListId} {b : X → ℕ} {a : X × ℕ → Mem F}
    (l : Fixed F J) (g : Quick F (fun v : X × ℕ => b v.1) a) :
    Quick F (fun x => (J x).1 * (b x+1))
      (fun x => reserve (J x) (fun i => a (x,i)) (J x).1) := by
  refine Quick.loop (n:=fun x => (J x).1) (d:=b) (s:=fun w => reserve (J w) (fun i => a (w,i)))
    (r:=fun v => store v.2 ((J v.1.1).2 v.1.2) (a (v.1.1,(J v.1.1).2 v.1.2))) l.fst
    (Quick.fixed _ ?_) ?_ (fun _ _ _ => rfl) (fun _ => le_rfl)
  · simp only [reserve];circuit
  have z := Fixed.var (F:=F) (X:=(X × ℕ) × Grid F)
  have y := z.fst.fst.pair (((z.fst.fst.seq l).snd).get z.fst.snd)
  let u := fun v : (X × ℕ) × Grid F => b v.1.1
  have q := Quick.fixed u y
  have r := q.after g (fun _ => le_rfl)
  exact (((Quick.fixed u z).second.pair q.second).pair r).thenFixed
      (g:=fun w => store w.1.1 w.1.2 w.2) (by circuit)

end Panel
end NR15.Gate

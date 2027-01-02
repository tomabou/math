import NR15.Flag.JournalRun

/-! Composition with the exceptional procedure at each actual call.
The billed input at that call is the partial log and current physical
grid, together with the static data, direction and stage index. -/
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

variable {a : ι → Start F X} {f : Program F X}
    {N R C : ι → ℕ} {M : ι → ℕ → ℕ} {U : ι → ℕ → ℝ}

def allowanceAt (δ : ℝ) (a : Start F X) (n r c : ℕ) (mass : ℕ → ℕ) (T : ℕ → ℝ) (q : ℕ) :=
  T q + hour δ a.2.1 n r c mass a.1.2 q
def allowanceAll (δ : ℝ) (a : Start F X) (n r c : ℕ) (mass : ℕ → ℕ) (T : ℕ → ℝ) :=
  (∑ q ∈ range (depth a.2.1), T q) + total δ a.2.1 n r c mass

theorem paid_next (d : 0 < δ) (u : ∀ i, Permit (a i).2.1 (N i) (R i) (C i) (M i))
    {q : ι → ℕ} (t : Budget T)
    (p : Paid F (fun i => ask f (a i) (q i)) (fun i => f (ask f (a i) (q i))) T) :
    Paid F (fun i => ask f (a i) (q i)) (fun i => loop f (a i) (q i+1))
      (fun i => T i + hour δ (a i).2.1 (N i) (R i) (C i) (M i) (a i).1.2 (q i)) := by
  let b := fun i => ask f (a i) (q i)
  let y := fun i => nextTurn f (a i) (q i)
  have h : Paid F b y T := (Paid.input.pair p).thenFixed
    (show Fixed F (fun z : Local F X × Reply F => command z.1 z.2) by circuit) t
  let W := fun i => hour δ (a i).2.1 (N i) (R i) (C i) (M i) (a i).1.2 (q i)
  have s : Budget W := fun i => hour_one
  have g := h.mono (fun i => le_add_of_nonneg_right (s.nonneg i))
  have w := paid_turn (a:=y) d (fun i => permit (u i) f (q i))
  exact g.fst.fst.pair (g.seq (w.mono (fun i => (same_hour f (a i) (q i)).le.trans
    (le_add_of_nonneg_left (t.nonneg i)))))

theorem paid_run (d : 0 < δ) (u : ∀ i, Permit (a i).2.1 (N i) (R i) (C i) (M i))
    (h : ∀ i q, q < depth (a i).2.1 → 1 ≤ U i q)
    (p : Paid F (fun j : Tick (fun i => depth (a i).2.1) => ask f (a j.1) j.2.val)
      (fun j => f (ask f (a j.1) j.2.val)) (fun j => U j.1 j.2.val)) :
    Paid F a (run f ∘ a)
      (fun i => allowanceAll δ (a i) (N i) (R i) (C i) (M i) (U i)) := by
  let n := fun i => depth (a i).2.1
  let W := fun i => allowanceAt δ (a i) (N i) (R i) (C i) (M i) (U i)
  let T := fun i => allowanceAll δ (a i) (N i) (R i) (C i) (M i) (U i)
  have t : Budget T := fun i => total_one.trans
    (le_add_of_nonneg_left (sum_nonneg fun q v => zero_le_one.trans (h i q (mem_range.mp v))))
  have w (i q) (e : q < n i) : 1 ≤ W i q :=
    (h i q e).trans (le_add_of_nonneg_right (zero_le_one.trans hour_one))
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  refine Paid.amortized (n:=n) (s:=fun i => loop f (a i)) (U:=W) t w 1 ?_
    x.snd.fst.fst.fst.fst x.snd ?_
  · intro i
    unfold W allowanceAt
    rw [sum_add_distrib,Nat.cast_one,one_mul]
    exact add_le_add le_rfl (paid_hours (u i))
  let z := fun j : Tick n => ((a j.1,j.2.val),loop f (a j.1) j.2.val)
  have m := Paid.input (F:=F) (a:=z) (T:=fun j => W j.1 j.2.val)
  exact ((m.fst.fst.fst.pair m.fst.snd).pair m.snd).seq
    (paid_next (a:=fun j : Tick n => a j.1) d (fun j => u j.1) (q:=fun j => j.2.val)
      (fun j => h _ _ j.2.isLt) p)

end NR15.Flag.Journal

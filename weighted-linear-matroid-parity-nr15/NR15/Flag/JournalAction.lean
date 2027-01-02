import NR15.Flag.JournalBound

/-! Each dyadic block acts by adding or subtracting the summed
increments. Inactive targets are left alone. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical

abbrev Action (F : Type) := Page F × Bool × Grid F

def request (a : Action F) : Replay.Data F :=
  ((input a.1,exponent a.1.1),a.2)
def wanted (z : Page F) := decide (0 < (targets z).1) && decide (0 < (probes z.1).1)
def perform (a : Action F) :=
  if wanted a.1 then Replay.shift (request a) else a.2.2
def signed (b : Bool) (v : F) := if b then -v else v
def effect (x : Book F) (b : Bool) (w k i j : ℕ) :=
  if kept x i w k then signed b (∑ t ∈ range w, step x (w*k+t) i j) else 0

variable {x : Book F} (u : Census x)
    {e : Bool} {G : Grid F} {z : Page F}

include u
theorem outside (d : ¬kept x i w k) (j : ℕ) :
    perform ((x,w,k),e,G) j i = G j i := by
  rw [perform]
  split
  · apply Replay.Change.outside (x:=Replay.change (request ((x,w,k),e,G))) u.pro
    intro a b t
    exact d (t.symm ▸ listed (z:=(x,w,k)) b)
  rfl

theorem untouched (d : ∀ l < (probes x).1, j ≠ (probes x).2 l) :
    perform ((x,w,k),e,G) j = G j := by
  rw [perform]
  split
  · exact Replay.Change.untouched (x:=Replay.change (request ((x,w,k),e,G))) d
  rfl

theorem changed (p : 0 < w) (g : w*k+w ≤ depth x)
    (d : kept x i w k) (q : j < (probes x).1)
    (v : Replay.Valid (input (x,w,k)) n c l) :
    perform ((x,w,k),e,G) ((probes x).2 j) i =
      G ((probes x).2 j) i + effect x e w k i ((probes x).2 j) := by
  obtain ⟨a,b,rfl⟩ := locate u p d
  have y : wanted (x,w,k) := Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (Nat.zero_lt_of_lt b),decide_eq_true (Nat.zero_lt_of_lt q)⟩
  rw [perform,ite_eq_left y,effect,ite_eq_left d]
  have f := Replay.cell_result (x:=request ((x,w,k),e,G)) v b q
    (single u (show w*k < depth x by omega) rfl) u.pro
  have t :
      (∑ t ∈ range w, Replay.delta (input (x,w,k)) (exponent x) a j t) =
        ∑ t ∈ range w, step x (w*k+t) ((targets (x,w,k)).2 a) ((probes x).2 j) :=
    sum_congr rfl (fun _ u => change (mem_range.mp u))
  refine f.trans ?_
  change (if e then G _ _ - ∑ t ∈ range w, Replay.delta (input (x,w,k)) (exponent x) a j t
    else G _ _ + ∑ t ∈ range w, Replay.delta (input (x,w,k)) (exponent x) a j t) = _
  rw [t,signed]
  split <;> simp [sub_eq_add_neg] <;> rfl

theorem acted (p : 0 < w) (g : w*k+w ≤ depth x)
    (q : j < (probes x).1)
    (v : wanted (x,w,k) → Replay.Valid (input (x,w,k)) n c l) :
    perform ((x,w,k),e,G) ((probes x).2 j) i =
      G ((probes x).2 j) i + effect x e w k i ((probes x).2 j) := by
  by_cases d : kept x i w k
  · obtain ⟨a,b,_⟩ := locate u p d
    exact changed u p g d q (v (Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (Nat.zero_lt_of_lt b),decide_eq_true (Nat.zero_lt_of_lt q)⟩))
  rw [outside u d,effect,ite_eq_right d,add_zero]

end NR15.Flag.Journal

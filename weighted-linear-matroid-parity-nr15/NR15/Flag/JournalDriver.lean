import NR15.Flag.JournalReady

/-! A numerical driver. The stage-specific code receives its data,
the physical grid, and the log filled so far. It produces a small
response table together with the exceptional writes. -/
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
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}
variable {X : Type}

abbrev State (F : Type) := Book F × Grid F
abbrev Start (F X : Type) := (X × Bool) × State F
abbrev Local (F X : Type) := ((X × Bool) × ℕ) × State F
abbrev Reply (F : Type) := (Grid F × Mem F) × Grid F
abbrev Program (F X : Type) := Local F X → Reply F

def patched (x : Book F) (t : ℕ) (v : Grid F × Mem F) : Book F :=
  (x.1,x.2.1,store x.2.2 t ((record x t).1,(record x t).2.1,v))
def patch (a : Local F X) (v : Reply F) :=
  patched a.2.1 (visit (depth a.2.1) a.1.1.2 a.1.2) v.1
def command (a : Local F X) (v : Reply F) : Turn F :=
  ((patch a v,a.1.1.2,a.1.2),v.2)
def update (f : Program F X) (a : Local F X) : State F :=
  (patch a (f a),turn (command a (f a)))
def loop (f : Program F X) (a : Start F X) :=
  scan a.2 (fun q s => update f ((a.1,q),s))
def ask (f : Program F X) (a : Start F X) (q : ℕ) : Local F X := ((a.1,q),loop f a q)
def run (f : Program F X) (a : Start F X) := loop f a (depth a.2.1)

theorem patched_fill (x : Book F) (v : Answers F) (t : ℕ) (b : Grid F × Mem F) :
    patched (fill x v) t b = fill x (store v t b) := by
  unfold patched fill
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j = t
  · subst j; simp [store,record]
  simp [store,record,h]

end NR15.Flag.Journal

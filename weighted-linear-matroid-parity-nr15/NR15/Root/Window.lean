import NR15.Root.StepsJob

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

abbrev Window := ℕ × ℕ × Mem ℕ
def before (W : Window) (k : ℕ) := if k < W.1 then 0 else W.2.2 (min k W.2.1)

def Windows (S : Finset ℕ) (W : Window) := ∀ n, Last S n (before W n)

/-- A mutable homogeneous-interval index. The third component of Door
is a mask of removed rows. -/
abbrev Door := Bool × Clan × Mem Bool
def stamp (h : ℕ) (g : Door) (i : ℕ) :=
  if g.1 then if g.2.2 i then 0 else i+1 else leader h g.2.1 i

def Shows (S : Finset ℕ) (h : ℕ) (g : Door) (v : ℕ → ℕ) :=
  ∀ i ∈ S, stamp h g i = v i

abbrev View := ℕ × Door × Window × ℕ × ℕ
abbrev Viewport := View × Clan × Bool × ℕ

def pane (h : ℕ) (g : Door) (W : Window) (p i : ℕ) : View := (h,g,W,p,i)
def project (h : ℕ) (g : Door) (W : Window) (p i : ℕ) (d : Clan) : Viewport :=
  let a := leader h d i
  let j := before W a
  if (decide (i = 0) || decide (stamp h g i ≠ p)) then (pane h g W p i,d,false,i)
  else if (decide (j = 0) || decide (stamp h g j ≠ p)) then (pane h g W p i,d,false,j)
  else (pane h g W p i,combine h d a (leader h d j),true,0)

def searchStep (s : Viewport) :=
  project s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2 s.2.1

set_option maxHeartbeats 2000000 in
theorem quick_search : Quick F (fun s : Viewport => s.1.1) searchStep := by
  unfold searchStep project combine stamp leader root
  quick

def shift (F : Type) [Field F] [DecidableEq F] := Job.fast _ _ (quick_search (F:=F))

def go (s : Viewport) : Bool := s.2.2.1

variable {g : Door} {W : Window}

theorem Shift (v : View) (d : Clan) :
    (shift F).Runs (v,d,true,0)
      (project v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 d) (v.1+1) := ⟨rfl,le_rfl⟩

theorem Last.none (p : Last S n 0) (v : ℕ → ℕ) (l : ℕ) :
    Last (S.filter fun y => v y ≠ l) n 0 :=
  ⟨fun h => False.elim (h rfl),fun y m => p.later _ (mem_filter.mp m).1⟩

theorem Last.unblocked (e : Last S n i) (m : v i ≠ p) :
    Last (S.filter fun y => v y ≠ p) n i :=
  ⟨fun a => ⟨mem_filter.mpr ⟨(e.found a).1,m⟩,(e.found a).2⟩,
    fun y t => e.later _ (mem_filter.mp t).1⟩

end NR15.Root.Index

import NR15.Flag.Assembly

/-! Compiling the accumulated rows and sparse source lists. Preparing one
line costs O(number of stages + 1), independent of how many possible
sources there are. This applies also when the output is very thin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Assembly
open NR53 Finset

variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {T : I → ℝ} {i j : ℕ}

abbrev Frame (F : Type) := ((ℕ × ℕ) × ℕ × ℕ) × Grid (Event F) × Grid F
def rows (x : Frame F) := x.1.1.1
def cols (x : Frame F) := x.1.1.2
def stages (x : Frame F) := x.1.2.1
def rank (x : Frame F) := x.1.2.2

def line (x : Frame F) (i : ℕ) := build (x.2.1 i) (stages x)
def lines (x : Frame F) := tab start (rows x) (line x)
abbrev Saved (F : Type) := Frame F × Mem (Line F)
def saved (x : Frame F) := (x,lines x)
def left (x : Saved F) := tab (fun _ => 0) (rows x.1) (fun i => (x.2 i).2.1)
def names (x : Saved F) := tab (0,fun _ => 0) (rows x.1) (fun i => (x.2 i).2.2)
def mask (x : Saved F) (k i : ℕ) := (x.2 i).1 k

def input (x : Saved F) (u : Grid Bool) : Short.Input F :=
  (x.1.1.1,rank x.1,u,left x,x.1.2.2,names x)

def compact (x : Frame F) := input (saved x) (fun _ _ => false)
def direct (x : Frame F) := Short.run (compact x)

def applies (x : Frame F) (i j : ℕ) :=
  ∑ t ∈ range (stages x), term (x.2.1 i t) x.2.2 j

def LegalRows (x : Frame F) := ∀ i < rows x, Legal (x.2.1 i) (stages x) (rank x)
def Light (x : Frame F) (w : ℕ) :=
  ∀ i < rows x, #(hits (x.2.1 i) (stages x)) ≤ w

variable {x : Frame F}

theorem left_in (h : i < rows x) : left (saved x) i = (line x i).2.1 := by
  simp [left,saved,lines,h]

theorem names_in (h : i < rows x) : names (saved x) i = (line x i).2.2 := by
  simp [names,saved,lines,h]

theorem mask_in (h : i < rows x) : mask (saved x) j i = (line x i).1 j := by
  simp [mask,saved,lines,h]

theorem LegalRows.ready (a : LegalRows x) : Short.Ready (input (saved x) (mask (saved x))) := by
  constructor
  · intro i hi
    change i < rows x at hi
    change Lists (fun j => mask (saved x) j i) (rank x) (names (saved x) i)
    rw [names_in hi]
    simp only [mask_in hi]
    exact (legal_build (a _ hi)).listed
  · intro i hi j _ ne
    change i < rows x at hi
    change left (saved x) i j ≠ 0 at ne
    change mask (saved x) j i = true
    rw [mask_in hi]
    rw [left_in hi] at ne
    exact (legal_build (a _ hi)).support j ne

theorem LegalRows.dot (a : LegalRows x) (hi : i < rows x) :
    dot (left (saved x)) x.2.2 (rank x) i j = applies x i j := by
  unfold NR53.dot
  rw [left_in hi]
  exact eval_build _ (a _ hi)

theorem LegalRows.direct (a : LegalRows x) (hi : i < rows x) (hj : j < cols x) :
    direct x i j = applies x i j :=
  (Short.correct a.ready hi hj).trans (a.dot hi)

theorem Light.names {w : ℕ} (a : Light x w) (hi : i < rows x) :
    (Short.ids (compact x) i).1 ≤ w := by
  change (Assembly.names (saved x) i).1 ≤ w
  rw [names_in hi]
  exact (length _ _).trans (a i hi)

theorem fixed_start : Fixed F (fun _ : X => (start : Line F)) :=
  (Fixed.bit false).empty.pair ((Fixed.lit 0).empty.pair
    ((Fixed.num 0).pair (Fixed.num 0).empty))

theorem fixed_add {e : X → Event F} {z : X → Line F}
    (a : Fixed F e) (b : Fixed F z) : Fixed F (fun x => add (e x) (z x)) := by
  have k := a.snd.fst
  have f := b.fst
  have y := b.snd.fst
  have l := b.snd.snd
  have w := (l.fst.inc (.num 1)).pair (l.snd.put l.fst k)
  exact a.fst.branch ((f.put k (.bit true)).pair
    ((y.put k ((y.get k).add a.snd.snd)).pair ((f.get k).branch l w))) b

theorem paid_line (z : I → Frame F × ℕ)
    (b : Budget T) (h : ∀ i, (stages (z i).1 : ℝ) ≤ T i) :
    Paid F z (fun i => line (z i).1 (z i).2) T := by
  have u := Fixed.var (F:=F) (X:=Frame F × ℕ)
  have v := Fixed.var (F:=F) (X:=((Frame F × ℕ) × ℕ) × Line F)
  have e := (v.fst.fst.fst.snd.fst.get v.fst.fst.snd).get v.fst.snd
  exact u.fst.fst.snd.fst.payScan fixed_start (fixed_add e v.snd) z b h

def setup (x : Frame F) : ℝ := (rows x:ℝ) * (stages x + 1 : ℝ)

theorem paid_saved (x : I → Frame F)
    (a : ∀ i, 0 < rows (x i)) :
    Paid F x (fun i => saved (x i)) (fun i => setup (x i)) := by
  let U := fun i => ((stages (x i):ℝ) + 1)
  have u : Budget U := by intro i; unfold U; simp
  have b : Budget (fun i => setup (x i)) :=
    fun i => one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (a i)) (u i)
  have p := Fixed.var (F:=F) (X:=Frame F)
  refine Paid.input.pair ?_
  refine Paid.tabulate (n:=fun i => rows (x i)) (f:=fun i => line (x i))
    b u 1 (fun i => by rw [Nat.cast_one,one_mul]; exact le_rfl)
    (p.fst.fst.fst.paid x b) (fixed_start.paid x b) ?_
  exact paid_line _ (fun i => u i.1)
    (fun _ => le_add_of_nonneg_right zero_le_one)

theorem paid_left (z : I → Saved F) (b : Budget T)
    (h : ∀ i, (rows (z i).1 : ℝ) ≤ T i) :
    Paid F z (fun i => left (z i)) T := by
  have u := Fixed.var (F:=F) (X:=Saved F)
  have v := Fixed.var (F:=F) (X:=Saved F × ℕ)
  exact u.fst.fst.fst.fst.payTab (Fixed.lit 0).empty
    (v.fst.snd.get v.snd).snd.fst z b h

theorem paid_names (z : I → Saved F) (b : Budget T)
    (h : ∀ i, (rows (z i).1 : ℝ) ≤ T i) :
    Paid F z (fun i => names (z i)) T := by
  have u := Fixed.var (F:=F) (X:=Saved F)
  have v := Fixed.var (F:=F) (X:=Saved F × ℕ)
  exact u.fst.fst.fst.fst.payTab ((Fixed.num 0).pair (Fixed.num 0).empty)
    (v.fst.snd.get v.snd).snd.snd z b h

theorem paid_input (z : I → Saved F) (b : Budget T)
    (h : ∀ i, (rows (z i).1 : ℝ) ≤ T i) (u : I → Grid Bool) (p : Paid F z u T) :
    Paid F z (fun i => input (z i) (u i)) T := by
  have v := (Fixed.var (F:=F) (X:=Saved F)).fst
  exact (v.fst.fst.paid z b).pair ((v.fst.snd.snd.paid z b).pair
    (p.pair ((paid_left z b h).pair
      ((v.snd.snd.paid z b).pair (paid_names z b h)))))

theorem paid_compact (x : I → Frame F)
    (a : ∀ i, 0 < rows (x i)) :
    Paid F x (fun i => compact (x i)) (fun i => setup (x i)) := by
  have b : Budget (fun i => setup (x i)) :=
    fun i => one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (a i)) (by simp)
  let z := fun i => saved (x i)
  have l : ∀ i, (rows (z i).1 : ℝ) ≤ setup (x i) :=
    fun _ => le_mul_of_one_le_right (Nat.cast_nonneg _) (by simp)
  exact (paid_saved x a).seq
    (paid_input z b l _ ((Fixed.bit false).empty.empty.paid z b))

theorem paid_direct (x : I → Frame F) (w : I → ℕ)
    (a : ∀ i, 0 < rows (x i)) (b : ∀ i, 0 < cols (x i))
    (d : ∀ i, Light (x i) (w i)) :
    Paid F x (fun i => direct (x i))
      (fun i => setup (x i) + ((cols (x i)*rows (x i)*(w i+1):ℕ):ℝ)) := by
  have p := paid_compact x a
  have u := Short.paid_run (fun i => compact (x i)) w a b (fun i _ hi => (d i).names hi)
  exact (p.mono (fun _ => le_add_of_nonneg_right (by positivity))).seq
    (u.mono (fun _ => le_add_of_nonneg_left (by unfold setup; positivity)))

end NR15.Flag.Assembly

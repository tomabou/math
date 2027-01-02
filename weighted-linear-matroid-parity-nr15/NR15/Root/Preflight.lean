import NR15.Root.LayerRun

/-! A reverse step prepares anchors, queues pending boundary demands,
updates the persistent forest and runs the frontier DFS. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}
  {x : Stencil F} {μ : Mem ℕ} {u : Stack}
  {l : Layer} {y : Desk}

abbrev Item (F : Type) := Stencil F × Layer × Desk
abbrev Draft := Mem ℕ × Mem Cell × Forest.Data
def aJob (z : Item F) := (z.1,before z.2.1,front z.2.1)
def qJob (z : Item F) := ((cap z.1,next z.2.1),(spool z.2.1,z.2.2.1),z.2.2.2)
def fJob (z : Item F) := ((cap z.1,before z.2.1),spool z.2.1,z.2.2.1)

def Drafting : Row (Item F) Draft := fun z v t => 1 ≤ t ∧
  ∃ a q f, Anchors (aJob z) v.1 a ∧ a ≤ t ∧ Batch (qJob z) v.2.1 q ∧ q ≤ t ∧
    Develop (fJob z) v.2.2 f ∧ f ≤ t

def Draft.collect (x : Stencil F) (l : Layer) (y : Desk) (r : Mem ℕ) : Draft :=
  (choices x (before l) (front l),queued (next l) r (spool l) y.2,
    (develop (y.1,r) (before l) (spool l) (spool l).1).1)

theorem pay_draft : Bill F (Drafting (F:=F)) := by
  apply Bill.uniform
  intro J a b T h
  choose c q f u i v j w k using fun t => (h t).2
  have d : Budget T := fun i => (h i).1
  have r := ((show Fixed F (aJob (F:=F)) by circuit).paid a d).seq
    ((pay_anchors.paid (b:=fun i => (b i).1) u).mono i)
  have s := ((show Fixed F (qJob (F:=F)) by circuit).paid a d).seq
    ((pay_batch.paid (b:=fun i => (b i).2.1) v).mono j)
  have t := ((show Fixed F (fJob (F:=F)) by circuit).paid a d).seq
    ((pay_develop.paid (b:=fun i => (b i).2.2) w).mono k)
  exact r.pair (s.pair t)

theorem Valid.draft (p : Valid K L δ e χ x μ A) (h : At x e (edges K δ) A l)
    (b : Base e (edges K δ) (core (edges K δ) A) y r) :
    Drafting (x,l,y) (Draft.collect x l y r) (rate (cap x) (units x μ e (rim (edges K δ) A))) := by
  have t := (p.tape h).1
  have q := rate_step (cap x) _ (spool l).1 ((Nat.le_add_left _ _).trans (p.tape h).2)
  exact ⟨rate_pos ..,_,_,_,p.anchors h.scan _,rate_ge ..,
    pay_pending t b.good p.size _ _,q,
    pay (x:=(y.1,r)) t p.symmetry h.active b.clean b.good p.size,q⟩

abbrev Launch (F : Type) := Item F × Draft
def departure (z : Launch F) : Desk :=
  overlay z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2.1
def arrival (z : Launch F) : Desk :=
  settle z.1.2.2 z.1.2.1 z.2.2.2

def Pair : Row (Launch F) (Desk × Desk) :=
  fun z y t => 1 ≤ t ∧ ((front z.1.2.1).1:ℝ) ≤ t ∧ y = (departure z,arrival z)

theorem pay_pair : Bill F (Pair (F:=F)) := by
  apply Bill.uniform
  intro J a b T h
  have d : Budget T := fun j => (h j).1
  let l := fun z : Launch F => front z.1.2.1
  have w : ∀ i, ((l (a i)).1:ℝ) ≤ T i := fun i => (h i).2.1
  have g : Fixed F l := by unfold l; circuit
  let f := fun z : Launch F × ℕ => fresh z.1.1.1 z.1.2.1 z.2
  have q := Stack.pay_spread (g:=f) (by unfold f; circuit) g
    (b:=fun x => x.2.2.1) (by circuit) d w
  have t := Stack.pay_spread (g:=fun _ => (true,0,Stack.zero)) (by circuit) g
    (b:=fun x => x.1.2.2.2) (by circuit) d w
  have p := Paid.input (a:=a) (T:=T) (F:=F)
  exact ((p.fst.snd.snd.fst.pair q).pair (p.snd.snd.snd.pair t)).congr
    fun i => (h i).2.2.symm

end NR15.Root.DNS.Layers

import NR53.MinorCost
import NR53.ReelIndex

/-! Each stored incidence contains at most two previously probed rows. When no independent pair exists it uses the available heads. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

section

abbrev Slip := Arc × Data ℕ
def blank : Slip := ((0,0),nil 0)
def Sheet.slip (s : Sheet F) (t : Ticket s.C s.R) : Slip :=
  ((s.cc t.x,s.cc t.y),Reel.image 0 s.rc t.rows)

namespace Pair

def pre (l r : Data ℕ) :=
  if 0 < l.1 then push (head l) r else r

def issue (z : Marked F × Opt Arc) : Slip :=
  (z.1.2,if z.2.1 then push z.2.2.1 (push z.2.2.2 (nil 0))
    else pre (z.1.1.2 z.1.2.1) (pre (z.1.1.2 z.1.2.2) (nil 0)))

theorem fixed_pre {l r : X → Data ℕ} (a : Fixed F l) (b : Fixed F r) :
    Fixed F (fun z => pre (l z) (r z)) :=
  ((Fixed.num 0).lt a.fst).by_test (fixed_push (fixed_head a) b) b

theorem fixed_issue : Fixed F (issue (F := F)) := by
  let v := Fixed.var (F := F) (X := Marked F × Opt Arc)
  let u := fixed_nil (Fixed.num (F := F) (X := Marked F × Opt Arc) 0)
  exact v.fst.snd.pair (v.snd.fst.branch
    (fixed_push v.snd.snd.fst (fixed_push v.snd.snd.snd u))
    (fixed_pre (v.fst.fst.snd.get v.fst.snd.fst)
      (fixed_pre (v.fst.fst.snd.get v.fst.snd.snd) u)))

def note (p : Pair F) := p.s.slip (ticket p.s.M p.s.D p.x p.y)

theorem issue_eq (p : Pair F) : issue (p.raw,p.answer) = p.note := by
  simp only [issue,raw,Sheet.input,answer,found,note,Sheet.slip,ticket,pivots,p.s.column]
  cases probe p.s.M p.s.D p.x p.y with
  | some z => rcases z with ⟨i,j⟩;simp [option,edge,image_cons]
  | none =>
    cases p.s.D p.x <;> cases p.s.D p.y <;>
      simp [option,pre,image_cons,head,push,nil]

theorem paid_ticket : Paid F raw note (cost (F := F)) :=
  ((Paid.input.pair paid_probe).thenFixed fixed_issue budget).congr issue_eq

end Pair

end

/-! A direct-address incidence table. Each nonempty opposite column causes a single push. -/
section

abbrev Index := Mem (Data Slip)
def Sheet.stack (s : Sheet F) (l : List (Ticket s.C s.R)) := Reel.image blank s.slip l
def Sheet.bundle (s : Sheet F) (t : Table s.C s.R) : Index :=
  encode s.cc (nil blank) (fun x => s.stack (t x))
def post (z : Index) (v : ℕ) (t : Slip) : Index :=
  store z v (push t (z v))
def enroll (z : Mem (Data ℕ) × Index × Slip) : Index :=
  let x := z.2.2.1.1
  let y := z.2.2.1.2
  let u := if (z.1 y).1 = 0 then z.2.1 else post z.2.1 x z.2.2
  if (z.1 x).1 = 0 then u else post u y z.2.2

omit [DecidableEq F] in
theorem Sheet.posted (s : Sheet F) (a : Table s.C s.R) (x : s.C) (t : Ticket s.C s.R) :
    post (s.bundle a) (s.cc x) (s.slip t) = s.bundle (register a x t) := by
  have e : (fun v => s.stack (register a x t v)) =
      Function.update (fun v => s.stack (a v)) x (s.stack (t :: a x)) := by
    funext v
    by_cases h : v = x <;> simp [h,register]
  rw [post,bundle,bundle,e,Reel.write s.cinj,lookup s.cinj]
  simp only [stack,image_cons]

omit [DecidableEq F] in
theorem Sheet.enrolled (s : Sheet F) (a : Table s.C s.R) (t : Ticket s.C s.R) :
    enroll (s.col,s.bundle a,s.slip t) = s.bundle (install s.D a t) := by
  simp only [enroll,slip,s.column,length,install]
  change (if (s.D t.x).length = 0 then _ else post _ _ (s.slip t)) = _
  by_cases x : s.D t.x = [] <;> by_cases y : s.D t.y = [] <;>
    simp [x,y,show ((s.cc t.x,s.cc t.y),Reel.image 0 s.rc t.rows) = s.slip t from rfl,
      Sheet.posted]

theorem fixed_post {a : X → Index} {i : X → ℕ} {t : X → Slip}
    (b : Fixed F a) (v : Fixed F i) (m : Fixed F t) :
    Fixed F (fun z => post (a z) (i z) (t z)) :=
  b.put v (fixed_push m (b.get v))

theorem fixed_enroll : Fixed F enroll := by
  let v := Fixed.var (F := F) (X := Mem (Data ℕ) × Index × Slip)
  let a := v.snd.fst
  let t := v.snd.snd
  let b := (((v.fst.get t.fst.snd).fst.eq (.num 0)).by_test a (fixed_post a t.fst.fst t))
  exact (((v.fst.get t.fst.fst).fst.eq (.num 0)).by_test b (fixed_post b t.fst.snd t))

theorem fixed_blank : Fixed F (fun _ : X => blank) :=
  ((Fixed.num 0).pair (.num 0)).pair (fixed_nil (.num 0))

end

/-! Building the two-row incidence table in linear time in the number of retained edges and input nonzeros. -/
namespace Forest

def notes (g : Forest F) (l : List g.Link) := g.s.bundle (prepare g.s.M g.s.D l)
def assembled (g : Forest F) := g.notes g.es
def source (r : ∀ g : Forest F, List g.Link → X) (i : Spot F) :=
  (i.1.raw,edge i.1.s.cc (current i),r i.1 (back i))

theorem metered {r : ∀ g : Forest F, List g.Link → X}
    (start : Paid F raw (fun g => r g []) cost)
    (step : Paid F (source r) (fun i => r i.1 (current i :: back i)) (spent work)) :
    Paid F raw (fun g => r g g.es) cost :=
  Reel.metered (l := es) (f := fun i => edge i.s.cc) (d := fun _ => (0,0))
    budget work low 2 total Paid.input.snd start step

theorem pairInput (r : ∀ g : Forest F, List g.Link → X) :
    Paid F (source r) (fun i => (atLink i).raw) (spent work) :=
  Paid.input.fst.fst.pair Paid.input.snd.fst

theorem paid_prepare : Paid F raw assembled (cost (F := F)) := by
  apply metered (r := notes)
  · apply ((fixed_nil fixed_blank).empty.paid _ budget).congr
    intro g
    simp [notes,prepare,Sheet.bundle,Sheet.stack]
  have t := (pairInput (notes (F := F))).seq
    ((Pair.paid_ticket.pull atLink).mono below)
  apply ((Paid.input.fst.fst.snd.pair (Paid.input.snd.snd.pair t)).thenFixed
    fixed_enroll low).congr
  intro i
  unfold source notes Pair.note atLink
  rcases h : current i with ⟨x,y⟩
  rw [prepare]
  exact Sheet.enrolled _ _ _

end Forest

end NR53.Transfer

import GMP.Direct.Read

/-! # Bounded decoding of a positive answer -/

namespace GMP.Direct

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack
open GMP.Panels.Dispatch (Keys Request Reply lookup keys)
open GMP.Queries.Posts (Reads Permitted)
variable {B : h.Bag} {u : Front (Row n m)} {r y i : Row n m}
  {sel : ℕ} {ban : Classes.Ban} {z : V} {p : ℕ}

open GMP.Near.Fixed
variable {e f : h.Badge} {u₁ u₂ : Plugs.Units} {q : Delta.Room W} {row : Row n m}

structure Fields (V : Type) where
  record : V → Plugs.Record
  sheet : V → Console.Sheet
  has_record : View Bit record
  has_sheet : View Bit sheet
  color : Posts.Local V ℕ ℕ
  entry : Console.Entry V

def faces (x : Plugs.Record × Keys × ℕ) : Console.Triple :=
  (Console.face (x.1,false,x.2.1.2.1),Console.face (x.1,false,x.2.1.2.2),
    Console.face (x.1,true,x.2.2))

def facesCode : Formula Bit faces := by fixed_formula [Console.faceCode]

noncomputable def reporting (c d : ℕ) := facesCode.bounded.choose + 2*c+d+4
noncomputable def classCost := Console.classifyCode.bounded.choose+1

namespace Fields

variable (f : Fields V)

def classifyCode : Formula Bit (fun x : V × Keys => Console.classify (f.sheet x.1,x.2)) :=
  Formula.focus (h := fun x : V × Keys => (f.sheet x.1,x.2))
    (.pair (.comp (.fst .arg) f.has_sheet) (.snd .arg)) Console.classifyCode

def select : Classifier V := Records.computed f.classifyCode

def unpack (x : V × Keys × ℕ) := facesCode.run (f.record x.1,x.2)

theorem unpack_expr : Expr Bit f.unpack := by
  have input : View Bit (fun x : V × Keys × ℕ => (f.record x.1,x.2)) :=
    .pair (.comp (.fst .arg) f.has_record) (.snd .arg)
  have result := facesCode.check.input input
  exact result

def emit (x : V × Keys × ℕ) : Run (V × Reply) :=
  Cost.bind (f.unpack x) fun t =>
  Cost.bind (frame f.entry.run (t.2,x.1,t.1,t.2.2)) fun a =>
  Cost.bind (frame f.entry.run ((a.1.2.1,a.2.2),a.2.1,a.1)) fun b =>
  Cost.bind (frame f.color.run ((b.1,b.2.2),b.2.1,b.1.1)) fun c =>
  ret (c.2.1,true,c.1.1.1,c.2.2,c.1.1.2,c.1.2)

def report : Reporter V :=
  ⟨f.emit,by
    unfold emit
    certify_cost [f.unpack_expr,f.entry.checked,f.color.checked]⟩

theorem select_spec (st : Delta.State B true ask c q) (sheet : f.sheet z = Console.sheet q)
    (l : B.sense true r) (s : B.sense true y)
    (same : h.rank r = h.rank y) (pos : 0 < h.rank r) :
    Reads f.select z (keys (B.view true).virtual r y) (B.verdict r y) classCost := by
  have route := B.ledger_route st l s same pos
  rw [← sheet] at route
  rw [← route]
  exact Records.computed_reads f.classifyCode (fun x =>
    Console.classifyCode.bounded.choose_spec (f.sheet x.1,x.2)) _ _

end Fields
end GMP.Direct

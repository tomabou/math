import GMP.Direct.Channels

/-! # One step inquiry followed, if necessary, by a second search -/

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
variable {C : Colors.Catalog D.directory (numRows n m)} {st : Fields V} {find : Finder V}
variable {b : Bool} {amount : ℕ}

abbrev Step := ℕ × Bool × Bands.Filter × Classes.Ban
abbrev Small (V : Type) := Posts.Local V Step ℕ
abbrev Pending (V : Type) := (Request × Options) × V × ℕ

def stepArg (q : Request) (b : Bool) (f : Bands.Filter) : Step := (q.1.1,b,f,q.2.2)

def resume (step : Small V) (plain : Finder V) (v : Pending V) : Run (V × ℕ) :=
  let q := v.1.1
  let o := v.1.2
  branch (Cost.eq v.2.2 0)
    (fun _ => branch (ret o.2.1.1)
      (fun _ => step.run (v.2.1,stepArg q false o.2.1))
      (fun _ => plain.run (v.2.1,q.1,o.1,q.2.2)))
    (fun _ => ret v.2)

theorem resume_checked (step : Small V) (plain : Finder V) : Checked Bit (resume step plain) := by
  unfold resume stepArg
  certify_cost [step.checked,plain.checked]

def Fields.options (st : Fields V) (v : V × Request) := optionsCode.run (st.sheet v.1,v.2)

theorem Fields.options_expr (st : Fields V) : Expr Bit st.options := by
  have input : View Bit (fun x : V × Request => (st.sheet x.1,x.2)) :=
    .pair (.comp (.fst .arg) st.has_sheet) (.snd .arg)
  have result := optionsCode.check.input input
  exact result

def choose (st : Fields V) (step : Small V) (plain : Finder V)
    (v : V × Request) : Run (V × ℕ) :=
  Cost.bind (st.options v) fun o =>
  Cost.bind (frame step.run ((v.2,o),v.1,stepArg v.2 true o.2.2)) (resume step plain)

def search (st : Fields V) (step : Small V) (plain : Finder V) : Finder V :=
  ⟨choose st step plain,by
    unfold choose stepArg
    certify_cost [st.options_expr,step.checked,resume_checked step plain]⟩

noncomputable def cost (p q : ℕ) := optionsCode.bounded.choose + 2*p+q+5

end GMP.Direct

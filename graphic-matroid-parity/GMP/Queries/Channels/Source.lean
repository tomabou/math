import GMP.Queries.Channels.Fresh
import GMP.Queries.Epoch
import GMP.Queries.Anchor.Channel

/-!
# Scalar source routines for a comparison layer

The parameters d and b specify the arities of the row and column
tuples. Their entries are ordinary integer coordinates. The slot
number of a row can change when a graph passes it to a child.
-/

namespace GMP.Queries.Channels

open GMP.Cost GMP.Structures.Generation
open Anchor (Item Tuple Request)
open Keys (Bit)

structure Source (R Z : Type) (d b : ℕ) where
  blank : R
  header : Stack.Header Z
  size : Supply.Dimensions Z
  past : Shape Z
  prior : One Z
  label : Supply.Labeler Z R d
  now : Shape Z
  cut : One Z
  reader : Net.Reader Z (Item R)
  boundary : Stack.Selector Z
  shift : Z → Run Z
  key : Z → Run (Z × Request b)

structure Paid {R Z : Type} {d b : ℕ} (p : Source R Z d b) : Prop where
  scalar : Scalar Bit R
  header : Checked Bit p.header
  size : Checked Bit p.size
  past : Checked Bit p.past
  prior : Checked Bit p.prior
  label : Checked Bit p.label
  now : Checked Bit p.now
  cut : Checked Bit p.cut
  reader : Checked Bit p.reader
  boundary : Checked Bit p.boundary
  shift : Checked Bit p.shift
  key : Checked Bit p.key

variable {R Z : Type} {d b a k : ℕ} {p : Source R Z d b} {w r : ℕ → ℕ}

def walk (R : Type) (a d b : ℕ) : Anchor.Test a d R (Request b) :=
  (Keys.Choice.walk a (Anchor.test (A := R) (d+1) b)).nz

abbrev Works (R : Type) (a d b : ℕ) (w : ℕ → ℕ) :=
  Keys.Index.Works (Net.viewTest (walk R a d b)) w

theorem exists_rate (s : Scalar Bit R) (a d b : ℕ) : ∃ w, Works R a d b w :=
  (Net.from_choice (Anchor.score_realizes (d+1) b)
    (.pair (.pair .index s) (Anchor.tuple (d+1))) (.pair .index (Anchor.tuple b)) a).2

def Source.code (p : Source R Z d b) (a : ℕ) : Stack.Code R Z (Request b) a d :=
  ⟨p.blank,walk R a d b,p.header,
    Supply.run p.blank p.size (produce p.past p.prior) p.label,
    produce p.now p.cut,p.reader,p.boundary,p.shift⟩

def quote (a d k : ℕ) (w r : ℕ → ℕ) : Epoch.Quote := ⟨a,d,k,w,fun h => rate (r h)⟩

theorem rate_poly (h : GMP.Structures.Poly r) :
    GMP.Structures.Poly (fun i => rate (r i)) :=
  ((GMP.Structures.Poly.const 2).mul h).add (.const 20)

def stage (p : Source R Z d b) (h : Paid p) (price : Works R a d b w)
    (cost : GMP.Structures.Poly r) (k : ℕ) :
    Epoch.Stage R Z (Request b) (quote a d k w r) :=
  ⟨p.code a,p.key,Anchor.score (d+1) b,
    ⟨h.scalar,price,h.header,
      Supply.checked h.scalar h.size (produce_checked h.past h.prior) h.label p.blank,
      produce_checked h.now h.cut,h.reader,h.boundary,h.shift⟩,
    (Net.from_choice (Anchor.score_realizes (d+1) b)
      (.pair (.pair .index h.scalar) (Anchor.tuple (d+1))) (.pair .index (Anchor.tuple b)) a).1,
    h.key,.pair .index (Anchor.tuple b),rate_poly cost⟩

end GMP.Queries.Channels

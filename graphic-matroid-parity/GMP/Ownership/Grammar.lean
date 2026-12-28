import GMP.Ownership.Paths
import GMP.Ownership.Program

/-!
# Explicit layouts for the scalar grammar

This check annotates each wire by a layout. In particular, sequential
composition requires a common intermediate layout, a branch has one
output layout, and each loop body returns the layout it received.
The check looks only at the syntax. It is independent of the data and
the outcome of every test.
-/

namespace GMP.Execution.Ownership

open Layout ScalarTrace

/-- Read-only subterms may duplicate borrowed references. Their result
is always a scalar with the format computed by resultFormat. -/
inductive Reads {F : Type} :
    {X Y : Type} → ScalarTerm F X Y → Layout F X → Prop
  | value {X Y : Type} {a : Layout F X} {d : Format F false Y} {v : ReadView F X Y} :
      ViewAt v a (plain d) → Reads (.value d v) a
  | idx {X Y : Type} {a : Layout F X} {f : Index Y} {u v : ReadView F X ℕ} :
      ViewAt u a .index → ViewAt v a .index → Reads (.idx f u v) a
  | field {X : Type} {a : Layout F X} {f : Arithmetic} {u v : ReadView F X F} :
      ViewAt u a .field → ViewAt v a .field → Reads (.field f u v) a
  | zero {X : Type} {a : Layout F X} {u : ReadView F X F} :
      ViewAt u a .field → Reads (.zero u) a
  | neg {X : Type} {a : Layout F X} {u : ReadView F X Bool} :
      ViewAt u a .bit → Reads (.neg u) a
  | conj {X : Type} {a : Layout F X} {u v : ReadView F X Bool} :
      ViewAt u a .bit → ViewAt v a .bit → Reads (.conj u v) a
  | disj {X : Type} {a : Layout F X} {u v : ReadView F X Bool} :
      ViewAt u a .bit → ViewAt v a .bit → Reads (.disj u v) a
  | read {X Y : Type} {a : Layout F X} {d : Format F false Y} {u : ReadView F X (Array Y)}
      {i : ReadView F X ℕ} {v : ReadView F X Y} :
      ViewAt u a (.table (plain d)) → ViewAt i a .index → ViewAt v a (plain d) →
      Reads (.read d u i v) a
  | sparse : Reads .sparse (Layout.pair (F := F) .sparse .index)
  | size {X Y : Type} {a : Layout F X} {b : Layout F Y} {v : ReadView F X (Array Y)} :
      ViewAt v a (.table b) → Reads (.size v) a
  | branch {X Y : Type} {a : Layout F X} {t : ScalarTerm F X Bool} {p q : ScalarTerm F X Y} :
      Reads t a → Reads p a → Reads q a → Reads (.branch t p q) a
  | bind {X Y Z : Type} {a : Layout F X} {p : ScalarTerm F X Y} {q : ScalarTerm F (X × Y) Z} :
      Reads p a → Reads q (.pair a (plain (resultFormat p))) → Reads (.bind p q) a
  | input {X Y Z : Type} {a : Layout F X} {b : Layout F Y} {v : ReadView F X Y}
      {p : ScalarTerm F Y Z} : ViewAt v a b → Reads p b → Reads (.input v p) a

/-- An access which may move a reference. Its access format stops at
the reference, while the layout continues into the referenced cells. -/
inductive Storage {F : Type} :
    {X : Type} → Format F true X → Layout F X → Prop
  | unit : Storage (F := F) .unit .unit
  | index : Storage (F := F) .index .index
  | bit : Storage (F := F) .bit .bit
  | field : Storage (F := F) .field .field
  | pair {X Y : Type} {d : Format F true X} {e : Format F true Y} {a : Layout F X} {b : Layout F Y} :
      Storage d a → Storage e b → Storage (.pair d e) (.pair a b)
  | sparse : Storage (F := F) .sparse .sparse
  | table {X : Type} {b : Layout F X} {v : Cost.Cell F X} : Storage (.table v) (.table b)

inductive Typed {F : Type} :
    {X Y : Type} → Code F X Y → Layout F X → Layout F Y → Prop
  | value {X Y : Type} {a : Layout F X} {b : Layout F Y} {p : Transfer F X Y} :
      Moves p a b → Typed (.value p) a b
  | observe {X Y : Type} {a : Layout F X} {t : ScalarTerm F X Y} :
      Reads t a → Typed (.observe t) a (plain (resultFormat t))
  | input {X Y Z : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z}
      {v : Transfer F X Y} {q : Code F Y Z} :
      Moves v a b → Typed q b c → Typed (.input v q) a c
  | output {X Y Z : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z}
      {p : Code F X Y} {v : Transfer F Y Z} :
      Typed p a b → Moves v b c → Typed (.output p v) a c
  | frame {X Y W : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F W}
      {p : Code F X Y} :
      Typed p a b → Typed (.frame p) (.pair c a) (.pair c b)
  | branch {X Y : Type} {a : Layout F X} {b : Layout F Y} {t : ScalarTerm F X Bool}
      {p q : Code F X Y} :
      Reads t a → Typed p a b → Typed q a b → Typed (.branch t p q) a b
  | bind {X Y Z : Type} {a : Layout F X} {c : Layout F Z} {p : ScalarTerm F X Y}
      {q : Code F (X × Y) Z} :
      Reads p a → Typed q (.pair a (plain (resultFormat p))) c → Typed (.bind p q) a c
  | invoke {X W Y Z : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z}
      {d : Format F false W} {v : ReadView F X W}
      {p : Code F W Y} {q : Code F (X × Y) Z} :
      ViewAt v a (plain d) → Typed p (plain d) b → Typed q (.pair a b) c →
      Typed (.invoke d v p q) a c
  | pipe {X Y Z : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z}
      {p : Code F X Y} {q : Code F Y Z} :
      Typed p a b → Typed q b c → Typed (.pipe p q) a c
  | alloc {X Y : Type} {a : Layout F X} {d : Format F false Y} {n : ReadView F X ℕ}
      {v : ReadView F X Y} :
      ViewAt n a .index → ViewAt v a (plain d) →
      Typed (.alloc d n v) a (.table (plain d))
  | extend {X Y : Type} {a : Layout F X} {d : Format F false Y} {n : ReadView F X ℕ}
      {v : ReadView F X Y} :
      ViewAt n a .index → ViewAt v a (plain d) →
      Typed (.extend d n v) a (.pair a (.table (plain d)))
  | update {X W Y : Type} {a : Layout F X} {b : Layout F W} {d : Format F false Y}
      {p : Transfer F X (W × Array Y)} {i : ReadView F X ℕ} {v : ReadView F X Y} :
      Moves p a (.pair b (.table (plain d))) → ViewAt i a .index → ViewAt v a (plain d) →
      Typed (.update d p i v) a (.pair b (.table (plain d)))
  | store {X Y : Type} {a : Layout F X} {d : Format F false Y}
      {p : Transfer F X (Array Y)} {i : ReadView F X ℕ} {v : ReadView F X Y} :
      Moves p a (.table (plain d)) → ViewAt i a .index → ViewAt v a (plain d) →
      Typed (.store d p i v) a (.table (plain d))
  | reserve : Typed (F := F) .reserve .index .sparse
  | sparseWrite : Typed (F := F) .sparseWrite (.pair .sparse (.pair .index .index)) .sparse
  | fresh {Y : Type} {d : Format F true Y} {a : Layout F Y} :
      Storage d a → Typed (.fresh d) .unit (.table a)
  | append {Y : Type} {d : Format F true Y} {a : Layout F Y} :
      Storage d a → Typed (.append d) (.pair (.table a) a) (.table a)
  | exchange {Y : Type} {d : Format F true Y} {a : Layout F Y} :
      Storage d a → Typed (.exchange d) (.pair .index (.pair (.table a) a)) (.pair (.table a) a)
  | loop {X : Type} {a : Layout F X} {n : ReadView F X ℕ} {p : Code F (ℕ × X) X} :
      ViewAt n a .index → Typed p (.pair .index a) a → Typed (.loop n p) a a
  | untilFlag {X : Type} {a : Layout F X} {n : ReadView F X ℕ}
      {p : Code F (ℕ × X) (X × Bool)} :
      ViewAt n a .index → Typed p (.pair .index a) (.pair a .bit) → Typed (.untilFlag n p) a a

end GMP.Execution.Ownership

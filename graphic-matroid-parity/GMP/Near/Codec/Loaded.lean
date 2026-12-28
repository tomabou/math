import GMP.Near.Codec.Selector

/-!
# One coordinate of the point/path relation

Both directions use the same payload and the same owner index.
The role flag indicates whether this side carries the point.
-/

namespace GMP.Near.Codec

open GMP.Cluster GMP.Near.Fixed GMP.Near.Visit GMP.Near.Route GMP.Near.Typed GMP.Queries.Digit

abbrev Entry (k : ℕ) := Book × Payload k
abbrev Task (k : ℕ) := Frame × Entry k × Code

structure Loaded {k : ℕ} (x : Frame) (R : ℕ) (f : Bool) (a : Entry k) : Prop where
  index : Index x R (arity k) a.1
  valid : ValidPayload x.N a.2
  trace : Records x a.1.2.1 f a.2

def effect {k : ℕ} (x : Frame) (f : Bool) (r q : Payload k) :=
  if f then evaluate x.s q.2 r.1 else evaluate x.s r.2 q.1

def code (f : Bool) (k : ℕ) (z : Task k) :=
  if f then label (z.1,z.2.2,z.2.1.2.1)
  else selector k (z.1,z.2.2,z.2.1.2.2)

def mode (f : Bool) (x : Frame) (p : Code) (r a : ℕ) :=
  if f then combine x p r a else combine x p a r


def Used {k : ℕ} (f : Bool) (x : Frame) (a : Entry k) (p : Code) :=
  if f then zone x p a.2.1 else Allowed x a.1.2.1 (arity k) p

def Small {k : ℕ} (f : Bool) (x : Frame) (a : Entry k) (p : Code) :=
  if f then p.2.1 = 1 else Fragile x a.1.2.1 (arity k) p

def used (f : Bool) (k : ℕ) (z : Task k) :=
  if f then Visit.inside (z.1,z.2.2,z.2.1.2.1)
  else allowed (arity k) (z.1,z.2.1.1.2.1,z.2.2)

def tiny (f : Bool) (k : ℕ) (z : Task k) :=
  if f then decide (z.2.2.2.1 = 1)
  else fragile (arity k) (z.1,z.2.1.1.2.1,z.2.2)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def codeFormula (f : Bool) (k : ℕ) : Formula F (code f k) := by
  fixed_formula [labelFormula (F := F),selectorFormula (F := F) k]

def usedFormula (f : Bool) (k : ℕ) : Formula F (used f k) := by
  fixed_formula [insideFormula (F := F),allowedFormula (F := F) (arity k)]

def tinyFormula (f : Bool) (k : ℕ) : Formula F (tiny f k) := by
  fixed_formula [fragileFormula (F := F) (arity k)]

end Syntax

variable {x : Frame} {R K k i : ℕ} {a b : Entry k} {f : Bool} {p : Code}

theorem used_iff : used f k (x,a,p) = true ↔ Used f x a p := by
  cases f
  · exact allowed_iff ..
  exact inside_iff ..

theorem tiny_iff : tiny f k (x,a,p) = true ↔ Small f x a p := by
  cases f
  · exact fragile_iff ..
  simp [tiny,Small]

theorem Small.terminal (s : Small f x a p) : p.2.1 = 1 := by
  cases f
  · exact s.1
  exact s

theorem code_lt (f : Bool) (k : ℕ) (x : Frame) (a : Entry k) (p : Code) :
    code f k (x,a,p) < 32 := by
  cases f
  · exact selector_lt _ _ _ _
  exact label_lt _ _ _

theorem code_bit (h : Sound x R K) (g : Good x p)
    (r : Loaded x R f a) (q : Loaded x R (!f) b)
    (yes : Used f x a p) (yes' : Used (!f) x b p)
    (ok : f = false → ¬Small f x a p) (ok' : (!f) = false → ¬Small (!f) x b p) :
    flag (mode f x p (code f k (x,a,p)) (code (!f) k (x,b,p)) = true) =
      effect x f a.2 b.2 := by
  cases f
  · exact combine_eq h g r.trace r.valid yes (ok rfl) yes'
  exact combine_eq h g q.trace q.valid yes' (ok' rfl) yes

end GMP.Near.Codec

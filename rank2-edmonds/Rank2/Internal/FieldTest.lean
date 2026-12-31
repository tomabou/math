import Rank2.Internal.DiffSearch
import Rank2.Fast.Contract

/-! Equality and disequality over the input field are tested by a
single common labelling of both arrays, followed by the digit search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.BoolMM
open Code Run Cut Frag Polynomial

abbrev tally (m : ℕ) := 2*(m*m)
abbrev Source (d m : ℕ) := Both (Three m) (Both (Point d) (Point (tally m)))
abbrev Indexable (m : ℕ) := Table (Fin (tally m)) (Addr (Fin (tally m)))
abbrev Marked (m : ℕ) := Both (Three m) (Indexable m)
abbrev Values (m : ℕ) (K : Type) := Fin m → Fin m → K

variable {d m n w h W H u v : ℕ} {K : Type} [Field K] [DecidableEq K] {A : Wire} {x : A K}
    {g : Gauge K} {E F G : Relation m} {q : Product m} {T U : Test m} {a b : Values m K}
    {P : ℕ[X]} {l : Fast.Labels d (tally m)} {z : Fin d → K}

def slot (m : ℕ) : (Bool × Fin m × Fin m) ≃ Fin (tally m) :=
  Online.Numbered.code

def values (a b : Values m K) (s : Bool × Fin m × Fin m) :=
  if s.1 then b s.2.1 s.2.2 else a s.2.1 s.2.2

def vector (a b : Values m K) (i : Fin (tally m)) := values a b ((slot m).symm i)

def mismatch (E F G : Relation m) (a b : Values m K) (i t j : Fin m) :=
  targets E F G i t j ∧ a i t ≠ b t j

def indexBy (f : Fin (tally m) → Fin (tally m)) (z : Bool) (i j : Fin m) :=
  f (slot m (z,i,j))

def lookup (m : ℕ) (z : Bool) : Code (Indexable m) (Labels m (tally m)) :=
  .tab fun i => .tab fun j => .atIdx .arg (slot m (z,i,j))

theorem lookup_ok (g : Gauge K) (f : Fin (tally m) → Fin (tally m)) (z : Bool) :
    Cost g (lookup m z) f (indexBy f z) (m*(m*4+2)) 0 := by
  have hf := Cost.arg (A := Indexable m) (g := g) (x := f) (h := 0) (fun _ => trivial)
  have ht := Cost.table (I := Fin m) (B := Table (Fin m) (Addr (Fin (tally m))))
    (v := indexBy f z) (fun i => Cost.table (I := Fin m) (B := Addr (Fin (tally m)))
      (v := indexBy f z i) (fun j => hf.get (slot m (z,i,j))))
  rw [Fintype.card_fin] at ht
  exact ht

def indexed (o : Fin m) (q : Product m) : Code (Marked m) (Result m) :=
  .seq (.pair .fst (.seq .snd (.pair (lookup m false) (lookup m true)))) (search o q)

def indexedW (m w : ℕ) := m*(m*4+2)+m*(m*4+2)+searchW m (tally m) w

theorem indexed_ok (hq : Valid q w) (g : Gauge K) (o : Fin m) (E F G : Relation m)
    (a b : Values m K) {f : Fin (tally m) → Fin (tally m)}
    (hf : ∀ i j, f i = f j ↔ vector a b i = vector a b j) :
    Yields g (indexed o q) (input E F G,f) (Found (mismatch E F G a b)) (indexedW m w) 0 := by
  have ht := Cost.fst (B := Three m) (D := Indexable m) (g := g) (h := 0)
    (y := input E F G) ⟨⟨small g E,small g F⟩,small g G⟩ f
  have hs := Cost.snd (A := Three m) (B := Indexable m) (g := g) (h := 0)
    (y := f) (input E F G) (fun _ => trivial)
  have hl := ht.pair (hs.seq ((lookup_ok g f false).pair (lookup_ok g f true)))
  have hv := search_ok hq g o E F G (indexBy f false) (indexBy f true)
  have he : different E F G (indexBy f false) (indexBy f true) = mismatch E F G a b := by
    ext i t j
    simp [different,mismatch,indexBy,hf,vector,values]
  rw [he] at hv
  exact (Yields.seq hl hv).weaken (by unfold indexedW; omega) le_rfl

def test (o : Fin m) (q : Product m) (l : Fast.Labels d (tally m)) :
    Code (Source d m) (Result m) :=
  .seq (.pair .fst (.seq .snd l)) (indexed o q)

def instanceOf (z : Fin d → K) (E F G : Relation m) (a b : Values m K) : Source d m K :=
  (input E F G,z,vector a b)

theorem test_ok (hq : Valid q w) (hl : Fast.LabelsOK l W P)
    (hz : Stage.Alphabet g h z) (o : Fin m) (E F G : Relation m)
    (hv : Stage.Bounded g H (vector a b)) :
    Yields g (test o q l) (instanceOf z E F G a b) (Found (mismatch E F G a b))
      (W+indexedW m w) (P.eval (h+tally m+H)) := by
  obtain ⟨f,hr,_,hf⟩ := hl K g h H z (vector a b) hz hv
  have hc : Cost g l (z,vector a b) f W (P.eval (h+tally m+H)) := ⟨hr,fun _ => trivial⟩
  have ht := Cost.fst (B := Three m) (D := Both (Point d) (Point (tally m))) (g := g) (h := 0)
    (y := input E F G) ⟨⟨small g E,small g F⟩,small g G⟩ (z,vector a b)
  have hs := Peek.snd (A := Three m) (B := Both (Point d) (Point (tally m)))
    g (input E F G) (z,vector a b)
  have ha : Cost g (.seq (.snd : Code (Source d m) _) l) (instanceOf z E F G a b)
      f (0+W) (max 0 (P.eval (h+tally m+H))) :=
    ⟨seq_meets hs hc.run,fun _ => trivial⟩
  exact (Yields.seq (ht.pair ha) (indexed_ok hq g o E F G a b hf)).weaken (by omega) (by omega)

end Rank2.Internal.BoolMM

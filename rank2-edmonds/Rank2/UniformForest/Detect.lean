import Rank2.UniformForest.Exterior

/-! Find the first nonzero entry of every exposed pair of rows.
The column order is generated lazily from mixed-radix addresses;
the output includes no logical index function. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}
namespace Activation
variable {r : Bank A (Line m) (Fin n)} {E : Support m} {s : Pointers E p}
    {a : Fin n → Fin p}

abbrev Window (m n : ℕ) := Vector (Option (Fin 2 × Fin n)) m

structure Panel (r : Bank A (Line m) (Fin n)) (c b : ℕ) where
  item : ∀ i j, EC (r i j) c b
  room : b+1 ≤ c
  fit : 16 ≤ c

namespace Panel

@[macro_inline] def get {p : Code A (Mat (Line m) (Fin n))}
    (e : EC p c b) (hc : b+1 ≤ c) (hs : 16 ≤ c) :
    Panel (Code.get p) c 0 where
  item i j := (e.atIdx i hc).atIdx j (by omega)
  room := by omega
  fit := hs

@[macro_inline] def test (v : Panel r c b) (i : Fin m) (j : Fin 2 × Fin n) :
    EC (Forest.Branch.nz (r (i,j.1) j.2)) c 0 :=
  let he := v.item (i,j.1) j.2
  let hc : 0 < c := by have := v.fit;omega
  EC.cond (he.isZero v.room) (fun _ => EC.flag false hc) (fun _ => EC.flag true hc) hc

noncomputable def first (r : Bank A (Line m) (Fin n)) (i : Fin m) :=
  Flow.first (fun j : Fin 2 × Fin n => Forest.Branch.nz (r (i,j.1) j.2))
    (Online.ordered Finset.univ)

@[macro_inline] def entry (v : Panel r c b) (i : Fin m) :
    Marks (first r i) id c 1 :=
  Search.ordered (v.test i) v.fit

@[macro_inline] def pattern (v : Panel r c b) :
    Marks.Pattern A m (Option (Fin 2 × Fin n)) where
  step h y i := (v.entry i).run h y
  same h g y i := (v.entry i).same h g y

theorem serves (v : Panel r c b) :
    v.pattern.Serves (Function.Embedding.refl (Fin m)) (first r) c 1 := by
  intro K _ _ N h x y hx
  exact ⟨fun i => (v.entry i).ok h hx,fun i hi => (hi ⟨i,rfl⟩).elim⟩

@[macro_inline] def collect (v : Panel r c b) :
    Marks (Flow.collect (first r)) (fun t : Window m n => t.get) c (m*2+1) :=
  v.pattern.sweep v.serves

noncomputable def picture (s : Pointers E p) (a : Fin n → Fin p) (t : Window m n) :=
  Expansion.extend s a t.get

@[macro_inline] def detect (v : Panel r c b) (s : Pointers E p) (a : Fin n → Fin p) :
    FF' (Expansion.detect s a r) (picture s a) c (m*2+5) := by
  unfold Expansion.detect
  exact v.collect.play.bind (b':=2) (next:=picture s a)
    (fun t => FF'.label (view:=picture s a) t)

end Panel
end Activation
end Rank2.UniformForest

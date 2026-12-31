import Rank2.UniformForest.Finding
import Rank2.UniformForest.Switch

/-! The two checks at a single unprotected component. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Screening

variable {B E : Support m} {A : Wire} {c : ℕ}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {a : Bank A (Line m) Unit} {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {x : Activation.Spots m p} {s : Pointers E p} {d : Road m}
    {G : Tree B} {z : Fin m}


noncomputable def diagonal (q : Circuit.Reader A (Key m (Channel p) Unit))
    (g : Fin n → Fin m) :=
  Flow.first (fun i => Draft.edgeTest q (g i) (g i)) (Online.ordered Finset.univ)

@[macro_inline] def direct (l : Reader q c w) (hc : 24 ≤ c) (g : Fin n → Fin m) :
    Marks (diagonal q g) id c 1 :=
  Search.ordered (fun i => prepare (l.check (g i) (g i))) (by omega)

@[macro_inline] def diagonals (l : Reader q c w) (hc : 24 ≤ c) (hd : d.Fits B) :
    Marks (diagonal q (Component.points B)) id c 1 :=
  Eq.mp (hd.transport fun _ g => Marks (diagonal q g) id c 1)
    (direct l hc d.point)

@[macro_inline] def self (l : Reader q c w) (hc : 24 ≤ c) (hd : d.Fits B)
    (hs : Inside B E) (hx : x.Model s) :
    Marks (Challenge.selfScan hs s q) view c 3 := by
  unfold Challenge.selfScan
  refine Marks.chain (diagonals l hc hd) (b':=1) ?_
  intro z
  refine Marks.byOption z ?_ ?_
  · rintro rfl
    exact Marks.atom (idle B p) rfl le_rfl
  · rintro i rfl
    exact Marks.atom (single hd hs hx i) (single_ok hd hs hx i) le_rfl

noncomputable def check (z : Fin m) (hz : B z = true) (hs : Inside B E) (s : Pointers E p)
    (q : Circuit.Reader A (Key m (Channel p) Unit)) (f : I → Fin p)
    (r : Bank A (Line m) I) (a : Bank A (Line m) Unit) : Select A (Challenge B p) :=
  let root : Select A (Fin 2) := .branch (.isZero (a (z,0) ())) (.label 1) (.label 0)
  root.bind fun k =>
    (Challenge.scan B (z,k) a f r).bind fun t =>
      match t with
      | some i => .label (.pair (z,k) (Challenge.row i) (f i.2.2) hz i.1.property)
      | none => Challenge.selfScan hs s q

variable {j : ℕ}

@[macro_inline] def checkAt (ha : ∀ i, EC (a i ()) c w)
    (l : Reader q c j) (v : Activation.Inlet f r c b) (hc : 24+b+w ≤ c)
    (hd : d.Fits B) (hs : Inside B E) (hx : x.Model s) (hz : B z = true) :
    Marks (check z hz hs s q f r a) view c 9 := by
  unfold check
  refine Marks.chain (Marks.choose _ _ ((ha _).isZero (by omega)) (by omega)) (b':=7) ?_
  intro k
  refine Marks.chain (scan ha v hc (z,k) hd) (b':=3) ?_
  intro t
  refine Marks.byOption t ?_ ?_
  · rintro rfl
    exact self l (by omega) hd hs hx
  · rintro i rfl
    exact Marks.atom (pair hd hz k v i) (pair_ok hd hz k v i) (by decide)

theorem atRoot {hs : Inside B E} (hz : z = G.root) :
    check z (hz.symm ▸ G.mem) hs s q f r a = Challenge.examine hs G s q f r a := by
  subst z
  unfold check Challenge.examine
  dsimp only
  congr 1
  funext i
  congr 1
  funext j
  cases j <;> rfl

@[macro_inline] def examine (ha : ∀ i, EC (a i ()) c w)
    (l : Reader q c j) (v : Activation.Inlet f r c b) (hc : 24+b+w ≤ c)
    (hd : d.Fits B) (hs : Inside B E) (hx : x.Model s) (hz : z = G.root) :
    Marks (Challenge.examine hs G s q f r a) view c 9 :=
  Eq.mp (congrArg (fun p => Marks p view c 9) (atRoot (hs:=hs) hz))
    (checkAt ha l v hc hd hs hx (hz.symm ▸ G.mem))

end Screening
end Rank2.UniformForest

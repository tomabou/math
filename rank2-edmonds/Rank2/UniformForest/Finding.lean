import Rank2.UniformForest.Trial

/-! A constant-size challenge at one node. Physical data need only
three tags, two row numbers and one actual column number. -/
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


inductive Tag (m p : ℕ)
  | pass
  | single (i : Fin m) (d : Fin p)
  | pair (i j : Line m) (d : Fin p)

def Supports (B : Support m) : Tag m p → Prop
  | .pass => True
  | .single i _ => B i = true
  | .pair i j _ => B i.1 = true ∧ B j.1 = true

abbrev Valid (B : Support m) (p : ℕ) := {t : Tag m p // Supports B t}

def view : Valid B p → Challenge B p
  | ⟨.pass,_⟩ => .pass
  | ⟨.single i d,h⟩ => .sealed (.self i d d h)
  | ⟨.pair i j d,h⟩ => .pair i j d h.1 h.2

@[macro_inline] def idle (B : Support m) (p : ℕ) : Valid B p := ⟨.pass,True.intro⟩

theorem remap {κ : Type} (g : Fin n → κ) (h : n=k) (i : Fin k) :
    (Eq.mp (congrArg (fun z => Fin z → κ) h) g) i = g (i.cast h.symm) := by
  subst k
  rfl

@[macro_inline] def point (hd : d.Fits B) : Fin (count B) → Fin m :=
  Eq.mp (congrArg (fun z => Fin z → Fin m) hd.card) d.point

theorem point_eq (hd : d.Fits B) (i : Fin (count B)) :
    point hd i = Component.points B i := by
  exact (remap (n:=d.size) d.point hd.card i).trans
    ((hd.atIndex (i.cast hd.card.symm)).trans (by simp))

theorem belongs (hd : d.Fits B) (i : Fin (count B)) : B (point hd i) = true := by
  rw [point_eq]
  exact Component.mem (Component.points_cover B) i

@[macro_inline] def number (v : Activation.Inlet f r c b) : Fin (Fintype.card I) → Fin p :=
  Eq.mp (congrArg (fun z => Fin z → Fin p) v.count) v.columns

theorem number_eq (v : Activation.Inlet f r c b) (j : Fin (Fintype.card I)) :
    number v j = Rebuild.map f j := by
  exact (remap v.columns v.count j).trans ((v.spec _).trans (by simp))

@[macro_inline] def column (hx : x.Model s) (i : Fin m) (hi : E i = true) : Fin p :=
  ((x.read i).get (by rw [hx i,dite_eq_left hi];rfl)).2

theorem column_eq (hx : x.Model s) (i : Fin m) (hi : E i = true) :
    column hx i hi = (s.spot i hi).2 := by
  unfold column
  simp only [hx i,dite_eq_left hi,Option.get_some]

@[macro_inline] def single (hd : d.Fits B) (hs : Inside B E) (hx : x.Model s) (i : Fin (count B)) :
    Valid B p :=
  ⟨.single (point hd i) (column hx _ (hs _ (belongs hd i))),belongs hd i⟩

theorem single_ok (hd : d.Fits B) (hs : Inside B E) (hx : x.Model s) (i : Fin (count B)) :
    let j := Component.points B i
    let h := Component.mem (Component.points_cover B) i
    let a := (s.spot j (hs _ h)).2
    view (single hd hs hx i) = .sealed (.self j a a h) := by
  dsimp only [single,view]
  simp only [column_eq,point_eq]

@[macro_inline] def pair (hd : d.Fits B) (hz : B z = true) (u : Fin 2)
    (v : Activation.Inlet f r c b) (j : Challenge.Cell (count B) (Fintype.card I)) :
    Valid B p :=
  ⟨.pair (z,u) (point hd j.1,j.2.1) (number v j.2.2),
    hz,belongs hd _⟩

theorem pair_ok (hd : d.Fits B) (hz : B z = true) (u : Fin 2)
    (v : Activation.Inlet f r c b) (j : Challenge.Cell (count B) (Fintype.card I)) :
    let i := Challenge.decode B f j
    view (pair hd hz u v j) = .pair (z,u) (Challenge.row i) (f i.2.2) hz i.1.property := by
  dsimp only [pair,view,Challenge.row,Challenge.decode]
  simp only [number_eq,point_eq];rfl

end Screening
end Rank2.UniformForest

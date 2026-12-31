import Rank2.UniformForest.Retrieve

/-! The second round of the screen, with a uniform response type. -/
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

variable {Y : Memory m p} {J : Journal Y} {P : Draft J} {H : Draft.Shape J}
    {D : Sheet m} {l : Bits m} {F : Scan.Frames m} {i : P.Nodes}

variable {y : Directory m} {U : Support m} {t : Bundle P}
open scoped Classical


open Exterior (Work)

@[macro_inline] def trivialMark {L : Select A α} (z : Marks L id c b) :
    Marks L (fun v : {_t : α // True} => v.val) c b where
  run h y :=
    let u := z.run h y
    ⟨⟨u.val,True.intro⟩,u.work,u.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨_,hv,hp⟩ := z.ok h hx
    exact ⟨_,hv,hp⟩
  same h g y := ⟨Subtype.ext (z.same h g y).1,(z.same h g y).2⟩

noncomputable def task (A : Wire) (a : Valid B p) (h : Inside (view a).needed U) :=
  Challenge.answer U (Code.get (Code.seq (Code.snd (A:=A) (B:=Strips m (count U) (Channel p)))
    .snd)) (view a) h

@[macro_inline] def byTag {X : Wire} {g : Select X α}
    (z : Tag m p) (u : z=.pass → Marks g id 256 1)
    (v : ∀ i j, z=.single i j → Marks g id 256 1)
    (w : ∀ i j t, z=.pair i j t → Marks g id 256 1) : Marks g id 256 1 where
  run h y := match (generalizing:=false) e : z with
    | .pass => (u e).run h y
    | .single i j => (v i j e).run h y
    | .pair i j t => (w i j t e).run h y
  ok := by
    intro K _ _ N h x y hx
    cases z with
    | pass => exact (u rfl).ok h hx
    | single i j => exact (v i j rfl).ok h hx
    | pair i j t => exact (w i j t rfl).ok h hx
  same := by
    intro K _ _ h h' y
    cases z with
    | pass => exact (u rfl).same h h' y
    | single i j => exact (v i j rfl).same h h' y
    | pair i j t => exact (w i j t rfl).same h h' y

@[macro_inline] def answer (A : Wire) (hd : d.Fits U) (a : Valid B p)
    (h : Inside (view a).needed U) : Marks (task A a h) id 256 1 := by
  rcases a with ⟨a,ha⟩
  apply byTag a
  · rintro rfl
    exact Marks.atom none rfl le_rfl
  · rintro i j rfl
    exact Marks.atom none rfl le_rfl
  · rintro i j z rfl
    exact Ask.query A hd i j (h _ (by simp [view,Challenge.needed,Internal.pairMask]))
      (h _ (by simp [view,Challenge.needed,Internal.pairMask])) z

abbrev Answers (P : Draft J) :=
  Marks.VectorAt (index P) (fun _ (_ : Option (Fin p)) => True) none

def read (u : Answers P) (i : P.Nodes) := u.data.get i.val

noncomputable def requestAt (A : Wire) (t : Bundle P) (i : P.Nodes) :=
  Challenge.answer _ (Draft.bank A (translate t)) (translate t i) (Draft.covered (translate t) i)

@[macro_inline] def all (A : Wire) (t : Bundle P) (hy : Directory.Table P y)
    (hd : d.Fits (Draft.scope (translate t))) :
    Marks (Flow.collect (requestAt A t)) (read (P:=P)) 256 (m*3+1) :=
  Marks.complete (none : Option (Fin p)) (jobs:=requestAt A t)
    (draw:=fun _ a => a.val)
    (fun i => trivialMark (answer A hd (t.atJob i) (Draft.covered (translate t) i)))
    (checked hy)

end Screening
end Rank2.UniformForest

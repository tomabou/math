import Rank2.OnlineStart.Pin

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineStart
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Circuit UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {Y : Memory m p} {D : Support m}
    {r : Road m} {l : Layout Y} {o : Queue.Ref Y}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {L : Bank A (Fin n) (Line m)} {Z : Bank A (Line m) (Fin p)}
    {x : Activation.Spots m p} {X : Pointers Y.forest.active p}

variable {z : Fin m}

noncomputable def inspect (Z : Bank A (Line m) (Fin p)) (hz : D z = true)
    (F : Fin 2 × Fin p) : Select A (Option (Seal D (Fin p))) :=
  let j : Line m := (z,F.1)
  (Challenge.scan D j (fun k _ => Z k F.2) id Z).bind fun t =>
    match t with
    | none => .label none
    | some t => .label (some (.two j (Challenge.row t) F.2 t.2.2 hz t.1.property))

@[macro_inline] def one (r : Road m) (hr : r.Fits D) (z : Fin m) (hz : D z = true)
    (F : Fin 2 × Fin p) (h : ∀ i j, EC (Z i j) c b) (hc : 24+b+b ≤ c) :
    Marks (inspect Z hz F) unpack c 5 := by
  unfold inspect
  let a := Activation.fullInlet h
  refine Marks.chain (Screening.scan (fun i => h i F.2) a hc (z,F.1) hr) (b':=1) ?_
  intro t
  refine Marks.byOption t ?_ ?_
  · rintro rfl
    exact Marks.atom ⟨none,trivial⟩ rfl le_rfl
  rintro j rfl
  exact Marks.atom (make hr hz F.1 F.2 a j) (make_ok hr hz F.1 F.2 a j) le_rfl

theorem active (o : Queue.Ref Y) : Y.forest.active o.root = true :=
  o.ok.symm ▸ Y.cover.inside o.idx _ (Y.forest.tree o.idx).mem

@[macro_inline] def lookup (x : Activation.Spots m p) (hx : x.Model X) (o : Queue.Ref Y) :=
  (x.read o.root).get (by rw [hx o.root,dite_eq_left (active o)]; rfl)

theorem lookup_eq (x : Activation.Spots m p) (hx : x.Model X) (o : Queue.Ref Y) :
    lookup x hx o = X.spot (atRoot Y o.idx)
      (Y.cover.inside o.idx _ (Y.forest.tree o.idx).mem) := by
  have he : lookup x hx o = X.spot o.root (active o) := by
    have ht : x.read o.root = some (X.spot o.root (active o)) := by
      rw [hx o.root,dite_eq_left (active o)]
    exact Option.some.inj ((Option.some_get _).trans ht)
  rw [he]
  have ht : (⟨o.root,active o⟩ : {v // Y.forest.active v = true}) =
      ⟨atRoot Y o.idx,Y.cover.inside o.idx _ (Y.forest.tree o.idx).mem⟩ := Subtype.ext o.ok
  exact congrArg (fun i => X.spot i.val i.property) ht

theorem at_root (hx : x.Model X) (o : Queue.Ref Y)
    (hz : Y.forest.set o.idx o.root = true) :
    inspect Z hz (lookup x hx o) = Y.resetAt Z X o.idx := by
  rw [lookup_eq]
  have he : ∀ v (h : Y.forest.set o.idx v = true), v = atRoot Y o.idx →
      inspect Z h (X.spot (atRoot Y o.idx)
        (Y.cover.inside o.idx _ (Y.forest.tree o.idx).mem)) = Y.resetAt Z X o.idx := by
    rintro _ h rfl
    unfold inspect Memory.resetAt
    dsimp only
    congr 1
    funext t
    cases t <;> rfl
  exact he _ hz o.ok

@[macro_inline] def item (l : Layout Y) (x : Activation.Spots m p) (hx : x.Model X)
    (h : ∀ i j, EC (Z i j) c b) (hc : 24+b+b ≤ c) (o : Queue.Ref Y) :
    Marks (Y.resetAt Z X o.idx) unpack c 5 := by
  have hz : Y.forest.set o.idx o.root = true := o.ok.symm ▸ (Y.forest.tree o.idx).mem
  rw [← at_root hx o hz]
  exact one (l.road o) (l.fits o) o.root hz (lookup x hx o) h hc

end Rank2.OnlineStart


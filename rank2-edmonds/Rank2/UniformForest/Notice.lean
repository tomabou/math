import Rank2.UniformForest.Teach

/-! A tree index and a pair memo keep their layout even if the
abstract vertex type is provided only through a logical guard. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}


structure Ref (Y : Memory m p) where
  root : Fin m
  job : Guard Y.nodes
  ok : root = atRoot Y job.spec

namespace Ref

@[macro_inline] def point (v : Fin m) (i : Y.nodes) (hv : v = atRoot Y i) : Ref Y :=
  ⟨v, Guard.wrap i, by rwa [Guard.spec_wrap]⟩

noncomputable def idx (z : Ref Y) := z.job.spec

@[simp] theorem idx_point (v : Fin m) (i : Y.nodes) (hv : v = atRoot Y i) :
    (point v i hv).idx = i := Guard.spec_wrap i

theorem same (u v : Ref Y) : u.root = v.root ↔ u.idx = v.idx := by
  rw [u.ok,v.ok]
  exact (distinct_roots Y).eq_iff

theorem part (u : Ref Y) (hd : Describes D Y) :
    ∀ i, decide ((D.read i).owner = some u.root) = Y.forest.set u.idx i := by
  intro i
  rw [u.ok]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  constructor
  · intro hi
    obtain ⟨j,hj,he⟩ := hd.owner_exists hi
    rw [show u.idx = j from ((distinct_roots Y) he).symm]
    exact hj
  exact hd.name _ _

end Ref


structure Notice (Y : Memory m p) where
  ref : Ref Y
  memo : Memo (Fin p) Y.forest.active (Y.forest.set ref.idx)

noncomputable def Notice.view (d : Notice Y) : Y.Note :=
  ⟨d.ref.idx,d.memo⟩

def zone (D : Sheet m) (v i : Fin m) := decide ((D.read i).owner = some v)
def on (D : Sheet m) (i : Fin m) := (D.read i).owner.isSome
def root (D : Sheet m) (i : Fin m) := (D.read i).owner.getD i

theorem node (hd : Describes D Y) (i : Fin m) (hi : Y.forest.active i) :
    root D i = atRoot Y (Y.cover.owner i hi) := by
  unfold root
  rw [hd.name _ _ (Y.cover.owner_mem i hi)]
  rfl

def source (D : Sheet m) (t : Record m p) (o : Fin m) (i : Line m) :
    Lead m (Fin p) :=
  match t.guide.get o with
  | none => Lead.selected i (D.read o).pivot
  | some G => Lead.excluded (zone D o) i G

theorem source_eq (hd : Describes D Y) (t : Record m p) (r : Ref Y) (i : Line m) :
    source D t r.root i = Y.clue (t.view Y) r.idx i := by
  have he : zone D r.root = Y.forest.set r.idx := funext (r.part hd)
  rw [source,he,r.ok,hd.pivot]
  rfl

end Queue
end Rank2.UniformForest

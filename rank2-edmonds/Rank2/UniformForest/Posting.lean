import Rank2.UniformForest.Service
import Rank2.UniformForest.Shaped

/-! Run the journal update. The physical address of each old tree is
its root. A newly issued inner certificate takes precedence over an
outer one; a tree without a new entry keeps its previous stamp. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {Y : Memory m p} {J : Journal Y} {S : Y.Stamps} {L : Expansion m p}
    {A : Wire} {c d : ℕ} {D : Sheet m}

noncomputable def slot (J : Journal Y) : ↥J.outer ↪ Fin m :=
  ⟨fun i => atRoot Y i.val, fun _ _ h => Subtype.ext (distinct_roots Y h)⟩

abbrev Found (J : Journal Y) := Jobs.Batch (slot J) (Choice p)

structure Mail (m p : ℕ) where
  before : Notes m p
  inner : Vector (Option (Receipt m p)) m
  requests : Tags m p

structure Holds (J : Journal Y) (x : Mail m p) : Prop where
  old : Coded Y.stamp x.before
  inner : ∀ i : J.inner, ∃ s, x.inner.get (atRoot Y i.val) = some s ∧ Protects (J.proofAt i) s
  free : ∀ i, i ∉ J.inner → x.inner.get (atRoot Y i) = none
  requests : Packed (slot J) J.test x.requests

variable {x : Mail m p}

def refresh (x : Mail m p) (f : Vector (Option (Choice p)) m) (i : Fin m) :
    Run (Note m p) :=
  .step (match x.inner.get i with
    | some t => .inner t
    | none => match x.requests.get i, f.get i with
      | some t, some q => .outer t.i t.j q.1 q.2 t.mode
      | _,_ => x.before.get i) 32

theorem writes (hx : Holds J x) (h : J.Proper) (f : Found J) (i : Y.nodes) :
    Matches (J.post h f.val i) (refresh x f.data (atRoot Y i)).val := by
  unfold Journal.post
  split
  · next hi =>
    obtain ⟨s,hs,hp⟩ := hx.inner ⟨i,hi⟩
    refine ⟨s,?_,hp⟩
    change x.inner.get (atRoot Y i) = some s at hs
    simp [refresh,hs,Run.step]
  · next hi =>
    simp only [refresh,hx.free i hi,Run.step]
    split
    · next hu =>
      let j : J.outer := ⟨i,hu⟩
      have hr : x.requests.get (atRoot Y i) = some (J.test j) :=
        hx.requests.atRoot j
      have hf : f.data.get (atRoot Y i) = some (f.val j) :=
        (Option.some_get (f.full j)).symm
      rw [hr,hf]
      exact rfl
    · next hu =>
      have hn : atRoot Y i ∉ Set.range (slot J) := by
        rintro ⟨j,hj⟩
        exact hu (distinct_roots Y (show atRoot Y j.val = atRoot Y i from hj) ▸ j.property)
      rw [hx.requests.absent _ hn]
      exact hx.old i

theorem posted (hx : Holds J x) (h : J.Proper) (f : Found J) :
    Post (fill (refresh x f.data)) (45*m+9) 0 (Coded (J.post h f.val)) := by
  have ht := fill_ok (f:=refresh x f.data)
    (P:=fun i v => v=(refresh x f.data i).val)
    (w:=32) (b:=0) (fun i => ⟨rfl,le_rfl,le_rfl⟩)
  exact (ht.imp fun y hy i => by rw [hy];exact writes hx h f i).mono
    (by unfold fillW;omega) le_rfl

end Exterior
end Rank2.UniformForest

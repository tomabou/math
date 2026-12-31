import Rank2.Large.Order
import Rank2.Large.PutMask
import Rank2.Large.History

/-! Build the exact masks of right rows and registered columns for a
single batch. The fixed block is a bitmap. A coordinate is in the cover
of that block precisely when its own short group list hits the bitmap.
Thus no union of groups is supplied as the result of a free lookup. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial.Request
open PutMask Run Finset Code
variable {m k a : ℕ} {I J C U B K : Type} {W : Wire} [Fintype I] [Online.Address I] [DecidableEq I]
  [Field K] [DecidableEq K] {h : K → ℕ} {x : W K}
  {p : Zones (Fin m)} {v : View m I J C U}

abbrev Indexing (m : ℕ) (I : Type) := Both (Map (Fin m)) (Both (Map (Fin m)) (Map I))
abbrev Bitmap (m : ℕ) (I : Type) := Both (Map (Line m)) (Map (AddrSet (Line m) I))

def prepare (D : Finset (Fin m)) (v : View m I J C U) : Code W (Indexing m I) :=
  .pair (PutMask.buildSet D) (.pair (PutMask.buildSet v.W) (PutMask.buildSet v.Y))

def input (D : Finset (Fin m)) (v : View m I J C U) :=
  (PutMask.bits D,PutMask.bits v.W,PutMask.bits v.Y)

theorem prepare_ok (D : Finset (Fin m)) (v : View m I J C U) (h : K → ℕ) (x : W K) :
    Meets ((prepare D v).run h x) (input D v)
      (m*6+(m*6+Fintype.card I*6)) 0 := by
  have hh := pair_meets (buildSet_ok D h x) (pair_meets (buildSet_ok v.W h x) (buildSet_ok v.Y h x))
  rw [Fintype.card_fin] at hh
  exact hh

def hit (p : Zones (Fin m)) (i : Line m) : Code (Indexing m I) Flag :=
  anyAllL (fun j => .atIdx .fst j) (Online.ordered (p.group i.1))

def join (p q : Code W Flag) : Code W Flag :=
  Tests.neg (Tests.both (Tests.neg p) (Tests.neg q))

def row (p : Zones (Fin m)) (i : Line m) : Code (Indexing m I) Flag :=
  join (hit p i) (.atIdx (.seq .snd .fst) i.1)

def register (p : Zones (Fin m)) : AddrSet (Line m) I → Code (Indexing m I) Flag
  | .inl i => row p i
  | .inr (.inl y) => .atIdx (.seq .snd .snd) y
  | .inr (.inr i) => hit p i

def compute (p : Zones (Fin m)) : Code (Indexing m I) (Bitmap m I) :=
  .pair (.tab (row p)) (.tab (register p))

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem shared (hp : p.Valid a) (D : Finset (Fin m)) (i : Fin m) :
    (∃ j ∈ (Online.ordered (p.group i)), j ∈ D) ↔ i ∈ p.cover D := by
  simp only [Online.mem_ordered,Zones.cover,mem_biUnion]
  exact ⟨fun ⟨j,hj,hd⟩ => ⟨j,hd,hp.flip hj⟩,fun ⟨j,hd,hj⟩ => ⟨j,hp.flip hj,hd⟩⟩

omit [Fintype I] [Online.Address I] in
theorem hit_ok (hp : v.p.Valid a) (D : Finset (Fin m)) (i : Line m) (h : K → ℕ) :
    Tests (hit (I:=I) v.p i) h (input D v) (i ∈ Site.covered v.p D) (a*4+1) 0 := by
  have hf : Meets ((Code.fst : Code (Indexing m I) _).run h (input D v))
      (PutMask.bits D) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have he := anyAllL_spec (read_ok hf) (Online.ordered (v.p.group i.1))
  rw [Online.length_ordered] at he
  refine (he.iff ((shared hp D i.1).trans (in_coords _ _).symm)).weaken ?_ le_rfl
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hp.size _)) _

omit [Fintype I] [Online.Address I] in
theorem row_ok (hp : v.p.Valid a) (D : Finset (Fin m)) (i : Line m) (h : K → ℕ) :
    Tests (row (I:=I) v.p i) h (input D v) (i ∈ Site.covered v.p D ∪ v.site.W) (a*4+11) 0 := by
  have hf : Meets ((Code.seq .snd .fst : Code (Indexing m I) _).run h (input D v))
      (PutMask.bits v.W) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh := ((hit_ok hp D i h).not.and (read_ok hf i.1).not).not
  refine hh.iff ?_
  rw [mem_union,View.site,in_coords]
  tauto

omit [Online.Address I] in
theorem register_ok (hp : v.p.Valid a) (D : Finset (Fin m))
    (i : AddrSet (Line m) I) (h : K → ℕ) :
    Tests (register v.p i) h (input D v)
      (i ∈ active (Site.covered v.p D) v.site.W v.site.Y) (a*4+11) 0 := by
  rcases i with i | i | i
  · simpa [active,register] using row_ok hp D i h
  · have hf : Meets ((Code.seq .snd .snd : Code (Indexing m I) _).run h (input D v))
        (PutMask.bits v.Y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    simpa [active,register,View.site] using
      (read_ok hf i).weaken (w' := a*4+11) (by omega) le_rfl
  · simpa [active,register] using
      (hit_ok hp D i h).weaken (w' := a*4+11) (by omega) le_rfl

def cost (m n a : ℕ) := (m*6+(m*6+n*6)) +
    (Fintype.card (Line m)*(a*4+13)+(Fintype.card (Line m)+(n+Fintype.card (Line m)))*(a*4+13))

theorem compute_ok (hp : v.p.Valid a) (b : Batches m B k) (j : B) (h : K → ℕ) (x : W K) :
    Meets (((prepare (b.block j) v).seq (compute (I:=I) v.p)).run h x)
      (PutMask.bits (b.right v.p v.site j),PutMask.bits (b.registry v.p v.site j))
      (cost m (Fintype.card I) a) 0 := by
  have hr := Code.tab_meets (fun i => decide_ok (row_ok hp (b.block j) i h))
  have hs := Code.tab_meets (fun i => decide_ok (register_ok hp (b.block j) i h))
  rw [show Fintype.card (AddrSet (Line m) I) =
      Fintype.card (Line m)+(Fintype.card I+Fintype.card (Line m))
      by simp [AddrSet]] at hs
  exact seq_meets (prepare_ok (b.block j) v h x) (pair_meets hr hs)

end Rank2.Large.Trial.Request

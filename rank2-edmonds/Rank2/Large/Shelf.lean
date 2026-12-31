import Rank2.Large.Layer

/-! State and amortized accounting at one level. The subspace itself
is proof data, while the numerical projections and tapes are exactly
the handles threaded through the programs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Cache Residual Bank

structure Shelf (B U K : Type) [Field K] (m s : ℕ) where
  V : Submodule K (Line m → K)
  J : B → Finset (Line m)
  tapes : B → Cache.Data (Line m) U K s
  chart : Matrix (Line m) (Line m) K

namespace Shelf
variable {B U K : Type} [Field K] [Fintype B] [Fintype U]
  {m s N b t a : ℕ} {p q : Zones (Fin m)}
  {x y z : Shelf B U K m s} {S S' S'' : B → Finset U}
  {A : Matrix (Line m) U K} {g : Gauge K}

def tape (x : Shelf B U K m s) : Layer B U m s K := (sheet x.tapes,x.chart)

def Ready (x : Shelf B U K m s) (g : Gauge K) (N b : ℕ)
    (A : Matrix (Line m) U K) (p : Zones (Fin m)) (S : B → Finset U) :=
  Sound g N b A p x.V S x.J x.tapes x.chart

structure Grows (x y : Shelf B U K m s) : Prop where
  sub : x.V ≤ y.V
  keep : ∀ k, x.J k ⊆ y.J k

omit [Fintype B] [Fintype U] in
theorem Grows.refl (x : Shelf B U K m s) : Grows x x := ⟨le_rfl,fun _ _ h => h⟩

omit [Fintype B] [Fintype U] in
theorem Grows.trans (h : Grows x y) (h' : Grows y z) : Grows x z :=
  ⟨h.sub.trans h'.sub,fun k => (h.keep k).trans (h'.keep k)⟩

omit [Fintype B] [Fintype U] in
theorem Ready.later (h : x.Ready g N b A p S) (hq : p.Later q) :
    x.Ready g N b A q S := Sound.later h hq

def tally (N t a : ℕ) (S S' : B → Finset U) (x y : Shelf B U K m s) :=
  fee N s t (a*2) 4 (finrank K x.V) (finrank K y.V) S S' x.J y.J

omit [Fintype U] in
theorem tally_zero (N t a : ℕ) (S : B → Finset U) (x : Shelf B U K m s) :
    tally N t a S S x x = 0 := fee_self ..

omit [Fintype U] in
theorem tally_join (N t a : ℕ) (hxy : Grows x y) (hyz : Grows y z)
    (hs : ∀ i, S i ⊆ S' i) (hs' : ∀ i, S' i ⊆ S'' i) :
    tally N t a S S' x y + tally N t a S' S'' y z = tally N t a S S'' x z :=
  fee_join _ _ _ _ _ (Submodule.finrank_mono hxy.sub) (Submodule.finrank_mono hyz.sub)
    hs hs' hxy.keep hyz.keep

omit [Fintype U] in
theorem tally_chain (N t a : ℕ) (S : B → Finset U) (hxy : Grows x y) (hyz : Grows y z) :
    tally N t a S S x y + tally N t a S S y z = tally N t a S S x z :=
  tally_join _ _ _ hxy hyz (fun _ _ h => h) (fun _ _ h => h)

theorem tally_le (hi : Fintype.card U ≤ N) (hm : m*2 ≤ N) :
    tally N t a S S' x y ≤ Fintype.card B * Bank.cap N s t (a*2) 4 := by
  apply fee_cap _ hi ((line_size m).le.trans hm)
  exact (Submodule.finrank_le _).trans (by rw [Module.finrank_pi,line_size]; exact hm)

end Shelf
end Rank2.Large

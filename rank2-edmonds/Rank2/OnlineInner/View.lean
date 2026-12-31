import Rank2.OnlineInner.Dense

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Bridge
variable {m d k L c a b : ℕ} {A B : Wire}


@[macro_inline] def tripleEC {r i j : SiteAddr A m} {v : ℕ}
    (hr : EC r permit a) (hi : EC i permit b) (hj : EC j permit v) (k : Fin 3) :
    EC (![r,i,j] k : SiteAddr A m) permit (a+b+v) := by
  refine Fin.cases (hr.up (by omega)) (fun x => ?_) k
  refine Fin.cases (hi.up (by omega)) (fun y => ?_) x
  exact Fin.cases (hj.up (by omega)) (fun x => Fin.elim0 x) y

@[noinline,nospecialize] def locateAt (g : Guard (Code A (Layout m) × (Fin 3 → SiteAddr A m)))
    (e : EC g.spec.1 permit a) (f : ∀ i, EC (g.spec.2 i) permit b) (p : Ax 3)
    (h : a+b+4 ≤ permit) : EC (Read.locate g.spec.1 g.spec.2 p) permit 0 := by
  cases p with
  | none => exact EC.addr none (by decide)
  | some j => exact (e.read (f j.1) (by omega)).read (EC.addr j.2 (by decide)) (by decide)

@[macro_inline] def locateEC {l : Code A (Layout m)} {σ : Fin 3 → SiteAddr A m}
    (e : EC l permit a) (f : ∀ i, EC (σ i) permit b) (p : Ax 3)
    (h : a+b+4 ≤ permit) : EC (Read.locate l σ p) permit 0 :=
  Guard.call (P:=fun v : Code A (Layout m) × (Fin 3 → SiteAddr A m) =>
    EC v.1 permit a → (∀ i, EC (v.2 i) permit b) → EC (Read.locate v.1 v.2 p) permit 0)
    (fun g a b => locateAt g a b p h) (l,σ) e f

@[macro_inline] def partEC {l : Code A (Layout m)} {σ : Fin 3 → SiteAddr A m}
    {F : Code A (Ledger m k)} {u : ℕ}
    (p : EC F permit u) (e : EC l permit a) (f : ∀ i, EC (σ i) permit b)
    (h₁ : a+b+4 ≤ permit) (h₂ : u+32 ≤ permit) :
    EC (Read.part (Book.read F) l σ) permit 16 := by
  emit_ec [p,e,f,@readEC,@locateEC]

@[macro_inline] def chartEC {l : Code A (Layout m)} {r i j : SiteAddr A m}
    {F : Code A (Ledger m k)} {u x y : ℕ}
    (p : EC F permit u) (e : EC l permit a)
    (hr : EC r permit b) (hi : EC i permit x) (hj : EC j permit y)
    (h₁ : a+b+x+y+4 ≤ permit) (h₂ : u+32 ≤ permit) :
    EC (Read.chart (Book.read F) l r i j) permit 16 :=
  partEC p e (fun k => tripleEC hr hi hj k) (by omega) h₂

@[macro_inline] def edgeEC {P : Code A (Bridge.Storage d m k)}
    (e : EC P permit a) (r i : Fin m) (h : a+64 ≤ permit) :
    EC ((Bridge.Storage.view P).edge r i) permit 16 := by
  unfold View.edge Bridge.Storage.view
  dsimp only
  emit_ec [e,@chartEC]

@[macro_inline] def siteEC {P : Code A (Bridge.Storage d m k)}
    (e : EC P permit a) (r : Fin m) (h : a+64 ≤ permit) :
    EC ((Bridge.Storage.view P).site r) permit 16 := by
  unfold View.site Bridge.Storage.view
  dsimp only
  emit_ec [e,@chartEC]

@[macro_inline] def payloadEC {P : Code A (Bridge.Storage d m k)}
    (e : EC P permit a) (r : Fin m) (i : Option (Fin m)) (h : a+64 ≤ permit) :
    EC ((Bridge.Storage.view P).payload r i) permit 32 := by
  cases i <;> rw [View.payload] <;> emit_ec [e,@edgeEC,@siteEC]

end Rank2.OnlineInner

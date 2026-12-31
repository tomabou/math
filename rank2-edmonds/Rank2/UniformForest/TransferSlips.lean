import Rank2.UniformForest.Slips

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

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

namespace Ports

variable {z₂ : Bank A (Line m) (Line m)}

variable {routes : Routes Y}


abbrev Batch (routes : Routes Y) :=
  Parallel.Filled (site routes) keepSlip

noncomputable def results (u : Batch routes) : Archive.Receipts routes :=
  fun i j => u.view ⟨i,j⟩

abbrev fee (m : ℕ) := m*m*24+51*(m*m)+16+2+1

@[macro_inline] def tile (t : Positions Y) (v : Chart s c b)
    (d : Quotas Y (counts t)) (hc : 2*b+528 ≤ c) :
    Parallel.Tile (fun i : Route (counts t) =>
      (Archive.atRoute s (positions t) i.1 i.2.val).attempt)
      (cut v.layout d) c 22 := by
  intro j hj
  let q := record t (left v.layout j (active v.layout d j hj))
      (right v.layout j (active v.layout d j hj))
      (cut v.layout d j hj).2.property v hc
  have he : ∀ α : Type, (Option.map (id : α → α)) = id := by
    intro α
    funext x
    cases x <;> rfl
  have hh := attempted q
  rw [he] at hh
  exact hh

@[macro_inline] def routePattern (t : Positions Y) (v : Chart s c b)
    (d : Quotas Y (counts t)) (hc : 2*b+528 ≤ c) : Marks.Pattern A (m*m) (Option (Bare m p)) where
  step h x j := if hj : allowed v.layout d j then
      let r := (tile t v d hc j hj).run h x
      ⟨r.val.map (fun z => ⟨z.arm,z.memo.u,z.memo.v,z.memo.full,z.memo.part⟩),
        r.work+384,r.peak⟩
    else .step none 128
  same := (Parallel.parallel (fun i : Route (counts t) => Option.map (keepSlip i)) none
            (tile t v d hc)).same

@[macro_inline] def transfer (t : Positions Y) (v : Chart s c b)
    (d : Quotas Y (counts t)) (hc : 2*b+528 ≤ c) :
    FF' (Archive.sendAt s (positions t) (counts t)) results c (fee m) := by
  unfold Archive.sendAt
  have hi : ∀ i : Route (counts t), Function.Injective (Option.map (keepSlip i)) := by
    intro i x y h
    cases x <;> cases y <;> simp [keep_inj i |>.eq_iff] at h ⊢
    exact h
  have ht : Parallel.Ready (routePattern t v d hc)
      (fun i : Route (counts t) =>
        (Archive.atRoute s (positions t) i.1 i.2.val).attempt)
      (site (counts t)) (fun i => Option.map (keepSlip i)) none c 23 :=
    Parallel.tiles hi none (tile t v d hc) (uses v.layout d) (sits v.layout d)
  refine (ht.assured (uses v.layout d)).bind (b':=2) ?_
  exact fun u => FF'.label (view:=results) u

end Ports
end Queue
end Rank2.UniformForest

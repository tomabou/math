import Rank2.UniformForest.Direct
import Rank2.UniformForest.Find

/-! Parallel requests for entering vertices and escaping roots, with
a final gather to dense answer tables. -/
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

variable [Fintype I] [DecidableEq I]


abbrev StartTable (m p : ℕ) := Direct.Boxes m (Option (Entrance m p))
abbrev EndTable (Y : Memory m p) :=
  Jobs.Batch (Reader.positions Y) (Option (Ray m p))

@[macro_inline] def starts (t : Chart s c b) (a : Columns e) (v : Entries book)
    (h : ∀ i j, EC (z₁ i j) c w) (hc : 2*b+w+528 ≤ c) :
    FF' (Reserve.starts s book e z₁)
      (Jobs.Batch.val (σ:=Direct.spot m)) c (m*30+51*m+16) :=
  Direct.together (view:=fun _ => id) (F:=Reserve.find s book e z₁)
    (fun i => find t a v h hc i)

@[macro_inline] def reports (t : Chart s c b) (a : Columns e)
    (v : Rays W₀) (d : Flags Y U) (p₀ : Panels Y U R c w)
    (h : ∀ i j, EC (z₁ i j) c w) (x : ∀ i, EC (a₁ i ()) c k)
    (hc : 2*b+k+w+528 ≤ c) :
    FF' (Flow.assured (Reserve.respondOn H book s e a₁ z₁ R U W₀))
      (Jobs.Batch.val (σ:=Reader.positions Y)) c (m*27+51*m+16) :=
  t.layout.sweep (G:=Reserve.respondOn H book s e a₁ z₁ R U W₀)
    (fun o => respond t a v d p₀ h x hc o)

def flatten (v : Vector (Option (Option α)) m) : Run (Vector (Option α) m) :=
  fill fun i => Run.step (v.get i).join 16

omit [Fintype I] [DecidableEq I] in
theorem flattened {σ : I ↪ Fin m} (v : Jobs.Batch σ (Option α)) (i : I) :
    (flatten v.data).val.get (σ i) = v.val i := by
  unfold flatten
  rw [Measure.value]
  exact (show ∀ x : Option (Option α), ∀ h : x.isSome,
    x.join = x.get h from by rintro (_|x) h; contradiction; rfl) _ (v.full i)

@[macro_inline] def pack (a : StartTable m p) (v : EndTable Y) : Run (Vote m p) :=
  pass (flatten a.data) fun x => pass (flatten v.data) fun y =>
    .step ⟨x,y⟩ 32

theorem packed (a : StartTable m p) (v : EndTable Y) :
    Post (pack a v) (128*m+64) 0 (fun d =>
      d.view Y = Reserve.vote Y a.val v.val) := by
  have ht (α : Type) (z : Vector (Option (Option α)) m) :
      Post (flatten z) (fillW m 16) 0 (fun _ => True) :=
    (fill_ok (f:=fun i => Run.step (z.get i).join 16) (P:=fun _ _ => True)
      (fun _ => ⟨trivial,le_rfl,le_rfl⟩)).imp (by simp)

  have ha := ht _ a.data
  have hv := ht _ v.data
  refine ⟨?_,?_,?_⟩
  · change Reserve.vote Y _ _ = _
    congr 1
    · exact funext (flattened a)
    · exact funext (flattened v)
  · have h₁ := ha.work
    have h₂ := hv.work
    unfold fillW at *
    change (flatten a.data).work+4+((flatten v.data).work+4+32) ≤ _
    omega
  · change max (flatten a.data).peak (max (flatten v.data).peak 0) ≤ 0
    exact max_le ha.peak (max_le hv.peak le_rfl)

end Queue
end Rank2.UniformForest

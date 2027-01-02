import NR15.Flag.MixUid
import NR15.Flag.MixCanopy
/-! Numerical listings for complete local cut registries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b b₁ : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

open Ordered Bundle Weave Crossing
variable {s : Fin N → ℤ} {uid : Fin N → ℕ} {Z : Beam.Surface F N}
    {d : Mem (Pulse.Event F)} {X : Mem Bundle.Packet} {z w w₀ : Mem ℕ}
    {Y : Lace.Vectors F N}


theorem consistent.union (p : consistent P) (q : consistent Q)
    (h : Records a P) (e : Away Q a) : consistent (P ⊔ Q) := by
  rintro c f i u v (l|l) (r|r)
  · exact p _ _ _ _ _ l r
  · exact (e _ _ _ r _ (h.here l)).elim
  · exact (e _ _ _ l _ (h.here r)).elim
  exact q _ _ _ _ _ l r

def owners (a : Shelf) (t : ℕ) (X : Mem Bundle.Packet) :=
  union a (Pack.shelf (t,X))

theorem owners_orderly : Orderly (owners a t X) := union_orderly

theorem owners_records
    (h : ∀ c, Beam.Lists uid s c Z.dom (get a c)) :
    Records (owners a t X) (physical s uid Z ⊔ cabinet X Y t) :=
  (physical_records h).union Pack.recorded

theorem owners_indexed
    (h : ∀ c, Beam.Lists uid s c Z.dom (get a c))
    (fresh : ∀ j ∈ saved X false t, ∀ i ∈ Z.dom, uid i ≠ j)
    (p : permanent X n) (a₀ : Track d true n X z w)
    (b₀ : Track d false n X z w₀) (l : t ≤ n) :
    Indexed (owners a t X) (physical s uid Z ⊔ cabinet X Y t) := by
  apply (owners_records h).indexed
  refine (physical_consistent (h false).unique).union
    (cabinet_consistent p a₀ b₀ l) (physical_records h) ?_
  rintro c j _ ⟨u,rfl⟩ e y
  obtain ⟨i,r⟩ := (h e).named j y
  have w : i ∈ Z.dom := (((h e).covered _).mp (by rw [r];exact y)).1
  obtain ⟨k,b,v⟩ := mem_saved.mp u
  exact fresh j (saved_at b (all_wanted v)) i w r

theorem cabinet_size (a : Track d c n X z w)
    (h : t ≤ n) : (get (Pack.shelf (t,X)) c).1 ≤ Weave.limit X c w 0 t := by
  have p : simple (get (Pack.shelf (t,X)) c) := classify_orderly _
  have e : Tile.names (get (Pack.shelf (t,X)) c) = saved X c t :=
    Finset.ext fun i => Pack.name (t,X)
  rw [← p.card,e]
  exact a.size h

theorem owners_size (b : Track d c n X z w)
    (h : t ≤ n) :
    (get (owners a t X) c).1 ≤ (get a c).1 + Weave.limit X c w 0 t := by
  rw [owners,at_union]
  exact together_size.trans (Nat.add_le_add_left (cabinet_size b h) _)

variable {p₀ : ι → Pack} {M : ι → Mem ℕ} {m₀ : ι → Ids} {C : ι → Shelf}
theorem paid_reindex (h₀ : Budget T) (u : ∀ i, ((m₀ i).1:ℝ) ≤ T i) :
    Paid F (fun i => (M i,m₀ i)) (fun i => applyIds (M i) (m₀ i)) T := by
  have f := (Fixed.var (F:=F) (X:=Mem ℕ × Ids)).snd.fst
  exact (f.paid _ h₀).pair (f.payTab (Fixed.num 0)
    (Fixed.var.fst.fst.get (Fixed.var.fst.snd.snd.get Fixed.var.snd)) _ h₀ u)

theorem paid_rekey (h₀ : Budget T) (u : ∀ i c, ((get (C i) c).1:ℝ) ≤ T i) :
    Paid F (fun i => (M i,C i)) (fun i => rekey (M i) (C i)) T := by
  have p := (Fixed.var (X:=Mem ℕ × Shelf) (F:=F)).paid (fun i => (M i,C i)) h₀
  exact ((p.fst.pair p.snd.fst).seq (paid_reindex h₀ (fun i => u i false))).pair
    ((p.fst.pair p.snd.snd).seq (paid_reindex h₀ (fun i => u i true)))

end NR15.Flag.Aux.Mix

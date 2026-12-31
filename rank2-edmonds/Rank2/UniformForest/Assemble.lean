import Rank2.UniformForest.Batch
import Rank2.UniformForest.Chief

/-! One job for each newly formed component. The old-root read is
needed even under a fresh representative. -/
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


variable {y : Directory m}

theorem qualify (hy : Directory.Table P y) (z : Fin m) (hz : y.here z = true) :
    P.D z = true ∧ Graph.first P.plan.link z := by
  obtain ⟨v, rfl⟩ := (Directory.here_iff hy z).mp hz
  exact v.property

@[macro_inline] def lookup (hy : Directory.Table P y) (z : Fin m) : Option P.Nodes :=
  if h : y.here z then some ⟨z,qualify hy z h⟩ else none

theorem checked (hy : Directory.Table P y) : Marks.Checked (index P) (lookup hy) := by
  intro v i
  rw [lookup]
  split
  · rw [Option.some.injEq,Subtype.ext_iff]
    rfl
  · rename_i h
    exact iff_of_false (by simp) (fun he =>
      h ((Directory.here_iff hy v).mpr ⟨i,he.symm⟩))

variable {j : ℕ} {L : Draft.Families A H.draft}

abbrev Active (L : Draft.Families A H.draft) (c w : ℕ) :=
  ∀ i, H.draft.available i → ∀ v, EC (L i v ()) c w

noncomputable def job (H : Draft.Shape J) (q : Circuit.Reader A (Key m (Channel p) Unit))
    (f : I → Fin p) (r : Bank A (Line m) I)
    (L : Draft.Families A H.draft) (i : H.draft.Nodes) :=
  if H.draft.openForTests i then
    Challenge.examine (H.draft.legal.graph.partition.inside i) (H.draft.tree i)
      H.spot q f r (L i)
  else Flow.label .pass

@[macro_inline] def item (ha : Active (H:=H) L c w)
    (t : Reader q c j) (v : Activation.Inlet f r c b) (hc : 24+b+w ≤ c)
    (hd : Describes D Y) (hx : x.Model H.spot) (hf : Decoded H.draft F)
    (hy : Directory.Table H.draft y) (i : H.draft.Nodes) :
    Marks (job H q f r L i) view c 9 := by
  unfold job
  rw [← enabled_eq hf]
  apply Marks.whenTrue (t:=enabled F i.val)
  · intro h
    rw [ite_eq_left h]
    rw [enabled_eq hf] at h
    exact examine (ha i ((H.draft.tests_iff i).mp h)) t v hc
      (Directory.fits hy i) (H.draft.legal.graph.partition.inside i) hx (inherited_eq hd hf i)
  · intro h
    rw [ite_eq_right h]
    exact Marks.atom (idle _ _) rfl (by decide)

abbrev Bundle (P : Draft J) :=
  Marks.VectorAt (index P) (fun i => Supports (p:=p) (P.shape i)) .pass

noncomputable def translate (z : Bundle P) (i : P.Nodes) := view (z.atJob i)

open scoped Classical in
@[macro_inline] def collected (ha : Active (H:=H) L c w)
    (t : Reader q c j) (v : Activation.Inlet f r c b) (hc : 24+b+w ≤ c)
    (hd : Describes D Y) (hx : x.Model H.spot) (hf : Decoded H.draft F)
    (hy : Directory.Table H.draft y) :
    Marks (Draft.review H q f r L) (translate (P:=H.draft)) c (m*11+1) :=
  Marks.complete (Tag.pass : Tag m p) (jobs:=job H q f r L)
    (draw:=fun i => view (B:=H.draft.shape i) (p:=p)) (item ha t v hc hd hx hf hy) (checked hy)

end Screening
end Rank2.UniformForest

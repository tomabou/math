import FastLDMI.Audit.Signed.Tax
import FastLDMI.Blocking.Postorder
import FastLDMI.HI.Code.Main

/-! # End-to-end bounds for the shortest search to blocking price handoff -/
open LDMI Finset
namespace FastLDMI.Audit.Signed
open HI HI.Frozen Blocking.Emit Blocking.Regions

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K]
    {F : Frozen T I R K} {M : Mat (Axes T I) K}
    {z : Schedule T I R} {w : Victory T I}

structure TableBounds (F : Frozen T I R K) (d : ℕ) (v : Axis (V T I R)) : Prop where
  small : d ≤ Fintype.card I
  input : Box F.p (2*(d:ℤ)+1)
  sums : ∀ x k s, List.Sublist s F.cuts →
    0 ≤ (taxes x k (s.map tagged)).value ∧ (taxes x k (s.map tagged)).value ≤ d
  difference : ∀ x k, 0 ≤ (d:ℤ) - (taxes x k (F.cuts.map tagged)).value ∧
    (d:ℤ) - (taxes x k (F.cuts.map tagged)).value ≤ d
  table : (priceSheet v d F.p (F.cuts.map tagged)).value = base F d
  budget : (priceSheet v d F.p (F.cuts.map tagged)).cost ≤ 40*(v.len+1)^2
  output : Box (priceSheet v d F.p (F.cuts.map tagged)).value (3*(d:ℤ)+3)

theorem handoff (room : 2 * Fintype.card I < Fintype.card R) (a : Alt M)
    (r : z.shortest M = some (w,F)) (v : Axis (V T I R)) :
    TableBounds F w.distance v := by
  obtain ⟨k,u,p⟩ := shell_prices room a r
  have h := z.certified room a
  rw [r] at h
  obtain ⟨_,_,g⟩ := h
  obtain ⟨e,t⟩ := priceSheet_spec v F w.distance ((cut_limit u g).trans v.length_eq.ge)
  refine ⟨k,p,fun x k _ s => tax u x k s,?_,e,t,?_⟩
  · intro x k
    have y := tax u x k (List.Sublist.refl F.cuts)
    omega
  intro x
  rw [e,← (base_spec F w.distance x).1]
  exact (emitted u p x).2.2.2

theorem blocking (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]
    (room : 2 * Fintype.card I < Fintype.card R) :
    ∃ t, HI.Code.Run z K z.shortest t ∧
    ∀ M : Mat (Axes T I) K, Alt M → Certified M (z.shortest M) ∧
      t M ≤ 36000000 * (HI.size T I R)^2 ∧
      ∀ w F, z.shortest M = some (w,F) → ∀ v, TableBounds F w.distance v := by
  obtain ⟨t,r,h⟩ := HI.Code.runtime z K room
  exact ⟨t,r,fun M a => ⟨(h M a).1,(h M a).2,fun _ _ e => handoff room a e⟩⟩

end FastLDMI.Audit.Signed

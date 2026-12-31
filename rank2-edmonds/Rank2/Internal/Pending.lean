import Rank2.Internal.Refine

/-! An external vertex successfully checked at a pivot never needs
to be kept individually. The old pivot alone represents every
checked vertex, even after restricting the rows to an arbitrary
subpart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A} {p : Priority G}
    {P S X Y : Set V} {i z w v x y : V}

structure Pending (G : Web V A) (P X : Set V) : Prop where
  external : X ⊆ Pᶜ
  represent : ∀ S ⊆ P, ∀ i ∈ S, ∀ z, G.Across i z S X → G.Across i z S Pᶜ

def AllFit (G : Web V A) (i z : V) (P : Set V) (w : V) :=
  ∀ v ∈ P, G.Fits i z v w

def remain (P X S : Set V) (z : V) : Set V := insert z (X ∪ (P \ S))

namespace Pending

theorem start (G : Web V A) (P : Set V) : Pending G P Pᶜ :=
  ⟨Set.Subset.rfl,fun _ _ _ _ _ h => h⟩

theorem from_split (hs : G.Split P) (hp : p.Base i z P) : Pending G P {z} := by
  refine ⟨Set.singleton_subset_iff.mpr hp.outside,?_⟩
  intro S hS x hx y h u hu w hw
  exact (hs i hp.mem z hp.outside hp.edge u (hS hu) w hw).extend
    (hs i hp.mem z hp.outside hp.edge x (hS hx) w hw) (h _ hu _ rfl)

theorem next (hx : Pending G P X) (hz : z ∉ P) (hs : S ⊆ P) :
    Pending G S (remain P X S z) := by
  constructor
  · rintro v (rfl|h|h)
    · exact fun h => hz (hs h)
    · exact fun hv => hx.external h (hs hv)
    · exact h.2
  · intro U hu i hi z' h u huv w hw
    by_cases hp : w ∈ P
    · exact h _ huv _ (.inr (.inr ⟨hp,hw⟩))
    · exact hx.represent U (hu.trans hs) i hi z'
        (fun v hv t ht => h v hv t (.inr (.inl ht))) u huv w hp

theorem split (hx : Pending G P X) (hp : p.Base i z P)
    (hh : ∀ w ∈ X, AllFit G i z P w) : G.Split P :=
  (hx.represent P Set.Subset.rfl i hp.mem z (fun u hu w hw => hh w hw u hu)).between hp.edge

theorem enlarge (hx : Pending G P X) (hs : X ⊆ Y) (hy : Y ⊆ Pᶜ) :
    Pending G P Y :=
  ⟨hy,fun S hS u hu w h => hx.represent S hS u hu w (h.mono Set.Subset.rfl hs)⟩

theorem attach (hx : Pending G P X) (hz : z ∉ P) : Pending G P (insert z X) :=
  hx.enlarge (Set.subset_insert z X) (Set.insert_subset hz hx.external)

theorem checked (hx : Pending G P (insert z X))
    (hh : ∀ w ∈ X, w ∉ Y → AllFit G i z P w) (hy : Y ⊆ X) :
    Pending G P (insert z Y) := by
  refine ⟨(Set.insert_subset_insert hy).trans hx.external,?_⟩
  intro S hS u hu t h
  apply hx.represent S hS u hu t
  intro v hv w hw
  by_cases hw' : w ∈ insert z Y
  · exact h _ hv _ hw'
  have hn : w ∈ X := hw.resolve_left (fun he => hw' (.inl he))
  have hf := hh w hn (fun hy => hw' (.inr hy))
  exact (hf v (hS hv)).extend (hf u (hS hu)) (h _ hv _ (.inl rfl))

theorem done (hx : Pending G P {z}) (hp : p.Base i z P) : G.Split P := by
  apply hx.split hp
  rintro w rfl v _
  exact Web.fits_col hp.edge _

theorem child (hx : Pending G P (insert z X)) (hs : S ⊆ P) :
    Pending G S (remain P X S z) := by
  have hz : z ∉ P := hx.external (.inl rfl)
  simpa only [remain,Set.insert_union,Set.insert_idem] using hx.next hz hs

end Pending
end Rank2.Internal.Cut


import Rank2.Forest.ExposureSpan

/-! One dense pass retains a directed tree of failed pivot
equations. Every proper cut containing its two row roots
has a crossing arc from the tree. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


structure Net (x r y : Fin m) where
  arcs : Finset (PairAt m)
  size : arcs.card ≤ m
  linked : Reaches {r}ᶜ {x,y} (Graph arcs)

def Net.Live (N : Net x r y) (W : Cells m K) :=
  ∀ ⦃i j⦄, (i,j) ∈ N.arcs → Tag.trueAt W (.arc x r i j)

def arcList (x r : Fin m) : PairAt m → Tag m :=
  fun p => .arc x r p.1 p.2

theorem Net.exist (hd : Alternates W ∧ Crosses W) (he : Edge W x r)
    (hxy : x ≠ y) (hyr : y ≠ r) {v : PairAt m → Bool}
    (hv : allAnswers (arcList x r) v K W) :
    ∃ N : Net x r y, ∀ p ∈ N.arcs, v p = true := by
  have hr : Reaches {r}ᶜ {x,y} (fun i j => v (i,j) = true) := by
    intro T ht ha hne
    have hx := ha (show x ∈ ({x,y} : Set (Fin m)) by simp)
    have hy := ha (show y ∈ ({x,y} : Set (Fin m)) by simp)
    have hr : r ∉ T := fun h => (ht h) rfl
    have hT : Tᶜ.Nontrivial := by
      by_contra hm
      have hh := Set.not_nontrivial_iff.mp hm
      exact hne (Set.Subset.antisymm ht (fun i hi => by
        by_contra hj
        exact hi (hh (show i ∈ Tᶜ from hj) hr)))
    obtain ⟨u,hu,t,ht,h⟩ := hd.2 he T hx hr ⟨x,hx,y,hy,hxy⟩ hT
    have htr : t ≠ r := by
      rintro rfl
      exact h (Web.fits_col (G := web W hd.1) he u)
    exact ⟨u,hu,t,⟨htr,ht⟩,(hv (u,t)).mpr ⟨he,h⟩⟩
  have hxr : x ≠ r := by
    rintro rfl
    exact he (hd.1.diag _)
  obtain ⟨S,hS,hl,hp⟩ := sparse hr
    (Set.insert_subset hxr (Set.singleton_subset_iff.mpr hyr))
  exact ⟨⟨S,hS,hl⟩,fun ⟨i,j⟩ h => (hp i j h).2.2⟩

def openNet (N : Net x r y) : Claim m := fun _ _ W => N.Live W

theorem Rules.network (h : Rules G q) (x r y : Fin m)
    (he : ∀ {K : Type} [Field K] {W : Cells m K}, P K W → Edge W x r ∧ x ≠ y ∧ y ≠ r)
    (hk : ∀ N : Net x r y, q i b (add P (openNet N))) :
    q i (m*m+(m*m+b)) P := by
  apply h.all
  have eq : Fintype.card (PairAt m) = m*m := by simp [PairAt]
  rw [← eq]
  apply h.inspect (arcList x r)
  intro v
  by_cases hs : ∃ N : Net x r y, ∀ p ∈ N.arcs, v p = true
  · obtain ⟨N,hN⟩ := hs
    exact h.infer (fun e => ⟨e.1.1,fun {u t} h => (e.2 (u,t)).mp (hN _ h)⟩) (hk N)
  exact h.impossible x (fun e =>
    let h' := he e.1.1
    hs (Net.exist e.1.2 h'.1 h'.2.1 h'.2.2 e.2))

theorem Net.cross (N : Net x r y) (hx : x ∈ X) (hy : y ∈ X) (hr : r ∉ X)
    (hne : X ≠ {r}ᶜ) :
    ∃ u ∈ X, ∃ t ∉ X, t ≠ r ∧ (u,t) ∈ N.arcs := by
  have ht : X ⊆ {r}ᶜ := fun i h e => hr ((show i = r from e) ▸ h)
  obtain ⟨u,hu,t,ht,ha⟩ := N.linked _ ht (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)) hne
  exact ⟨u,hu,t,ht.2,ht.1,ha⟩

end Rank2.Expose.Play


import NR53.TrailCard

/-! Erasing external contacts before compiling the compressed
certificate leaves all within-star principal forms unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Sector
open NR53 NR53.Phys NR53.Front NR53.Skew Classical Matrix Finset
variable {F : Type} [Field F] {n : ℕ} {p s : Fin n → ℤ}
  {h : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u : Fin n → Fin n → F}

theorem replace (t : Tree A root h j L u) (e : ∀ i ∈ L, ∀ k ∈ L, C i k = A i k) :
    Tree C root h j L u := by
  induction t with
  | leaf y w b m l => exact .leaf y w b (fun i r k s => (e i r k s).trans (m i r k s)) l
  | node y w l b _ m g ih =>
    exact .node y w l b (fun i r => ih i r fun j p k q => e j (l i r p) k (l i r q))
      (fun i r k s t => (e i r k s).trans (m i r k s t)) g

def inside (a : Fin n → Fin n) (A : Matrix (Fin n) (Fin n) F) :=
  Matrix.of fun i k => if a i = a k then A i k else 0

theorem inner (m : Settlement A root s p h a B u) :
    Settlement (inside a A) root s p h a 0 u := by
  refine ⟨⟨m.view.fixed,?_,?_⟩,m.sign,m.shelf,m.valid,Alt.zero,fun _ _ _ => rfl⟩
  · intro i e
    exact replace (m.view.trees i e) fun _ s _ r => ite_eq_left (Eq.trans s (Eq.symm r))
  intro i k e
  simp [inside,e]

theorem compile {g : Fin n → Bool} (r : Bands.parts g h a) (q : Reader.Binary root)
    (f : Bands.Matches g s root) (m : Settlement A root s p h a B u) :
    Bands.Compiled (inside a A) root g s p h a 0 :=
  Bands.compile r q f (inner m)

end NR15.Tier.Sector

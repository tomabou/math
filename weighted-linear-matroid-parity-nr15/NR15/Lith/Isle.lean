import NR53.UncutBasis
import NR15.Lith.Columns
import NR53.BranchOpen
import NR15.Lith.Contact
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset Matrix NR53.Phys
open NR53.Front NR53.Phys.Reader NR53.Branched.Refill
variable {F : Type} [Field F] [DecidableEq F] {n o m k : ℕ}
  {x : Refill.File F} {r : Bool} {i j : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root g : Fin n → Fin n} {h : Fin n → Pile F}
  {C N : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
variable {G : Fin n → FamilyOut F (Fin n)} {f d : Ext F (Fin n → F) →ₗ[F] F}
  {X Y Z : List (Fin n)} {a b : Fin n → F}


structure Isle (x : Refill.File F) (root : Fin n → Fin n) (C : Matrix (Fin n) (Fin n) F)
    (f : Ext F (Fin n → F) →ₗ[F] F)
    (k : ℕ) (L : Set (Fin n)) (j : Fin n) (D : Plate F n) (v : Fin n → Fin n → F) : Prop where
  held : j ∈ L
  head : ∀ i ∈ L, (x.cell i.val (k+1)).1 = j.val
  points : D.Points (x.pile n (k+1)) L
  legal : ∃ P, D.Inside (tones n x.rows) j L P
  past : ∀ i ∈ L, TrueDepth (D.old i) ∧
    x.table.2 i.val = originalPrice i (D.pin i) (D.price i) (D.old i)
  shelf : ∀ z ∈ centers D.pin L, Shelf (tones n x.rows) D.price D.old z (D.cell z) (D.parts z)
  links : ∃ u, Children C root j L D u v
  bound : ∀ i ∈ L, ∀ z ∈ L, D.price i + D.price z ≤ 0 → ∀ a b,
    Within L a → Within L b → colsMap v a = axis F i → colsMap v b = axis F z →
    f (gen F a * gen F b) = 0

def HasIsle (x : Refill.File F) (root : Fin n → Fin n) (C : Matrix (Fin n) (Fin n) F)
    (f : Ext F (Fin n → F) →ₗ[F] F) (k : ℕ) :=
  ∃ j D v, Isle x root C f k {i | (tag x n).zone k i} j D v

theorem shore {w : v j = 1} (y : Tops x C root π p k α B P₀ g G)
    (u : Built r α π p s P₀ B) (held : j ∈ α.zone) (allow : Allowed p s j v)
    (legal : Wedge.Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (entry : (tag x n).Known k α.zone π p s l j v (B.trans (liftAt A j v w)))
    (data : StoredAt n x.rows x.blocks k α.zone A)
    (c : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (fits : FitsInside (.stretchBy l α) (B.trans (liftAt A j v w)) C)
    (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (b₀ : Damp f α.zone p s B) (odd : ∀ i, s i % 2 = 1) :
    HasIsle x root C f k := by
  refine ⟨j,layer x k g G p j v A,fun i => mat B (axis F i),?_⟩
  rw [show {i | (tag x n).zone k i} = α.zone from Set.ext entry.area]
  have r₁ := correct_side legal off c
  have a₁ := y.inside held w allow c r₁ cross
  refine ⟨held,?_,y.points entry data r₁,⟨_,a₁⟩,?_,fun z m => (y.part _ m).shelf,?_,?_⟩
  · intro i m
    rw [Refill.update entry m]
  · intro i m
    exact ⟨(y.past m).1,(base i m).symm.trans (y.past m).2⟩
  · refine ⟨fun i => (layer x k g G p j v A).lift j (mat B (axis F i)),
      fun z m => (y.part _ m).tree,?_,fun _ _ => rfl⟩
    intro i z k a n
    exact at_raise u fits z a (fun h => n ((y.split.same i z k a).mpr h))
  · intro i t z o e a b s₁ s₂ l₁ l₂
    apply b₀.pair u.operator u.confined odd t o e
    · rw [← l₁]
      exact s₁.same (fun i _ => by rw [colsMap_axis])
    · rw [← l₂]
      exact s₂.same (fun i _ => by rw [colsMap_axis])

end NR15.Lith

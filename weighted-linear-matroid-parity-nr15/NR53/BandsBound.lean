import NR53.BandsPath

/-! A certificate containing one row set and one pin per maximal run of equal row set and side. Its cardinality is linear in the number of rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}

def keys (R : Hubs D H) (h : Fin n → Pile F) (γ : Fin n → Bool) :=
  (univ : Finset (Finset (Fin n) × Fin n)).filter
    fun k => ∃ T, recorded R h T k.2 ∧ k.1 = rows γ T

theorem in_keys {c : Finset (Fin n) × Fin n} :
    c ∈ keys R h γ ↔ ∃ T, recorded R h T c.2 ∧ c.1 = rows γ T := by simp [keys]

theorem laminar (t : Forest R h γ) :
    Contacts.Laminar ((keys R h γ).image Prod.fst) := by
  intro X p Y q i u v
  obtain ⟨a,x,rfl⟩ := mem_image.mp p
  obtain ⟨c,y,rfl⟩ := mem_image.mp q
  obtain ⟨T,s,e⟩ := in_keys.mp x
  obtain ⟨V,g,d⟩ := in_keys.mp y
  rw [e] at u ⊢
  rw [d] at v ⊢
  rcases s.compare g t (in_rows.mp u).1 (in_rows.mp v).1 with l|l
  · exact .inl (rows_sub l.1)
  · exact .inr (rows_sub l.1)

theorem bound (t : Forest R h γ) :
    (keys R h γ).card ≤ 4*(univ.filter (fun i => γ i = true)).card + 2 := by
  let b := keys R h γ
  let y := fun x : Finset (Fin n) × Fin n => (x.1,γ x.2)
  have inj : Set.InjOn y b := by
    intro x ex z ez eq
    obtain ⟨s,w⟩ := Prod.mk.inj eq
    obtain ⟨T,p,a⟩ := in_keys.mp ex
    obtain ⟨V,q,c⟩ := in_keys.mp ez
    exact Prod.ext s (p.same q t (a.symm.trans (s.trans c)) w)
  have l : b.image y ⊆ (b.image Prod.fst) ×ˢ (univ : Finset Bool) := by
    intro x g
    obtain ⟨a,q,rfl⟩ := mem_image.mp g
    exact mem_product.mpr ⟨mem_image.mpr ⟨a,q,rfl⟩,mem_univ _⟩
  have w : ∀ X ∈ b.image Prod.fst, X ⊆ univ.filter (fun i => γ i = true) := by
    intro X e
    obtain ⟨u,v,rfl⟩ := mem_image.mp e
    obtain ⟨T,p,q⟩ := in_keys.mp v
    rw [q]
    exact fun i d => mem_filter.mpr ⟨mem_univ _,(in_rows.mp d).2⟩
  have n := (laminar t).count w
  have z := card_le_card l
  rw [card_product,card_image_iff.mpr inj] at z
  simp only [card_univ,Fintype.card_bool] at z
  dsimp only [b] at z
  omega

end NR53.Phys.Bands

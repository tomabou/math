import NR15.Tier.Ownership
import NR53.TrailCard

/-! A local wire bound, in terms of the black axes of the chosen
top pin, including a possible last parity wire. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Sector
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset
open NR53.Front NR53.Phys.Bands NR53.Packing
variable {F E V : Type} [Field F] [Fintype V] [Fintype E] [DecidableEq V]
  {n : ℕ} {γ : Fin n → Bool} {h : Fin n → Pile F}
  {j : Fin n} {L : Set (Fin n)} {a : Fin n → Fin n}
  {D : Trail V} {T : Board F (Fin n) E V} {g : E → Key n}

theorem seen_count (t : Bands.Tree γ h L j) (b : Finset (Key n))
    (u : ∀ x ∈ b, ∃ K, Seen h L j K x.2 ∧ IndexStack.wide x.2 K ∧ x.1 = rows γ K) :
    b.card ≤ 4 * (rows γ L).card + 2 := by
  have l : Contacts.Laminar (b.image Prod.fst) := by
    intro X p Y q i r v
    obtain ⟨x,h,rfl⟩ := mem_image.mp p
    obtain ⟨y,d,rfl⟩ := mem_image.mp q
    obtain ⟨U,e,w,m⟩ := u x h
    obtain ⟨V,f,z,k⟩ := u y d
    rw [m] at r ⊢
    rw [k] at v ⊢
    rcases e.compare f t w z (in_rows.mp r).1 (in_rows.mp v).1 with b|b
    · exact .inl (rows_sub b.1)
    exact .inr (rows_sub b.1)
  have q : ∀ X ∈ b.image Prod.fst, X ⊆ rows γ L := by
    intro X p
    obtain ⟨x,h,rfl⟩ := mem_image.mp p
    obtain ⟨U,e,_,m⟩ := u x h
    rw [m]
    exact rows_sub e.sub
  have a := l.count q
  let v := fun x : Key n => (x.1,γ x.2)
  have inj : Set.InjOn v b := by
    intro x hx y hy g
    obtain ⟨m,p⟩ := Prod.mk.inj g
    obtain ⟨U,e,w,r⟩ := u x hx
    obtain ⟨V,f,z,k⟩ := u y hy
    apply Prod.ext m
    have d : rows γ U = rows γ V := r.symm.trans (m.trans k)
    have l : agree γ U V := fun i x q => (in_rows.mp (d ▸ in_rows.mpr ⟨x,q⟩ : i ∈ rows γ V)).1
    have g : agree γ V U := fun i x q => (in_rows.mp (d.symm ▸ in_rows.mpr ⟨x,q⟩ : i ∈ rows γ U)).1
    obtain ⟨i,h,b⟩ := e.row t w
    rcases e.compare f t w z h (l i h b) with c|c
    · rcases c.2 g with j|⟨a,b⟩
      · exact j
      · simp [p,b] at a
    rcases c.2 l with j|⟨a,b⟩
    · exact j.symm
    · simp [p,a] at b
  have y : b.image v ⊆ (b.image Prod.fst) ×ˢ (univ : Finset Bool) := by
    intro x g
    obtain ⟨z,q,rfl⟩ := mem_image.mp g
    exact mem_product.mpr ⟨mem_image.mpr ⟨z,q,rfl⟩,mem_univ _⟩
  have z := card_le_card y
  rw [card_product,card_image_iff.mpr inj,card_univ,Fintype.card_bool] at z
  omega

theorem owned_count {J : Type} {k : ℕ} {f : J ↪ Fin n} {d : Fin k ↪ Option E}
    (q : Owned T a j f d) (t : Bands.Tree γ h (fiber a j) j)
    (r : Registry γ h a T D g) :
    k ≤ 4 * (rows γ (fiber a j)).card + 3 := by
  let b := univ.filter fun e => a (g e).2 = j
  have w : (b.image g).card ≤ 4*(rows γ (fiber a j)).card + 2 := by
    apply seen_count t
    intro x m
    obtain ⟨e,l,rfl⟩ := mem_image.mp m
    obtain ⟨U,y,z,v⟩ := r.valid e
    have a : _ = j := (mem_filter.mp l).2
    rw [a] at y
    exact ⟨U,y,z,v⟩
  rw [card_image_of_injective _ r.unique] at w
  have u : univ.image d ⊆ insert none (b.image some) := by
    intro x m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    cases e : d i with
    | none => exact mem_insert_self _ _
    | some v =>
      have u := (q.wire v).mp ⟨i,e⟩
      rw [r.anchor] at u
      exact mem_insert_of_mem (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩)
  have b := (card_le_card u).trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))
  rw [card_image_of_injective _ d.injective,card_univ,Fintype.card_fin] at b
  omega

end NR15.Tier.Sector

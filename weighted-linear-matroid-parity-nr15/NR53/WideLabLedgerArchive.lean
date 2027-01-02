import NR53.WideLabLedgerSeed
import NR53.InitLabPeriodLists
import NR53.InitLabPeriodRegister

/-! The entrance root mask switches exactly one fixed coordinate on each hidden leaf. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {z : Palette} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}

section
variable {x : Seed}
namespace Founded
variable (h : Founded x B r)

section

include h

theorem on_leaf (u : i ∈ B.area g) :
    x.mask i.val = true ↔ i = B.axis g := by
  rw [h.mask]
  refine ⟨?_,fun e => ⟨g,e.symm⟩⟩
  rintro ⟨j,rfl⟩
  rw [B.eq (B.mem j) u]

theorem price (u : i ∈ B.area g) :
    x.due i.val = switch (B.axis g) (B.price g) i := by
  simp only [Seed.due,tab_in _ _ (i.isLt.trans_eq h.size.symm),Seed.fee,
    h.on_leaf u,h.grades g i u,switch,zero_sub]

theorem color (u : i ∈ B.area g) :
    switch (B.axis g) B.side i = if x.tone i.val then 1 else -1 := by
  simp only [Seed.tone,tab_in _ _ (i.isLt.trans_eq h.size.symm),Seed.shade,
    h.on_leaf u,h.rows,h.side,switch,tones,signs,rowBits]
  by_cases e : i = B.axis g <;> by_cases t : i.val < r <;> simp [e,t] at * <;> split <;> omega

theorem colored (g : V) : Tones x.colors (B.area g) (switch (B.axis g) B.side) :=
  ⟨fun _ d => h.color d,fun i _ v =>
    (enumerate_spec x.tone x.size).all _ (i.isLt.trans_eq h.size.symm) v⟩

end

/-! Only entry rows and entry pivots can occur in the common row list. Start the log with no historical columns. -/
section

include h

theorem count : x.colors.2.1 ≤ r + Fintype.card V := by
  let u := enumerate x.tone x.size
  let s := univ.image (fun g => (B.axis g).val)
  have g : Lists x.tone x.size u := enumerate_spec _ _
  have sub : (range u.1).image u.2 ⊆ range r ∪ s := by
    intro i w
    obtain ⟨j,z,rfl⟩ := mem_image.mp w
    obtain ⟨bound,y⟩ := g.valid _ (mem_range.mp z)
    let t : Fin n := ⟨u.2 j,bound.trans_eq h.size⟩
    rw [Seed.tone,tab_in _ _ bound,Seed.shade,h.rows] at y
    by_cases b : u.2 j < r
    · exact mem_union_left _ (mem_range.mpr b)
    have e : x.mask (u.2 j) = true := by
      by_contra a
      simp [b,a] at y
    obtain ⟨i,t'⟩ := (h.mask t).mp e
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,congrArg Fin.val t'⟩)
  have w := card_le_card sub
  rw [card_image_of_injOn (show Set.InjOn u.2 ↑(range u.1) from
    fun i a j b c => g.inject _ (mem_range.mp a) _ (mem_range.mp b) c),card_range] at w
  have y : s.card ≤ Fintype.card V := card_image_le.trans_eq card_univ
  exact w.trans ((card_union_le _ _).trans (Nat.add_le_add (card_range r).le y))

theorem stored (F : Type) [Field F] :
    Stored (x.issue F) (Function.Embedding.refl (Fin n)) B (starter F B)
      (r + Fintype.card V) := by
  have eq (g : V) : (x.issue F).leaf (B.axis g).val =
      blank F (x.localAxes (B.axis g).val) x.due :=
    tab_in (empty F) (fun i => blank F (x.localAxes i) x.due) ((B.axis g).isLt.trans_eq h.size.symm)
  refine ⟨?_,h.roots,h.colored,?_,?_,h.count⟩
  · change Carries (identity x.size) _
    rw [h.size]
    exact carries_id n
  · intro g
    rw [eq]
    exact start F _ (h.localAxes g) _ (fun _ e => h.price e)
  intro g
  rw [eq]
  exact Nat.zero_le _

end

end Founded
end

/-! Start every log with one pass over the verified data tables at the period entrance. -/
section
open Branched.Rescan.Period Front Phys Phys.Bands.Level

section
variable {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {a₀ : Tables} {w₀ : J → ℕ × ℕ × Tables}

def source (n r : ℕ) (a : Tables) : Seed :=
  ((n,r),a.virtualMask,a.ins,a.leaves,a.axes)

theorem enum_names {v : V → Fin n} (u : Function.Injective v)
    (q : ∀ i : Fin n, flags i.val = true ↔ ∃ j, v j = i) :
    Names (enumerate flags n) (fun a => (v a).val) := by
  let y := enumerate flags n
  have f := enumerate_spec flags n
  have e (i : Fin y.1) : ∃ j, (v j).val = y.2 i.val := by
    obtain ⟨b,p⟩ := f.valid _ i.isLt
    obtain ⟨j,m⟩ := (q ⟨_,b⟩).mp p
    exact ⟨j,congrArg Fin.val m⟩
  choose g l using e
  have p : Function.Injective g := fun i j h =>
    Fin.ext (f.inject _ i.isLt _ j.isLt (by rw [← l,← l,h]))
  have b : Function.Surjective g := by
    intro j
    obtain ⟨i,p,c⟩ := f.all _ (v j).isLt ((q _).mpr ⟨j,rfl⟩)
    exact ⟨⟨i,p⟩,u (Fin.ext ((l ⟨i,p⟩).trans c))⟩
  exact ⟨Equiv.ofBijective g ⟨p,b⟩,l⟩

end

/-! The original branch collection identifies precisely the cells to be left dormant. -/
section
variable {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {a₀ : Tables} {D₀ H₀ : ℕ}

structure Anchored (B : Base V n) (x : Cabinet F) (r D₀ H₀ : ℕ) (d : V → ℕ) : Prop where
  side : B.side = tones n r
  cuts : ∀ g, Virtual r H₀ x D₀ (d g) (B.axis g)
  cover : ∀ i l, Virtual r H₀ x D₀ l i → ∃ g, B.axis g = i
  region : ∀ g, B.area g = cell x (d g) (B.axis g)
  price : ∀ g, ∀ i ∈ B.area g, Rescan.Period.outside x (d g + 1) i = B.price g i

theorem Anchored.founded {d : V → ℕ} (a : Anchored B x r D₀ H₀ d)
    (q : Verified x C root s) (t : r ≤ n) :
    Founded (source n r (tables n r D₀ H₀ x)) B r := by
  let y := tables n r D₀ H₀ x
  have w (i : Fin n) : y.virtualMask i.val = true ↔ ∃ g, B.axis g = i := by
    rw [virtual_iff q t]
    constructor
    · rintro ⟨l,u⟩
      exact a.cover i l u
    rintro ⟨g,rfl⟩
    exact ⟨_,a.cuts g⟩
  refine ⟨rfl,rfl,w,enum_names B.injective w,?_,?_,a.side⟩
  · intro g
    apply named_preimages
    · exact Fin.val_injective.comp Subtype.val_injective
    · intro i;exact i.val.isLt
    intro j v
    let i : Fin n := ⟨j,v⟩
    change Tables.owners y i.val = (B.axis g).val ↔ _
    rw [Rescan.Period.owner_at,q.by_cut (a.cuts g).1,← a.region]
    refine ⟨fun e => ⟨⟨i,e⟩,rfl⟩,?_⟩
    rintro ⟨⟨k,p⟩,h⟩
    exact (show k = i from Fin.ext h) ▸ p
  intro g i e
  exact (q.member_data (a.cuts g).1 ((a.region g) ▸ e) r H₀).2.2.2.2.trans (a.price g i e)

/-! The price function of every archived cut is fixed on the entire old coordinate type. -/
section
open Packing Phys.Reader Skew.Hubs Wedge.Recover Recovery
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}

def packet (n r p D₀ H₀ : ℕ) (x : Cabinet F) (stack : IndexStack F) (j : Fin n) :=
  address r p x stack (tables n r D₀ H₀ x) j.val

structure Recipe (B : Base V n) (x : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (s : Fin n → ℤ) (r p₁ D₀ H₀ : ℕ) (stack : IndexStack F)
    (d₀ : V → ℕ) (τ₀ : Fin n → Fin p₁ → Prop) (R : Region) (ν : V → R.H)
    (P : V → Tagged F (Fin n) (Fin p₁)) : Prop where
  verified : Verified x C root s
  color : s = B.side
  rows : r ≤ n
  anchors : Anchored B x r D₀ H₀ d₀
  book : CutRegister x C root s r p₁ D₀ H₀ stack B.axis d₀ τ₀ R ν P
  load : ∀ g, ∃ d Q β A₀ u,
    Branched.Rescan.Period.Extract x C root s (d₀ g) (B.axis g)
      d (forget (P g)) Q β A₀ u ∧
    d.price = B.price g ∧
    (∀ i ∈ B.area g,
      Branched.Rescan.Period.outside x (d₀ g) i = stretch d.price (B.axis g) (lengthAt (x.2 (B.axis g).val) (d₀ g) : ℤ) i) ∧
    Parallel (Spin.installed Q d.price (wall d (B.area g)) (B.axis g)
      (vector (B.axis g) d (B.area g))) (forget (P g)) ∧
    P g ∅ 0 0 1 1 ∧
    (∀ t : ℕ, 0 < t → Realizes (stretch d.price (B.axis g) (t:ℤ)) s
      (forget (P g)) (stars F (B.axis g) (B.area g))) ∧
    ∀ t : ℤ, Pages (packet n r p₁ D₀ H₀ x stack (B.axis g)) (R.atNode (ν g)) (P g)
      (B.axis g) (B.area g) (stretch d.price (B.axis g) t) s

/-! Fix all entry plates from the actual opaque pages and use them for the initial ledger. -/
set_option maxHeartbeats 700000 in
theorem archive {j₀ : V → Fin n}
    (q : Verified x C root s) (z : r ≤ n) (col : s = tones n r)
    (inj : Function.Injective j₀)
    (cuts : ∀ i, Virtual r H₀ x D₀ (d₀ i) (j₀ i))
    (cov : ∀ i a, Virtual r H₀ x D₀ a i → ∃ g, j₀ g = i)
    (h : CutRegister x C root s r p₁ D₀ H₀ stack j₀ d₀ τ₀ R ν P) :
    ∃ B, B.axis = j₀ ∧ Recipe B x C root s r p₁ D₀ H₀ stack d₀ τ₀ R ν P := by
  choose d Q β A₀ u y using h.issued
  let B : Base V n :=
    ⟨j₀,fun g => cell x (d₀ g) (j₀ g),fun g => (d g).price,s,
      fun g => (cuts g).1.held,
      fun i j v => q.separate_cuts (cuts i).1 (cuts j).1 (fun e => v (inj e))⟩
  refine ⟨B,rfl,q,rfl,z,⟨col,cuts,cov,fun _ => rfl,?_⟩,h,?_⟩
  · intro g i m
    exact ((y g).1.price i m).symm
  intro g
  exact ⟨d g,Q g,β g,A₀ g,u g,(y g).1,rfl,(y g).2⟩

end

end

end

end Ledger

end NR53.Wedge.Spin.Deferred

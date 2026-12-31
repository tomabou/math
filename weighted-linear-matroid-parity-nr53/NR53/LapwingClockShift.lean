import NR53.LapwingClockData

/-! Identification of ledger components by their distinct current pins converts between site and physical-clock descriptions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F]
  {n m t : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {g h : V} {l l' : List V} {B : Base V n} {D D' : V → Act F n}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L S : Set (Fin n)} {a b i j : Fin n} {p s : Fin n → ℤ}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {A Z : Form F (Fin n → F)} {G R : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {H : Form F (Fin m → F)} {Y : List (Fin m)}
  {x : Ext F (Fin n → F)} {X : List (Fin n)}
open Crop
variable [Fintype V] {c : Upper (Fin m)}
  {ρ : Fin m → Fin m} {π χ p₀ s₀ : Fin m → ℤ}
  {k j₀ : Fin m}
variable {E E' B₀ B₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {z : Ext F (Fin m → F)} {W Y₀ Y₁ : List (Fin m)}
  {M N : Form F (Fin m → F)} {φ : Fin m → Fin m} {w b₁ : ℤ}
  {Q : FamilyOut F (Fin m)}
open Front Phys Branched
variable {Y₀' : (Fin n → F) →ₗ[F] (Fin n → F)}
  {R₀ : Matrix (Fin m) (Fin m) F}
open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
variable {len len' : Mem ℕ} {lit : Mem Bool}
  {c' : Upper (Fin t)} {β : Spin.Structure (Fin m)} {d₀ : ℤ}
  {board : Cabinet F} {stock : Rescan.Period.Stock F}

theorem Synced.at_clock (d : Synced e B D c ρ π χ)
    (flags : ∀ i : Fin m, lit i.val = true ↔ i ∈ c.hidden)
    (time : Timed c len) : AtClock e B D lit ρ π χ len := by
  refine ⟨d.valid,?_,fun i => (flags i).trans (d.hidden i),?_,?_,?_⟩
  · intro g
    obtain ⟨_,_,_,r⟩ := d.hit g
    exact r.reach
  · intro g i h
    obtain ⟨_,_,_,r⟩ := d.hit g
    exact r.pin _ ((r.zone i).mp h)
  · intro g i h
    obtain ⟨_,_,s,r⟩ := d.hit g
    rw [time _ _ s i ((r.zone i).mp h)]
    exact r.fee _ ((r.zone i).mp h)
  intro g i h
  obtain ⟨_,_,_,r⟩ := d.hit g
  exact r.hue _ ((r.zone i).mp h)

theorem AtClock.group (d : AtClock e B D lit ρ π χ len)
    (g : V) (i : Fin m) (x : e i ∈ B.area g)
    (j : Fin m) (y : lit j.val = true) : e j ∈ B.area g ↔ ρ j = ρ i := by
  refine ⟨fun t => e.injective ((d.pin _ _ t).trans (d.pin _ _ x).symm),?_⟩
  intro t
  obtain ⟨h,a⟩ := (d.cut j).mp y
  have eq : (D h).pin = (D g).pin := by rw [← d.pin _ _ a,t,d.pin _ _ x]
  have hy : h = g := by
    by_contra z
    exact Set.disjoint_left.mp (B.apart _ _ z) (d.valid h).held.current
      (eq.symm ▸ (d.valid g).held.current)
  exact hy ▸ a

theorem AtClock.synced
    (d : AtClock e B D stock.virtual ρ π χ (currentLengths m board))
    (q : Durations stock board ρ c) :
    Synced e B D c ρ π χ := by
  refine ⟨d.valid,?_,fun i t => (d.cut i).mp ((q.hidden i).mpr t)⟩
  intro g
  obtain ⟨i,b⟩ := d.reach g (B.mem g)
  have h : e i ∈ B.area g := b.symm ▸ B.mem g
  obtain ⟨l,β,s,w⟩ := hidden_has_site ((q.hidden i).mp ((d.cut i).mpr ⟨g,h⟩))
  obtain ⟨j,_,_,zones,t⟩ := q.exactSite l β s
  have f (a) : e a ∈ B.area g ↔ a ∈ β.zone := by
    rw [zones,← (zones i).mp w]
    exact ⟨fun u => e.injective ((d.pin _ _ u).trans (d.pin _ _ h).symm),
      fun u => (d.group g i h _ ((q.hidden a).mpr (s.below
        ((zones a).mpr (u.trans ((zones i).mp w)))))).mpr u⟩
  refine ⟨l,β,s,d.reach g,f,fun i a => d.pin _ _ ((f i).mpr a),?_,
    fun i a => d.hue _ _ ((f i).mpr a)⟩
  intro i a
  rw [← t i a]
  exact d.fee _ _ ((f i).mpr a)

/-! Moving a dual price changes the recorded stretch by the actual change of the branch duration. -/
theorem AtClock.advance (u : AtClock e B D lit ρ π χ len)
    (move : ∀ i : Fin m, lit i.val = true →
      p₀ i = stretch π (ρ i) ((len' i.val : ℤ) - len i.val) i) :
    AtClock e B D lit ρ p₀ χ len' := by
  refine ⟨u.valid,u.reach,u.cut,u.pin,?_,u.hue⟩
  intro g i a
  have t : (D g).pin = e i ↔ ρ i = i := by rw [← u.pin _ _ a,e.injective.eq_iff]
  rw [move i ((u.cut i).mpr ⟨g,a⟩),stretch,u.fee _ _ a,stretch,stretch]
  simp only [t]
  split <;> omega

theorem AtClock.adjust (u : AtClock e B D lit ρ π χ len)
    (a : ∀ i : Fin m, lit i.val = true → ρ i = φ i ∧ π i = p₀ i ∧ χ i = s₀ i) :
    AtClock e B D lit φ p₀ s₀ len := by
  refine ⟨u.valid,u.reach,u.cut,?_,?_,?_⟩
  · intro g i h
    rw [← (a i ((u.cut i).mpr ⟨g,h⟩)).1]
    exact u.pin _ _ h
  · intro g i h
    exact (a i ((u.cut i).mpr ⟨g,h⟩)).2.1.symm.trans (u.fee _ _ h)
  intro g i h
  exact (a i ((u.cut i).mpr ⟨g,h⟩)).2.2.symm.trans (u.hue _ _ h)

end NR53.Wedge.Spin.Deferred.Ledger

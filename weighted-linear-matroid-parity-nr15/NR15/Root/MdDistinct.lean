import NR15.Root.MdSeams
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda
open NR15.Root.Slice NR15
variable {N₂ H₂ b₀ t₁ t₂ : ℕ}
variable (v : Paints x₁ f j κ ω ν B D Δ s')
include v

variable (g₀ : Colors n₀ x₁ f j B D base Γ κ ω ν Δ s' c ρ π π₀ H u σ)
omit v
include g₀
open Cut
variable {y₂ : Size} {A₁ A₂ : ℕ}

theorem Colors.big
    (mass₀ : Deep (Cut.big y₂ (Bands.colors n f)) c) (g : V) :
    Cut.big y₂ s' (B.area g) := by
  obtain ⟨l,d,site,r⟩ := g₀.maps.sync.hit g
  have p := mass₀ site
  have a : B.area g = d.zone := Set.ext (fun i => r.zone i)
  rw [← a] at p
  have e := g₀.agrees g
  have q : mass y₂ s' (B.area g) = mass y₂ (Bands.colors n f) (B.area g) :=
    Int.ofNat_inj.mp (by rw [NR15.Root.Weave.dark_mass,e,NR15.Root.Weave.dark_mass])
  refine ⟨q.symm ▸ p.1,?_⟩
  obtain ⟨i,h,t⟩ := p.2
  rw [NR15.Root.Needles.rows_eq,NR15.Root.Needles.rows_eq] at e
  have u : i ∈ Bands.rows (Bands.colors n f) (B.area g) := by simp [Bands.rows,h,t]
  have z : 0 < #(Bands.rows s' (B.area g)) := (Int.ofNat_inj.mp e).symm ▸
    card_pos.mpr ⟨i,u⟩
  obtain ⟨k,w⟩ := card_pos.mp z
  exact ⟨k,by simpa [Bands.rows] using w⟩

theorem Colors.crossing (m : A₁ < κ.1) (w : A₂ < ω.1)
    (p : Old.area n ν (displace x₁ A₁) = Old.area n ν (displace x₁ (κ.1+A₂))) :
    ∃ g, Old.area n ν (displace x₁ A₁) = B.area g := by
  have y := mem_range.mpr w
  rw [← g₀.maps.files.covered] at y
  obtain ⟨g,_,b⟩ := Finset.mem_biUnion.mp y
  have q : Old.area n ν (displace x₁ A₁) ⊆ B.area g := by
    rw [p,g₀.zones _ (g₀.base_at b).1]
    exact g₀.maps.base_inside b
  obtain ⟨i,hi⟩ := g₀.maps.live g₀.high g₀.low (g₀.top m).1
  rw [g₀.zones _ (g₀.top m).1] at q ⊢
  exact ⟨g,Set.Subset.antisymm q (fun k hk =>
    (g₀.maps.site (i:=k) (j:=i) (g₁:=g) m hk (q hi)).trans hi)⟩

theorem Colors.short (m : Deep (Cut.big y₂ (Bands.colors n f)) c)
    (q : Coat.Short (Bands.colors n f) κ) (r : Coat.Short (Bands.colors n j) ω) :
    ∀ a < ν.1, ∀ b < ν.1, a ≠ b → Old.area n ν a = Old.area n ν b →
      s' (Old.pin n ν a) = s' (Old.pin n ν b) → Cut.big y₂ s' (Old.area n ν a) := by
  intro a p b t e h l
  have v := g₀.paint
  rcases v.at_index p with ⟨i,u,rfl⟩|⟨i,u,rfl⟩ <;>
    rcases v.at_index t with ⟨k,w,rfl⟩|⟨k,w,rfl⟩
  · have y := v.active i u
    have z := v.active k w
    have a := y.area.trans (h.trans z.area.symm)
    exact (e (congrArg _ (q i u k w a ((y.different z a).mpr l)))).elim
  · obtain ⟨g,eq⟩ := g₀.crossing u w h
    rw [eq]
    exact g₀.big m g
  · obtain ⟨g,eq⟩ := g₀.crossing w u h.symm
    rw [h,eq]
    exact g₀.big m g
  have y := v.cold i u
  have z := v.cold k w
  have a := y.area.trans (h.trans z.area.symm)
  have c := r i u k w a ((y.different z a).mpr l)
  subst k
  exact (e rfl).elim
 
open Branched.Reduce.Peel
theorem Colors.padded (e : ν = n₀.script.refreshed n x) : Padded n ν := by
  intro t v i h
  have m := v.trans_eq g₀.front
  have he := Script.flags (s:=n₀.script) (n:=n) (x:=x) m
  change ((n₀.script.refreshed n x).2.1.2 t) = _ at he
  change (ν.2.1.2 t).2.2.2.2 i = false
  rw [e,he]
  obtain ⟨k,t₁,q,r⟩ := g₀.maps.inside.sorted.blocks.inside m
  change masks (sheet n₀.raw n₀.raw.plan) t i = false
  rw [g₀.maps.inside.sorted.bit t₁ q r,tab_out _ _ (g₀.maps.width.ge.trans h)]

end NR53.Wedge.Spin.Deferred.Nested

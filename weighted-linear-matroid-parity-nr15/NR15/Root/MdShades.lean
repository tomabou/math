import NR15.Root.MdTones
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
open Agenda Pack

structure Paints (o₁ : Agenda.Files) (f j : Mem Bool) (κ ω ν : Replace.Packet F)
    (b : Base V n) (D : V → Act F n) (δ : Finset (Fin n)) (s' : Fin n → Bool) : Prop where
  count : ν.1 = o₁.total
  size : o₁.total = κ.1 + ω.1
  single : ∀ u < o₁.total, ∀ w < o₁.total, displace o₁ u = displace o₁ w → u = w
  onto : ∀ u < o₁.total, ∃ i < o₁.total, displace o₁ i = u
  finite : ∀ u < o₁.total, displace o₁ u < o₁.total
  active : ∀ k < κ.1, NR15.Root.Weave.Match (Bands.colors n f) κ k s' ν (displace o₁ k)
  cold : ∀ k < ω.1, NR15.Root.Weave.Match (Bands.colors n j) ω k s' ν (displace o₁ (κ.1+k))
  marked : ∀ i ∈ δ, j i.val = true ∨ s' i = true

structure Colors (n₀ : Notice F) (o₁ : Agenda.Files) (f j : Mem Bool)
    (B : Base V n) (D : V → Act F n) (base : V → ℕ)
    (Γ : V → Upper (Fin n)) (κ ω ν : Replace.Packet F)
    (δ : Finset (Fin n)) (s' : Fin n → Bool) (c : Upper (Fin n)) (ρ : Fin n → Fin n)
    (π π₀ : Fin n → ℤ) (H : Form F (Fin n → F)) (u : ℕ) (σ : Fin n → Bool) : Prop
    extends InputRules n₀ o₁ f j (.refl _) B B.axis (skeleton Γ) base κ ω δ c D ρ π H u σ π₀ where
  front : ν.1 = n₀.raw.count
  zones : ∀ k < n₀.raw.count, Old.area n ν k = Group n (n₀.raw.bit k)
  grade : ∀ k < n₀.raw.count, ∃ i : Fin n, (ν.2.1.2 k).1 = i.val ∧
    signs s' i = agreement n₀ f j k
  high : Pack.Checked n κ
  low : Pack.Checked n ω
  pinned : ∀ g, (ω.2.1.2 (base g+((skeleton Γ g).nodes))).1 = (B.axis g).val
  hue : signs s' = onSide (↑δ) (blend (.refl _) c B.side (palette n f))
  source : ∀ i ∈ δ, i ∈ c.hidden
  selected : Shares B D δ

variable (t₀ : Colors n₀ x₁ f j B D base Γ κ ω ν Δ s' c ρ π π₀ H u σ)
include t₀


theorem Colors.agrees :
    ∀ g, dark s' (B.area g) = dark (Bands.colors n f) (B.area g) := by
  intro g
  obtain ⟨_,_,s,p⟩ := t₀.maps.sync.hit g
  exact t₀.selected.agree t₀.maps.side.symm g (t₀.maps.sync.valid g).held.current
    (fun i hi => p.hue i ((p.zone i).mp hi)) (fun i hi => by
      have b := s.below ((p.zone i).mp hi)
      rw [t₀.hue];simp only [blend,onSide,b,ite_true,Function.Embedding.refl_apply])

theorem Colors.top_area (b : o < κ.1) :
    Old.area n κ o = Old.area n ν (displace x₁ o) := by
  rw [t₀.zones _ (t₀.top b).1]
  ext i
  change (κ.2.1.2 o).2.2.2.2 i.val = true ↔ n₀.raw.bit _ i.val = true
  rw [t₀.maps.top b,Pack.Strip.mask,t₀.maps.upper.flags]

theorem Colors.above (b : o < κ.1) :
    NR15.Root.Weave.Match (Bands.colors n f) κ o s' ν (displace x₁ o) := by
  obtain ⟨a,_,_,_,z⟩ := t₀.top b
  obtain ⟨i,e,_⟩ := t₀.high.unit b
  obtain ⟨l,y,g⟩ := t₀.grade _ a
  have m : Old.pin n κ o = i := by simp [Old.pin,e,i.isLt]
  have r : Old.pin n ν (displace x₁ o) = l := by simp [Old.pin,y,l.isLt]
  have d : signs s' l = signs (Bands.colors n f) i := by rw [g,z,e];rfl
  refine ⟨t₀.top_area b,?_⟩
  unfold NR15.Root.Weave.imprint
  rw [m,r,d,← t₀.top_area b]
  congr 1
  symm
  refine sets_agree _ ?_ t₀.agrees ?_
  · intro i _ off
    have s : i ∉ c.hidden := by
      intro y
      obtain ⟨g,z⟩ := t₀.maps.sync.all _ y
      exact off g z
    have n : i ∉ Δ := fun a => s (t₀.source _ a)
    rw [t₀.hue];simp only [onSide,blend,s,n,mem_coe,ite_false];rfl
  intro g i p y k l
  have u := t₀.maps.site (i:=i) (j:=k) (g₁:=g) b p l
  rw [t₀.maps.top b,t₀.maps.top b,Pack.Strip.mask,t₀.maps.upper.flags] at u
  exact u.symm.trans y

theorem Colors.belowArea (q : o ∈ Agenda.packet (skeleton Γ) base g) :
    Old.area n ω o = Old.area n ν (displace x₁ (κ.1+o)) := by
  rw [t₀.zones _ (t₀.base_at q).1]
  ext i
  change (ω.2.1.2 o).2.2.2.2 i.val = true ↔ n₀.raw.bit _ i.val = true
  rw [t₀.maps.base_at q,Pack.Strip.mask,t₀.maps.lower.flags]
  rfl

theorem Colors.hue_at (q : o ∈ Agenda.packet (skeleton Γ) base g) :
    ∀ i ∈ Old.area n ω o, signs s' i = onSide (↑Δ) (signs (Bands.colors n j)) i := by
  intro i h
  have l := t₀.maps.base_inside q
  have t : i ∈ c.hidden := by
    apply (t₀.maps.sync.hidden _).mpr
    refine ⟨g,@l i ?_⟩
    rwa [← t₀.zones _ (t₀.base_at q).1,← t₀.belowArea q]
  rw [t₀.hue,t₀.maps.side];simp only [onSide,blend,t,ite_true];rfl

theorem Colors.below (q : o ∈ Agenda.packet (skeleton Γ) base g) :
    NR15.Root.Weave.Match (Bands.colors n j) ω o s' ν (displace x₁ (κ.1+o)) := by
  obtain ⟨a,l⟩ := Agenda.mem_packet.mp q
  obtain ⟨r,u,k⟩ := t₀.grade _ (t₀.base_at q).1
  have z := t₀.belowArea q
  have e := t₀.hue_at q
  rcases l.eq_or_lt with h|h
  · subst o
    obtain ⟨w,y,ex,gap₀⟩ := t₀.selected.share g
    have p : B.area g = Old.area n ω (base g+(skeleton Γ g).nodes) :=
      Set.ext fun i => (t₀.maps.tail g i).symm
    rw [p] at ex
    apply matched z (t₀.pinned g) u y ex e
    have v := t₀.tick (δ₀:=D) (fun _ => rfl) g
    rw [k,v.2.2.2.1]
    change edge (B.axis g) (D g).pin B.side (D g).pin = palette n j (B.axis g) -
      weight (palette n j) w
    rw [← t₀.maps.side,gap₀]
    simp [edge,gap,switch]
  obtain ⟨i,h₀,_⟩ := t₀.low.unit (t₀.maps.leg q)
  let T := Δ.filter fun i => i ∈ Old.area n ω o
  have d : Exactly (↑Δ) (Old.area n ω o) T.toList := by
    intro i
    simp [T,and_comm]
  apply matched z h₀ u T.nodup_toList d e
  rw [z,t₀.zones _ (t₀.base_at q).1] at d
  have v := (t₀.toInputRules.strict a h).2.2.2 _ T.nodup_toList d
  rw [k,v.2,h₀,t₀.maps.side]
  rfl

theorem Colors.paint : Paints x₁ f j κ ω ν B D Δ s' := by
  have src := t₀.maps.files
  refine ⟨t₀.front.trans t₀.maps.total,src.total,fun _ a _ b => src.one a b,fun _ => src.onto,
    fun _ => src.bound,fun _ => t₀.above,?_,?_⟩
  · intro k h
    have y := mem_range.mpr h
    rw [← src.covered] at y
    obtain ⟨g,_,q⟩ := Finset.mem_biUnion.mp y
    exact t₀.below q
  intro i h
  have d := t₀.source _ h
  have r := congrFun t₀.hue i
  rw [onSide,ite_eq_left (show i ∈ (↑Δ : Set (Fin n)) from h),blend,ite_eq_left d,t₀.maps.side] at r
  unfold palette at r
  simp only [signs,Function.Embedding.refl_apply] at r
  by_cases a : j i.val = true
  · exact Or.inl a
  exact Or.inr (by by_contra z;simp [z,a] at r)

end NR53.Wedge.Spin.Deferred.Nested

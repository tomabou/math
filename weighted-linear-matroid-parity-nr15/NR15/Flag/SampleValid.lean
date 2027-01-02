import NR15.Flag.SampleBounds
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {U : Set ℕ} {row : Ids}


open NR53.Phys NR53.Phys.Bands NR53.Front NR15.Tier
variable {y : Cabinet F} {p₀ : Level.Sound N y} {q : Fold.Slot y} {d : Bool}
    {Ψ : ℕ → Dual F (Fin N → F)} {G : Grid F}
namespace Sample

variable {col : Ids}
local notation "issue₀" => (((Stroke.entry e,P,Node.list C),(row,col),h,l) : Docket F)
local notation "view₀" => (sheet (issue₀,G))
local notation "trial₀" => (ask (Prod.fst view₀))

local notation "hear₀" => (Torch.audience q d)
local notation "pass₀" => (((Stroke.entry e,P,Node.list C),(row,hear₀),h,l) : Docket F)
local notation "here₀" => (direct s uid (Stroke.start e) B)
local notation "there₀" => (direct s uid (Node.chart C) C)
variable (w : Valid s uid K r B e C P l row)
    (b₀ : Bounds B e C P row (Torch.audience q d) h l M L)

include w b₀ in
theorem Valid.emit
    (before : ∀ i v, here₀ false i v → Torch.Hears p₀ Ψ q d G i v)
    (side : ∀ i v, e.side false i v → Torch.Hears p₀ Ψ q d G i v)
    (i : ℕ) (v : Fin N → F) (t : there₀ false i v) :
    Torch.Emits p₀ Ψ q d (run (pass₀,G)) i v :=
  w.given.emit w.start w.step le_rfl b₀.room before side _ _ t

theorem off {a : Docket F}
    (z : i ∉ Tile.names a.2.1.1) (b : i ∉ support a.1.2.2 false) :
    run (a,G) j i = G j i := sealed_off (x:=sheet (a,G)) z b

theorem listed {ξ : Mem ℕ} {a : Ids} {T : Finset (Fin N)}
    (n : Fold.Names a T) (g : Function.Injective uid)
    (h : ∀ i ∈ T, ξ i.val = uid i) :
    Beam.Lists uid s false ↑T (Mix.applyIds ξ a) := by
  refine ⟨g,Mix.applyIds_simple n h g,?_,?_⟩
  · intro i
    rw [Mix.applyIds_mem n h]
    constructor
    · rintro ⟨j,e,y⟩
      exact ⟨g y ▸ e,.inl rfl⟩
    intro u
    exact ⟨i,u.1,rfl⟩
  intro j e
  obtain ⟨i,_,b⟩ := (Mix.applyIds_mem n h).mp e
  exact ⟨i,b⟩
end Sample
end NR15.Flag.Aux.Station.Menu

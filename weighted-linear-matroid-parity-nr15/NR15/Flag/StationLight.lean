import NR15.Flag.StationSeal
/-! A writeback refreshes exactly the future probes of the
affected names. The disjoint-name clause is used for the next side. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ T : ℝ}
    {ι : Type}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {B C : Node F N} {e : Stroke F N}
    {x : Lace.Source F} {Ψ : ℕ → Dual F (Fin N → F)} {Q : Mix.Reg F N}
local notation "job₀" => (Prod.fst (Prod.fst x))
local notation "depth₀" => (depth job₀)
local notation "c₀" => (Prod.fst (Prod.snd (Prod.fst x)))
local notation "max₀" => (Prod.snd (Prod.snd (Prod.fst x)))
local notation "col₀" => (cols job₀)
local notation "row₀" => (rows job₀)
local notation "bound₀" => (cap job₀)
local notation "from₀" => (Lace.startAt 0 x)
local notation "to₀" => (Lace.stopAt 0 x)

variable {row col : Ids} {rec₀ : Lace.Recipe F} {G : Grid F}
local notation "A₁" => (endpoints B C)
local notation "D₁" => (once e)
local notation "fill₁" => (Beam.fill (Stroke.start ∘ D₁) (Node.chart (A₁ 1)) 1)
local notation "reg₁" => (fun t => Mix.localReg s uid (fill₁ t) (Node.list ∘ A₁) (Node.arms ∘ A₁) t)

local notation "ask₀" => (ask ((Stroke.entry e,h,l),(row,col),rec₀,G))
variable (g : Given s uid B e C l row rec₀)
    (start : Ready s B) (step : Step s uid B e C)

open NR53.Phys NR53.Front NR53.Phys.Bands NR15.Tier Torch
variable {y : Cabinet F} {p₀ : Level.Sound N y}
    {q : Fold.Slot y} {d : Bool}
local notation "hear₀" => (audience q d)
local notation "sheet₀" => ((((Stroke.entry e,h,l),(row,hear₀),rec₀,G),Node.list C) : Sheet F)
local notation "here₀" => (direct s uid (Stroke.start e) B)
local notation "there₀" => (direct s uid (Node.chart C) C)

theorem sealed_off {x : Sheet F}
    (f : i ∉ Tile.names x.1.2.1.1) (r : i ∉ support x.2 false) :
    commit x j i = x.1.2.2.2 j i := by
  rw [seal_at,ite_eq_right (fun e => e.2.elim f r)]

include g start step
theorem Given.emit
    (eff : width B e ≤ r)
    (size : Replay.Room (ask sheet₀.1) r M L)
    (before : ∀ i v, here₀ false i v → Hears p₀ Ψ q d G i v)
    (side : ∀ i v, e.side false i v → Hears p₀ Ψ q d G i v)
    (i : ℕ) (v : Fin N → F) (t : there₀ false i v) :
    Emits p₀ Ψ q d (commit sheet₀) i v := by
  have t₀ : Mix.Listens here₀ false Ψ hear₀ G :=
    Emits.listen (p₀:=p₀) (fun _ _ z => (before _ _ z).emit)
  have s₀ : Mix.Listens e.side false Ψ hear₀ G :=
    Emits.listen (p₀:=p₀) (fun _ _ z => (side _ _ z).emit)
  have a := g.hear start step (Torch.simple (Fold.book y,q.val,d)) eff size t₀ s₀
  have b : i ∈ Tile.names row ∨ i ∈ Bundle.pool C.list false := by
    rcases t with ⟨k,h,rfl,q,_⟩|⟨m,_⟩
    · exact .inl ((g.rows.covered _).mpr ⟨h,q⟩)
    exact .inr m
  intro z c u
  rw [seal_at,ite_eq_left (And.intro (include_code u) b)]
  exact a _ (include_code u) i v t

end NR15.Flag.Aux.Station


import NR15.Flag.PaleSatellite
import NR15.Flag.BrinePair
import NR15.Flag.PaleTriplet
import NR15.Flag.PaleRecover
import NR15.Flag.WarmLegs
import NR15.Flag.WarmWage
import NR15.Flag.PublicDyad
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
  {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {m' : ℕ}
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) (Fin m')}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : (Fin m') → K'} {pay' : (Fin m') → ℤ}
  {Y' : Publication F M (Fin m')}
  {y : Cabinet F} {g' : ℕ}


open NR15.Tier NR53.Packing Ordered.Pale
variable [DecidableEq F] {d : Ledger F N (Fin m)} {d' : Ledger F M (Fin m')}
  {P₀ P₁ : Fold.Panel F} {code code' : Epoch.Codes}
  {w : Log} {hit : Set (Fin N)}
  {a : Fold.Slot x} {a' : Fold.Slot y}
  (r : Profile P₀ x τ f) (r' : Profile P₁ y τ' f')
  (g₀ : Growing N x 0) (a₀ : Retained x y w σ hit)
  (t : Ridge.Lift r.sound r'.sound w σ a a')
  (legs : Legs x w σ P₀ P₁ code code')
  (calendar : Begins x A τ f pay s Y 0)
  {I : Ids} (L : Layout r.sound a I)
  {X X' : Slip.ArrayIn F}
  (bill : X.1 = (Slip.clear P₀,a.val,I))
  (bill' : X'.1 = (Slip.clear P₁,a'.val,Mix.applyIds w.1 I))
  (replay : ∀ i ∈ Fold.Body r.sound a \ Fold.Core r.sound a, X'.2.2.1 (σ i).val = X.2.2.1 i.val)
local notation "p₀" => (Profile.sound r)
local notation "p₁" => (Profile.sound r')
local notation "H₀" => (Fold.hub p₀ a)
local notation "H₁" => (Fold.hub p₁ a')
local notation "sat₀" => (Fold.Body p₀ a \ Fold.Core p₀ a)
local notation "sat₁" => (Fold.Body p₁ a' \ Fold.Core p₁ a')
namespace Ivory
open Ordered.Pale.Slip NR15.Run Numerical

variable {l : ℕ}

def emptyGrid (F : Type) [Field F] : Grid F := fun _ _ => 0

include bill r in
theorem details :
    Slip.head X.1 = (H₀).val ∧
    firstDepth X.1 = Fold.top a ∧ lastDepth X.1 = Fold.bot a ∧
    X.1.1.1 = (Uncut.thin x,emptyGrid F) ∧ wage X.1 = Slice.wage x := by
  rw [bill]
  have s : Fold.Panel.cabinet P₀ = Uncut.thin x := r.same
  refine ⟨?_,?_,?_,?_,?_⟩
  · change Fold.headAt (Fold.Panel.directory P₀).1 a.val = _
    rw [r.valid.dir]; rfl
  · change Fold.firstAt (Fold.Panel.directory P₀).1 a.val = _
    rw [r.valid.dir]; rfl
  · change Fold.lastAt (Fold.Panel.directory P₀).1 a.val = _
    rw [r.valid.dir]; rfl
  · exact congrArg (fun d => (d,emptyGrid F)) s
  funext i j
  change Slice.wage (Fold.Panel.cabinet P₀) i j = _
  rw [s,Fold.thin_wage]

include r r' bill bill' L g₀ a₀ t legs calendar

theorem listed (h : l < X.1.2.2.1) :
    ∃ i ∈ sat₀, ∃ j ∈ sat₀, Slip.left X.1 l = i.val ∧ Slip.right X.1 l = j.val ∧
      Slip.left X'.1 l = (σ i).val ∧ Slip.right X'.1 l = (σ j).val ∧
      Slip.token X'.1 l = Slip.token X.1 l ∧
      Slip.step X.1 l = Fold.gate p₀ a i ∧ Slip.step X.1 l = Fold.gate p₀ a j ∧
      Slip.step X'.1 l = Fold.gate p₁ a' (σ i) ∧ Slip.step X'.1 l = Fold.gate p₁ a' (σ j) := by
  obtain ⟨i,m,c,e⟩ := Slip.arrives r calendar g₀ L bill h (.inl rfl)
  obtain ⟨j,n,d,f⟩ := Slip.arrives r calendar g₀ L bill h (.inr rfl)
  have i₀ := t.survives p₀ p₁ g₀ a₀ (mem_sdiff.mp m).1
  have j₀ := t.survives p₀ p₁ g₀ a₀ (mem_sdiff.mp n).1
  have e₁ : Slip.left X'.1 l = (σ i).val := by
    have z : l < I.1 := by rw [bill] at h;exact h
    rw [bill] at c
    rw [bill']
    exact (Mix.applyIds_at (e:=I) z).trans ((congrArg w.1 c).trans (a₀.names _ i₀))
  have e₂ : Slip.right X'.1 l = (σ j).val := by
    rw [Slip.right,c,bill] at d
    rw [Slip.right,e₁,bill']
    exact legs.peer _ _ i₀ j₀ d
  have q₁ : Slip.step X'.1 l = Fold.gate p₁ a' (σ i) := by
    rw [Slip.step,e₁,bill']
    exact (r'.more a').exitAt _ (t.mapped_edge p₀ p₁ g₀ a₀ m)
  refine ⟨i,m,j,n,c,d,e₁,e₂,?_,e,f,q₁,?_⟩
  · rw [Slip.token,Slip.token,c,e₁,bill,bill']
    exact legs.serial i i₀
  have := t.same_gate p₀ p₁ g₀ a₀ m
  have := t.same_gate p₀ p₁ g₀ a₀ n
  omega

end Ivory
end NR15.Flag.Aux

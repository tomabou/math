import NR15.Flag.PaleDyad
import NR15.Flag.ProbeRow

/-! External data for all pairs in one compressed slot. Each
response is a value on a black coordinate of the incumbent ledger
or on its pivot, for a filtered physical row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)

namespace Pale
variable {a : Fold.Slot x} {b₀ : Level.Sound N x} {I : Ids}
  (u : Release x A τ f pay y g T z q)
  (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
  {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
  {l : ↥(TF.Children z k)} (gone : l ≠ b)
  (z₀ : Layout b₀ a I)
  [Fintype U]
  {e : ↥(TF.Children z k) → Ledger F N (Fin m)}
  {d₀ : Ledger F N (Fin m)}


variable {V : Batch.Input F} {src : ℕ → Fin m} {n : ℕ}
  (little : ∀ l : ↥(TF.Children z k), l ≠ b →
      Dyad M x s (g+1) (z.hubs.hub l.val) (e l))


structure Filled (M : Fold.Panel F) (b₀ : Level.Sound N x) (a : Fold.Slot x) (I : Ids)
    (V : Batch.Input F) (src : ℕ → Fin m) : Prop where
  amount : Batch.pairs V = I.1
  base : Batch.seat V = wageOn N x (Fold.bot a) (Fold.hub b₀ a)
  finish : Batch.exitPrice V = wageOn N x (Fold.top a) (Fold.hub b₀ a)
  data : ∀ t : Fin I.1, ∀ i : Fin N, I.2 t.val = i.val →
    let l := Fold.gate b₀ a i
    let j := Fold.Panel.peer M i.val
    let g := l-1
    let q := (Fold.hub b₀ a).val
    let z := Batch.row V t.val
    z.2.1 = (i.val,j,Fold.Panel.serial M i.val) ∧
      z.2.2 = (Slice.wage x l q,Slice.wage x l i.val,Slice.wage x l j) ∧
      z.1.2.1.1 = Probe.trialAt M.1 g q i.val ∧
      z.1.2.2.1 = Probe.trialAt M.1 g q j ∧
      (Fold.Panel.serial M i.val < m → Fold.Panel.serial M i.val = (src t.val).val)

def Readings (M : Fold.Panel F) (b₀ : Level.Sound N x) (a : Fold.Slot x) (I : Ids)
    (V : Batch.Input F) (d₀ : Ledger F N (Fin m)) :=
  ∀ t : Fin I.1, ∀ i : Fin N, I.2 t.val = i.val → ∀ l, Counter.enabled d₀ l →
    let j := Fold.Panel.peer M i.val
    let g := Fold.gate b₀ a i-1
    let q := Fold.hub b₀ a
    let z := (Batch.row V t.val).1
    let b := readFace q d₀ l
    let k := slotOf d₀ (Batch.handle V) l
    z.1 k = Probe.row N (Probe.trialAt M.1 g q.val) b ∧
      z.2.1.2 k = Probe.row N (fun a => Probe.pairAt M.1 g a i.val) b ∧
      z.2.2.2 k = Probe.row N (fun a => Probe.pairAt M.1 g a j) b

end Pale
end NR15.Flag.Ordered


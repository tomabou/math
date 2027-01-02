import NR15.Flag.ShelfGet
import NR15.Flag.SlotQuota

/-! A freshly mounted collection of child ledgers. The one continuing
child retains its previous wire identifiers. Every other input starts
at a translated physical identifier. -/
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



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}
    [Fintype U] {W : Fold.Slot x → ℕ} {U₀ : Mem Card}
    (children : ∀ a', Fold.Child r.sound a a' →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

def held (w : Place F) (i : ℕ) :=
  decide (lowerAt w i ≠ 0) && decide (lowerAt w i = head w)

abbrev Station (F : Type) := Place F × ℕ × Mem Card
def cardAt (u : Station F) (i : ℕ) := fromBook u.1 u.2.2 i
def prior (u : Station F) (i : ℕ) := (cardAt u i).1
def tagAt (u : Station F) (i j : ℕ) :=
  if held u.1 i then Bundle.name (prior u i) j else u.2.1 + (cardAt u i).2 j
def sizeOfCard (u : Station F) (i : ℕ) := Bundle.count (prior u i)
def stand (u : Station F) (i : ℕ) : Bundle.Packet :=
  ((sizeOfCard u i, tab 0 (sizeOfCard u i) (tagAt u i)),(prior u i).2)
def tipInfo (u : Station F) (i : ℕ) :=
  (u.2.1+i,decide (i < Level.count (Fold.Panel.cabinet u.1.1)),
    Slice.wage (Fold.Panel.cabinet u.1.1) (depth u.1+1) i)
def line (u : Station F) (i : ℕ) : Deck.Entry :=
  (tipInfo u i,stand u i)
def roster (u : Station F) := Fold.children (lists u.1)
def rows (u : Station F) : Deck.Input :=
  (roster u,DNS.Stack.spread (roster u) (fun _ => ((0,false,0),(0,fun _ => 0),
    (fun _ => false),(fun _ => 0),fun _ => 0)) (line u))

include c r

theorem held_eq : held (b₁) (name l) = true ↔
    ∃ a', Fold.Heavy r.sound a a' ∧ Fold.hub r.sound a' = tip l := by
  simp only [held,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨u,t⟩
    have h : z.hubs.Broad l.val := by_contradiction (fun p => u (leaves_only r c p))
    obtain ⟨a',v,w⟩ := c.lower h
    exact ⟨a',(r.valid.heavy _ _).mp (t.symm.trans (index r c v w)),w⟩
  rintro ⟨a',v,w⟩
  have y := index r c v.1 w
  exact ⟨y.trans_ne (Nat.succ_ne_zero _),y.trans ((r.valid.heavy _ _).mpr v).symm⟩

theorem row_at (l : ↥(TF.Children z k)) :
    Deck.row (rows ((M,a.val),n,U₀)) (name l) = line ((M,a.val),n,U₀) (name l) := by
  apply DNS.Stack.spread_on
  change name l ∈ DNS.RangeCheck.support (Fold.children (Fold.Panel.lists M a.val))
  rw [(listed r c).1]
  exact mem_image_of_mem _ (mem_univ _)

end Bottom
end NR15.Flag.Ordered

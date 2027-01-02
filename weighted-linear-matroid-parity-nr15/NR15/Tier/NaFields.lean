import NR15.Tier.KiRoot
import NR53.PageSparseBill
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}
variable {u : Supply F} {l : ℤ} {t p : ℕ} {a : Fin n}
  {h : Plan n u} {base : Rescan.Period.Partition n}

open Phys.Reader.Collect.Balance Front
open NR53.Postorder.Split.Pages.Compressed
variable {M : Mem (Front.Pile F)} {k D : ℕ} {J : Type*} {T : J → ℝ}


def Shaped (n : ℕ) (u : Supply F) (t : ℕ) :=
  ∀ i : Fin n, (pivot u t = i.val → u.1.2.2.2 t i.val = 1) ∧
    (active u t i.val ≠ true → u.1.2.2.2 t i.val = 0)

theorem one_shaped {L : Set (Fin n)} {v : Fin n → F}
    (e : (orderTag n u.1.2).Known t L π f σ l a v A₀) (h : v a = 1)
    (small : ∀ i ∉ L, v i = 0) : Shaped n u t := by
  intro i
  have q : u.1.2.2.2 t i.val = v i :=
    (rectangle_in _ (show t < u.1.2.1 from e.valid) i.isLt).symm.trans (congrFun e.row i)
  refine ⟨fun x => ?_,fun b => q.trans (small i (fun y => b ((e.area i).mpr y)))⟩
  have ai : a = i := Fin.ext ((show pivot u t = a.val from e.pin).symm.trans x)
  exact q.trans (ai ▸ h)

theorem plain_shaped (e : Spin.Taped (orderTag n u.1.2).Known r t α π f σ P A₀)
    (g : t ≤ p) (y : p < t+α.nodes) : Shaped n u p := by
  induction e with
  | void | pair => simp [Structure.nodes] at y;omega
  | @merge t a b _ _ _ _ _ _ _ _ _ z ih jh =>
    rw [Structure.nodes,← Nat.add_assoc] at y
    by_cases e : p < t + a.nodes
    · exact ih g e
    exact jh (le_of_not_gt e) y
  | @raise t a _ _ _ _ _ _ j v h _ _ _ _ _ _ _ small _ _ entry ih =>
    rw [Structure.nodes,← Nat.add_assoc] at y
    by_cases e : p < t + a.nodes
    · exact ih g e
    have eq : p = t+a.nodes := by omega
    subst p
    exact one_shaped entry h small
  | adjust _ _ _ ih => exact ih g y

theorem all_shaped (e : Upper.Taped (orderTag n u.1.2).Known r t c ρ π f σ P A₀)
    (g : t ≤ p) (y : p < t+c.nodes) : Shaped n u p := by
  induction e with
  | real x => exact plain_shaped x g y
  | cut => simp [Upper.nodes] at y;omega
  | @merge t a b _ _ _ _ _ _ _ _ _ _ z ih jh =>
    rw [Upper.nodes,← Nat.add_assoc] at y
    by_cases e : p < t + a.nodes
    · exact ih g e
    exact jh (le_of_not_gt e) y
  | @raise t a _ _ _ _ _ _ _ j v h _ _ _ _ _ _ _ small _ _ entry ih =>
    rw [Upper.nodes,← Nat.add_assoc] at y
    by_cases e : p < t + a.nodes
    · exact ih g e
    have eq : p = t+a.nodes := by omega
    subst p
    exact one_shaped entry h small
  | adjust _ _ _ ih => exact ih g y


theorem columns (e : Upper.Routed (orderTag n u.1.2) (recall root u.1.2 s u.2.2.2.2)
      r 0 c ρ π f σ P A₀)
    (b : u.1.2.1 = c.nodes) :
    ∀ t < u.1.2.1, Shaped n u t :=
  fun _ h => all_shaped e.kept.taped (Nat.zero_le _) (by rwa [Nat.zero_add,← b])

abbrev Opaque (F : Type) := Supply F × Mem (Front.Pile F)

def supply (u : Supply F) (g : Grid F) : Supply F :=
  ((u.1.1,u.1.2.1,u.1.2.2.1,g),u.2)
def skin (u : Supply F) : Supply F := supply u (fun _ _ => 0)
def spent (u : Supply F) (i k : ℕ) := if active u k i then time u k else 0
def atSlot (u : Supply F) (t : ℕ) := u.1.2.1-(t+1)

abbrev Partial (F : Type) := ℤ × Mem F

def fieldAt (u : Supply F) (v : Front.Pile F) (i k : ℕ) (s : ℤ) :=
  if pivot u k = i then 1
  else if active u k i then
      Phys.Reader.Collect.Balance.probe v (s + spent u i k) -
      Phys.Reader.Collect.Balance.probe v s
    else 0

def reverseStep (x : Opaque F) (i t : ℕ) (p : Partial F) : Partial F :=
  let k := atSlot x.1 t
  (p.1 + spent x.1 i k, store p.2 k (fieldAt x.1 (x.2 i) i k p.1))

def reverse (x : Opaque F) (i : ℕ) : ℕ → Partial F :=
  scan (0,fun _ => 0) (reverseStep x i)

def transposed (x : Opaque F) :=
  tab (fun _ => (0:F)) x.1.1.1 (fun i => (reverse x i x.1.1.2.1).2)
def restored (x : Opaque F) : Grid F :=
  rectangle x.1.1.2.1 x.1.1.1 (fun t i => transposed x i t)
def recover (x : Opaque F) := supply x.1 (restored x)

theorem read (g : Uses n u.1.2 M) (v : k < u.1.2.1) (s : Shaped n u k) (i : Fin n) :
    fieldAt (skin u) (M i.val) i.val k (suffix u.1.2 i.val (k+1)) = u.1.2.2.2 k i.val := by
  change fieldAt u (M i.val) _ _ _ = _
  unfold fieldAt
  split
  · exact ((s i).1 (by assumption)).symm
  rename_i ne
  split
  · rename_i b
    obtain ⟨xs,t,f⟩ := g
    have q := f i
    have a := suffix_end u.1.2 i.val
    rw [t.1] at a
    rw [← a] at q
    have z := by_slot t.2 q (v.trans_eq t.1) b (Ne.symm ne)
    rw [suffix_succ u.1.2 i.val k] at z
    exact z
  exact ((s i).2 (by assumption)).symm

end NR53.Recovery.Mid.Fir


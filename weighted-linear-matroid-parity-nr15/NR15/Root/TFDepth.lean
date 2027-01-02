import NR15.Root.TFChild

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

variable (val : Valid K h f ρ G e χ p x)
    (h₀ : inked K h ρ e χ p x.2.1 L u)

open NR15.Root.Partition (level)
def bounded (K : Matrix I I F) (heavy : Bool) (d : ℕ) :=
  (heavy = true → level (Fintype.card I)+2 ≤ d) ∧
    ((∃ j k, K j k ≠ 0) → level (Fintype.card I)+1 ≤ d)

theorem depth_child (v : Section.Cert K h (.first T i g))
    (tight : bounded K x.2.2.1 d) (a : Stars K h)
    (s : Small (Partition.cutoff sz G x.2.2.1) h (.first T i g : Section I F))
    (b : ∃ j k, K j k ≠ 0) :
    bounded (within T K) false (d-1) := by
  have m : 0 < T.card := card_pos.mpr ⟨i,v.atPin⟩
  refine ⟨by simp,?_⟩
  rintro ⟨j,k,u⟩
  rw [Fintype.card_coe]
  have y := tight.2 b
  by_cases t : x.2.2.1 = true
  · have w := tight.1 t
    have c : level T.card ≤ level sz := Nat.log_mono_right (card_le_univ _)
    omega
  unfold Flag.Small at s
  rw [Partition.cutoff,ite_eq_right t] at s
  rcases s with l|l
  · have z := Partition.decrease (show T.Nonempty from ⟨i,v.atPin⟩)
      (by omega) (Subset.refl _)
    omega
  exact (u (a.inside _ _ (((l.2 _).mp j.property).trans ((l.2 _).mp k.property).symm))).elim

def steps (d : ℕ) := 2*(d+1)
def charge (χ : I → Bool) (G : Finset I) (d L : ℕ) :=
  (42000000 * mass G χ + 170000000*d*Loom.quota G*R χ)*L^3

structure Issued (K : Matrix I I F) (h : I → I) (f : I → F) (ρ : I → ℕ)
    (G : Finset I) (e : I → ℕ) (χ : I → Bool) (p : I → ℤ)
    (a d : ℕ) (y : Package F) : Prop where
  valid : ∃ W t, Accepted K h f ρ G χ W ∧ Wires.Honors K h f ρ G e χ p a W y.1 t y.2
  all : (Wires.complete y.1.1).1.1 ≤ Fintype.card I * steps d
  blk : (Wires.restricted y.1.1).1.1 ≤ (dark χ univ).card * steps d
  short : (Wires.plain y.1).1.1 ≤ (Loom.quota G+1) * (steps d + 6)
  block : (Wires.dense y.1).1.1 ≤ (darkQuota χ G+1) * (steps d + 6)
  extra : (outsideException G e y.1).card ≤ 4*(Loom.quota G+1)
  dark : (Spine.dark χ (outsideException G e y.1)).card ≤ 2*(darkQuota χ G+1)

def Result (K : Matrix I I F) (h : I → I) (f : I → F) (ρ : I → ℕ)
    (G : Finset I) (e : I → ℕ) (χ : I → Bool) (p : I → ℤ)
    (x : Request F) (d L : ℕ) :=
  ∃ z y m n, (init F).Runs x z m ∧ Nest.Work (machine F) z y n ∧
    Issued K h f ρ G e χ p x.2.1 d y ∧ m+n ≤ charge χ G d L

end NR15.Root.TF

import NR15.Root.HighGrid
import NR15.Root.HiShrink
import NR15.Root.Shift
import NR15.Flag.Landing

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]

abbrev width (t : Stage F) (x : Digit.Frame F) := count (Consent.tree t x) + 1
abbrev Parts (t : Stage F) (x : Digit.Frame F) := Locations t.rows t.a.2.2.2.1 (width t x)

def common {t : Stage F} {x : Digit.Frame F} (G : Parts t x) :=
  Root.Sites.common (G.nodes (t.read x).live) (t.read x).live.card

variable (t : Stage F) (x : Digit.Frame F)

def atlas := graph t.rows (Consent.tree t x)
def vote := Rule.run t.rows (Consent.tree t x) x.1.1.2 (fun _ => 0) 0
def quick := (vote t x).1
def window := if quick t x then 1 else h₀ t
def duration := if quick t x then 1 else Consent.fullPeriod t x
def limit := if quick t x then 1 else t.rows
def answers := Branched.measure (Consent.job t x) (duration t x)
def bids : Mem ℕ :=
  if quick t x then Rule.amounts (width t x) (vote t x) (fun _ => 0) else answers t x

def names := (atlas t x).2.1
def strength := tab 0 t.rows (fun i => 2 * bids t x (names t x i))
def issue := Glow.offers (warehouse x) t.rows x.1.1.2 (strength t x)
def core (K : Grid F) := Lines.raw (start (Glow.full (warehouse x) K) 0) (issue t x)

variable (s : Search.Labels)
def color (i : ℕ) := Glow.which (warehouse x) t.rows x.1.1.2 (names t x) s i
def label : Fin (Digit.width x) → Fin (width t x) := Glow.tag _ (color t x s)
def sizes (p : Mouth.Scale) :=
  tab 0 (width t x) (fun k => totalN (Digit.width x) (fun i =>
    if 0 < (s i).1 then if
      (if color t x s i < width t x then color t x s i else 0) = k then Mouth.value p i else 0
    else 0))
def accept (p : Mouth.Scale) (k : ℕ) := quick t x || decide (sizes t x s p k ≤ p.2.2)
def choose (p : Mouth.Scale) := tab 0 (width t x) (fun k =>
  if accept t x s p k then bids t x k else 0)
def change (p : Mouth.Scale) :=
  tab 0 t.rows (fun i => duration t x - (choose t x s p) (names t x i))
def task (p : Mouth.Scale) : Motion.Task F :=
  ((t.rows,duration t x,change t x s p,
    (Forest.shift t.rows (Consent.tree t x) (atlas t x) (choose t x s p)).2),x)
def result (p : Mouth.Scale) := Motion.result (task t x s p)

variable {t x s} {G : Parts t x} {f : Fin (width t x) → ℕ} {K : Grid F}

theorem masses (p : Mouth.Scale) (k : Fin (width t x)) :
    sizes t x s p k.val = Glow.volumes p s (label t x s) k := by
  rw [sizes,tab_in _ _ k.isLt,totalN,Glow.volumes,Mouth.mass]
  have e : (Glow.zone s (label t x s) k).toFinset =
      univ.filter (fun i => 0 < Lines.score s i ∧ label t x s i = k) := by
    ext i;rw [Set.mem_toFinset,mem_filter,and_iff_right (mem_univ _)];rfl
  rw [e,sum_filter]
  apply sum_congr rfl
  intro i _
  have u : (label t x s i).val =
      (if color t x s i.val < width t x then color t x s i.val else 0) := by
    unfold label Glow.tag
    split <;> simp [*]
  simp only [←u,Fin.val_inj,Lines.score];split_ifs <;> grind

theorem proper (a : Consent.Active t x) (b : Window.Stored (warehouse x) K) :
    Lines.Proper (core t x K) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,u⟩ := a.stored.full.ready
  exact Lines.proper (z:=start (Glow.full (warehouse x) K) 0) (Glow.drawn u b) _

end Glide
end NR15.Root.High

import NR15.Root.HighRange
import NR15.Root.HighFire

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]

variable {t : Stage F} {x : Digit.Frame F} {G : Parts t x} {f : Fin (width t x) → ℕ}
    {s : Search.Labels} {K : Grid F} {p : Mouth.Scale}
local notation "S" => Snapshot.live (t.read x)
local notation "D" => Snapshot.dual (t.read x)
local notation "B" => Snapshot.chosen (t.read x)
local notation "W" => markedCost t.charge (Snapshot.marks (t.read x))
local notation "A" => t.array.matrix

variable {j : ℕ}
local notation "Σ₀" => scale t x j
local notation "y₀" => result t x s (scale t x j)

theorem small (a : Consent.Active t x) (big : 4096*h₀ t < (S).card) :
    64*(∑ k, mass t x s Σ₀ k) ≤ (S).card * (Σ₀).2.2 := by
  have e := Nat.mul_le_mul_left 64 ((Glow.compact _ s (label t x s)).trans
    (total_volume (j:=j) a))
  apply e.trans
  have h := h₀_lower t
  change _ ≤ (S).card * (2*wide t*(h₀ t + j))
  have y : 64*10*t.rows ≤ (S).card * (2*(h₀ t+j)) := by
    nlinarith [Nat.mul_le_mul_right (h₀ t) big.le]
  linarith only [Nat.mul_le_mul_left (wide t) y]

theorem action (a : Consent.Sites t x G f) (big : 4096*h₀ t < (S).card)
    (marks : (t.read x).marks = B) :
    Summit.Shift t (t.read x) (t.read y₀) (limit t x) := by
  have l := choice (s:=s) (p:=Σ₀) a
  unfold limit
  split
  next z =>
    rw [all z,ordinary a z] at l
    exact Summit.regular (large big) a.forest.fits a.forest.paths ((query a).1.mp z) rfl rfl l
  next z =>
    rw [reduced a z] at l
    have q := a.choices
    rw [marks] at q
    exact Sparse.exceptional a.forest.fits a.forest.paths a.forest.reduced
      (congrArg Nat.succ (live_count ..)) (mt (query a).1.mpr z)
      (small a.working big) q rfl rfl l

theorem effect (a : Consent.Sites t x G f) (big : 4096*h₀ t < (S).card)
    (loc : Situated t x) (b : Window.Stored (warehouse x) K)
    (path : Search.Optimal (Lines.graph F) (Lines.prepare (core t x K)) s) :
    Glow.Effect (warehouse x) (warehouse y₀) (Digit.width x)
      (t.read y₀).dual S Σ₀ (quick t x = true) := by
  obtain ⟨n,U,H,c₁,c₂,C,R,P,o,m,g,c⟩ := a.working.stored.full.ready
  have q : n = Digit.width x := c.length.symm
  subst n
  obtain ⟨d,h,l⟩ := loc
  let z := warehouse x
  let X := start (Glow.full z K) 0
  have tr : Lines.Traced d R (Front.evalAt (Digit.width x) z.1.1.2) (issue t x) s :=
    Lines.trace (z:=X) (Glow.drawn c b) (Glow.shown_gap c b h) path
  have pt (i : Fin t.rows) (_ : i ∈ S) : strength t x i.val = Glow.grant (offer t x) (G.site i) := by
    rw [strength,tab_in _ _ i.isLt,Glow.grant,offer,a.forest.seat i]
    rfl
  have nm (i : Fin t.rows) (_ : i ∈ S) : names t x i.val = (G.site i).val :=
    (a.forest.seat i).symm
  have sig := Glow.signal c Consent.masks pt nm tr
  have y := fits (s:=s) (p:=Σ₀) a
  have valid : Feasible A W (t.read y₀).dual B S := y.valid
  have rd : Branched.Ready A W B S (Ordinary.shift (t.read y₀).dual (duration t x))
      (increase z t.rows x.1.1.2 (change t x s Σ₀)) := y.prepared
  rw [choice a] at valid rd ⊢
  let _ : Nonempty (↥S) := nonempty_coe_sort.mpr (card_pos.mp a.working.nonempty)
  exact Glow.advance (ord:=quick t x = true) c Consent.masks b.depth h l tr sig a.forest.fits (before a).1 (before a).2
    (cutoff big) (fun e => by exact ite_eq_left e) (fun e k u => ((admitted k).mp u).resolve_left e)
    (fun i _ => payment a i) rd valid

end Glide
end NR15.Root.High

import NR15.Fathom.Mass
import NR15.Fathom.Spans
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Fathom

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook
local notation "Y₀" => file n d κ
local notation "V₀" => Observed.ranges n κ D p₀
local notation "Z₀" => Fast.cache Y₀ V₀
local notation "P₀" => Old.area n κ


variable (h : Hull.Given n d N H Q κ D p₀ μ m)
include h

theorem growth (b : k < D.1) (l : cut D k ≤ o) (e : o ≤ t) (r : t < cut D (k+1)) :
    Mouth.mass p (P₀ o) ≤ Mouth.mass p (P₀ t) := by
  apply Mouth.monotone
  rcases e.eq_or_lt with w|w
  · rw [w]
  have x := h.sound.blocks.upper b
  have v := h.sound.blocks.same k b o l (e.trans_lt r)
  have u := h.sound.blocks.same k b t (l.trans e) r
  have g := h.proper (r.trans_le x)
  have a := h.proper ((e.trans_lt r).trans_le x)
  have z : Old.pin n κ o = Old.pin n κ t :=
    Fin.ext (a.addr.symm.trans ((v.trans u.symm).trans g.addr))
  exact (h.ordered.monotone _ _ w (r.trans_le x)).resolve_right
    (fun d => Set.disjoint_left.mp d (z.symm ▸ g.pivot) a.pivot)

theorem border_eq (p : Mouth.Scale) (b : k < D.1) (l : cut D k ≤ o) (e : o < cut D (k+1)) :
    borders n p κ D k ≤ o ↔ p.2.2 < Mouth.mass p (P₀ o) := by
  rw [borders,tab_in _ _ b]
  have z : query n p κ D k κ.1 = true := by simp [query,h.sound.blocks.upper b]
  obtain ⟨_,r,t⟩ := Bisect.spec z
  let u := border n p κ D k
  change query n p κ D k u = true at r
  change u ≤ _ ↔ _
  constructor
  · intro d
    have w : cut D k ≤ u := by
      have q := r
      simp [query,(d.trans_lt e).not_ge] at q
      exact q.1
    exact ((query_at w (d.trans_lt e)).mp r).trans_le (growth h b w d e)
  intro d
  by_contra! j
  have v : query n p κ D k (u-1) = false := t (show 0 < u by omega)
  have w : u-1 < cut D (k+1) := by
    by_contra! w
    simp [query,w] at v
  have f := (query_at (κ:=κ) (n:=n) (p:=p) (l.trans (Nat.le_sub_one_of_lt j)) w).mpr
    (d.trans_le (growth h b l (Nat.le_sub_one_of_lt j) w))
  exact Bool.false_ne_true (v.symm.trans f)


end NR15.Fathom

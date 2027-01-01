import FastLDMI.Tier.Contact.Warm

/-! # A proof-only serial witness for the intermediate hub rows -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Contact
open Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


open TimeSplit

def rows (o : Adapt.Output K k m) (A : Sq K m) : Rect K k m :=
  Matrix.of fun α => Pass.up (post o) α.val α.isLt.le A (o.hub α)

def canonical (o : Adapt.Output K k m) (A : Sq K m) (Z : Zones k m) :
    Sweep.Tables K k m where
  rows := rows o A
  last := Pass.up (post o) k le_rfl A
  contacts := Sweep.between A (Sweep.fans o.rho Z) (rows o A) Z


theorem chronology_alt (o : Adapt.Output K k m) (a : Alt P) (h : n ≤ k) :
    Alt (Pass.up (post o) n h P) := by
  induction n with
  | zero => exact a
  | succ n ih => exact post_alt (ih _) _ _

theorem at_time (o : Adapt.Output K k m) (Z : Zones k m) (a : Alt P) (h : n ≤ k) :
    Sweep.current P (Sweep.fans o.rho Z) (rows o P) n = Pass.up (post o) n h P := by
  induction n with
  | zero => rw [Sweep.current_start,Pass.up_zero]
  | succ n ih =>
    let α : Fin k := ⟨n,h⟩
    ext i j
    rw [Sweep.current_step _ _ _ α,ih α.isLt.le,Pass.up_step _ α,post,inverse,
      Rectangular.cell_formula (chronology_alt o a α.isLt.le),Sweep.term]
    simp only [rows,of_apply,Sweep.fans,Pi.neg_apply]
    ring

theorem canonical_spec (o : Adapt.Output K k m) (Z : Zones k m) (a : Alt P) :
    Sweep.Correct (Sweep.fans o.rho Z) o.hub Z P (canonical o P Z) := by
  refine ⟨?_,(at_time o Z a le_rfl).symm,rfl⟩
  intro α j
  change rows o P α j = Sweep.current P (Sweep.fans o.rho Z) (rows o P) α.val (o.hub α) j
  rw [at_time o Z a α.isLt.le]; rfl

theorem get (g : Sound z e D o) (a : Alt P)
    (h : Sweep.Starts (Reform.zones e F) i j n) :
    (canonical o P (Reform.zones e F)).contacts i j = Pass.up (post o) n h.1 P i j := by
  have b : Sweep.Local (Sweep.fans o.rho (Reform.zones e F)) (Reform.zones e F) := by
    intro α j u
    by_contra p
    exact u ((Reform.zone_at ..).mpr (g.localRow _ _ p))
  exact ((canonical_spec o _ a).get b h).trans
    (congrArg (fun A => A i j) (at_time o _ a h.1))

end
end FastLDMI.Tier.Contact

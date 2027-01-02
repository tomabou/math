import NR53.ThinWalk
import NR53.FlipMovePay

/-! Sparse size bounds are independent of all charges. They persist through a full motion, including the resetting of the source. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front

section
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}

def Light (S : Selection r) (z : Depot F) :=
  LeanAt z.1.1.1.1.1 (start z 0) ∧
    ∀ i : ↥S, z.1.2 i.val.val < z.1.1.1.1.2

theorem Light.at_start (a : Light S z) (l : z.1.1.1.1.1 = n) :
    LeanAt n (start z M) := by
  rw [← l]
  exact a.1

theorem Light.moved (a : Light S z) (u : Ready A w J S (Ordinary.shift L M) z) :
    Light S (Branched.moved z M) := by
  obtain ⟨n,U,H,v,e,D,R,P,f,m,g,c⟩ := u
  have j := walk (c.stacked M)
  have e := j.finished.2.2
  change (run z M).1.1.1.1.1 = z.1.1.1.1 at e
  constructor
  · have w := (a.at_start (M:=M) c.length).walk j
    rw [show (Branched.moved z M).1.1.1.1.1 = n from (congrArg Prod.fst e).trans c.length]
    exact w
  · intro i
    exact (a.2 i).trans_eq (congrArg Prod.snd e).symm

end

/-! At initialization each real part has exactly two axes and all surviving singleton tips lie on the row side. -/
section
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {l : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {N : Family F (Fin n) (Name p S)} {B : Hubs N (Name p S)}
  {e : LocalAxes J S ≃ Fin r} {place : End p S → Fin n}
  {y : Ordinary.Key F} {b : Mem ℕ} {Y : Mat F r p}

theorem light_seed (q : SignedChart Y e w L B place f y.1)
    (a : ∀ i : ↥S, y.2 i.val.val < y.1.1.1.2) : Light S (seed y) := by
  refine ⟨?_,a⟩
  rw [show (seed y).1.1.1.1.1 = n from q.layout.length]
  exact (neat q.layout).mpr (thin_start q.toPhysical.old_tags (fun _ => rfl))

theorem light_init {x : Launch.Task F} {c : Fin x.1.pairs → ℤ} (a : Launch.Starts x c) :
    Light (Launch.current x (Launch.prepare x)).live (fieldAt x).1 := by
  obtain ⟨f,t⟩ := Legs.correct (Launch.data x) (Launch.start x).dual a.pos (fun i => rfl) a.weak
  have h := (Legs.initial_correct (Launch.data x) (Launch.start x).dual a.pos (fun i => rfl) a.weak).1
  let s := Legs.solved (Launch.data x)
  have valid : Valid s := (same_completed f.plane _ _).mpr h.basis
  obtain ⟨o⟩ := valid.order
  have p := Order.physical s.1 o valid
  let u := (Legs.beginTable (Launch.data x)).2.1
  let v := (Legs.beginTable (Launch.data x)).2.2
  have w := signed_price (x:=(post s u v).1) f t h p o.place.surjective (o.flat _).input (o.pivot_cost u v)
  apply light_seed (y:=post s u v) w
  intro i
  change Ordinary.slots _ _ _ < rowCount _
  rw [o.slot i]
  have b := (o.units i).isLt
  simp only [unitName,o.place_val,Order.number,leg,Bool.false_eq_true,↓reduceIte,rowCount]
  omega

end

end NR53.Branched

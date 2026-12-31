import Rank2.Forest.BalancedVault
import Rank2.Forest.Stand
import Rank2.Forest.GroupDonorRun

/-! Simultaneously changing every normalized complementary panel.
The chosen predecessor is always a discrete donor, including the
empty donor used at a newly activated component. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Matrix Code Run Internal Charge
open Rank2.Forest.Frame
open scoped Classical

variable {m p : ℕ} {I T : Type} {Y Z : Memory m p}
    {f : Y.nodes → Z.nodes} {e : I → Line m} {q : T → Line m}

structure Renovate (Y Z : Memory m p) (e : I → Line m) (q : T → Line m) where
  home : Y.nodes → Z.nodes
  carry : Carries Y.forest Z.forest home

namespace Renovate

variable (r : Renovate Y Z e q)

def source (j : Z.nodes) := donor r.home j

def received (d : Donation.Selection r.home) (j : Z.nodes) : Turn I (Line m) T :=
  ⟨e,q,Space.block (Y.portion (d.chosen j)),Space.block (Z.forest.set j),
    fun _ h => d.inside r.carry _ _ h⟩

def atNode (j : Z.nodes) : Turn I (Line m) T :=
  ⟨e,q,Space.block (Y.portion (r.source j)),Space.block (Z.forest.set j),
    fun _ h => r.carry.donated _ _ h⟩

variable [Fintype I] [Fintype T] {K : Type} [Field K]
    {U : Matrix I (Line m) K} {V : Matrix (I ⊕ T) (Line m) K}

omit [Fintype I] [Fintype T] in
theorem columns (j : Z.nodes) :
    Fintype.card (r.atNode j).Added ≤ 2*(added Y Z + number (rise Y Z)) := by
  let D := Charge.Added (Y.portion (r.source j)) (Z.forest.set j)
  let f : (r.atNode j).Added → Fin 2 × D := fun d =>
    (d.val.2,⟨d.val.1,d.property⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨i,a⟩,h⟩ ⟨⟨j,b⟩,g⟩ he
    have h₁ : a = b := congrArg Prod.fst he
    have h₂ : i = j := congrArg (fun z => z.2.val) he
    subst j b
    rfl
  have hs := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_fin] at hs
  exact hs.trans (Nat.mul_le_mul_left _ (r.carry.donors j))

def steps (T : Type) [Fintype T] (Y Z : Memory m p) :=
  2*(Fintype.card T + 2*(added Y Z + number (rise Y Z)))

theorem quota (he : Function.Injective e) (j : Z.nodes) :
    Fintype.card (r.atNode j).Steps ≤ steps T Y Z :=
  ((r.atNode j).step_count he).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (r.columns j) _))

abbrev Names (Z : Memory m p) (e : I → Line m) (j : Z.nodes) :=
  Frame.Labels (Slots (Z.forest.set j) e) (Line m)

abbrev Bundle (Z : Memory m p) (e : I → Line m) (j : Z.nodes) :=
  Program.Live (Slots (Z.forest.set j) e) (Line m)

/-- The order used by the physical directory, independently of node types. -/
@[instance_reducible] def keys (Z : Memory m p) : Online.Address Z.nodes where
  span := m
  key i := (Z.forest.tree i).root.val
  lt i := (Z.forest.tree i).root.isLt
  inj := by
    intro i j h
    have hi : Z.forest.set i (Z.forest.tree i).root = true := (Z.forest.tree i).mem
    rw [show (Z.forest.tree i).root = (Z.forest.tree j).root from Fin.ext h] at hi
    exact Z.cover.unique hi (Z.forest.tree j).mem

def order (Z : Memory m p) : List Z.nodes :=
  @Online.ordered _ (keys Z) Finset.univ

@[simp] theorem mem_order (Z : Memory m p) (i : Z.nodes) : i ∈ order Z := by
  simp [order]

theorem perm_order (Z : Memory m p) :
    (order Z).Perm Finset.univ.toList := by
  let _ := keys Z
  apply (List.perm_ext_iff_of_nodup (Online.nodup_ordered _) (Finset.nodup_toList _)).mpr
  simp

abbrev Storage (Z : Memory m p) (e : I → Line m) :=
  Vault (Names Z e) (Bundle Z e) (order Z)

variable [Online.Address I] [Online.Address T]

def applyFrom [DecidableEq I] [DecidableEq T] {A : Wire}
    (d : Donation.Selection r.home) (l : Stands A Y e)
    (y : Bank A I (Line m)) (z : Bank A (I ⊕ T) (Line m)) :
    Flow A (fun v : Storage Z (Sum.elim e q) => v.wire) :=
  Flow.balanced (L := Names Z (Sum.elim e q)) (V := Bundle Z (Sum.elim e q))
    (fun j =>
      let s := Stands.readAt l (d.chosen j)
      (r.received d j).update s.labels s.view y z) (order Z)

def applyAll [DecidableEq I] [DecidableEq T] {A : Wire} (l : Stands A Y e)
    (y : Bank A I (Line m)) (z : Bank A (I ⊕ T) (Line m)) :
    Flow A (fun v : Storage Z (Sum.elim e q) => v.wire) :=
  r.applyFrom (Donation.expected r.home) l y z

def load (z : Storage Z e) : Stands z.wire Z e :=
  fun j =>
    let o := z.get j (by simp)
    ⟨o.1,Program.Input.read (.seq o.2 .snd)⟩

end Renovate
end Rank2.Forest.Space

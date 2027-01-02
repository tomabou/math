import NR53.PostFinal

/-! Real leaf changes omit the deleted units. Read the old matrix only on selected rows, one cell at a time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}

def realSwitch (o : Switch) : Switch :=
  (o.1,o.2.1,o.2.2.1,o.2.2.2.1,o.2.2.1.2)

theorem Names.real_bits (j : Names a v) (b : Masks l J S) (c : Masks u K T) (i : Fin n) :
    bits (realSwitch ((p,r,n),v,l,u)) i.val = true ↔ i ∈ a.order (J ∆ K) := by
  have u' : Masks (u.1,l.2) K S := ⟨c.pair,b.one⟩
  rw [realSwitch,j.bits_at b u',Layout.used,List.mem_append]
  exact or_iff_left fun w => by
    obtain ⟨j,h,_⟩ := a.single.mp w
    exact h j.property

def page (y : Flip.Packet F) : Grid F :=
  rectangle y.2.1.1 y.1.1.1 fun i j => Flip.cell y.1.1 (y.2.1.2 i) j

def gather (y : Flip.Packet F) := Flip.writeRows y.2.1.2 (page y) y.2.1.1

theorem Names.gather_at (j : Names a v) (b : Masks l J S) (c : Masks u K T)
    (z : Flip.Encodes x.1 C side) (i : Fin n) (h : i ∈ a.order (J ∆ K)) (k : Fin n) :
    gather (Flip.build (instruction (revision n r p v l u x))) i.val k.val = C i k := by
  let Y := instruction (revision n r p v l u x)
  let G := Flip.build Y
  have eq : Y.1.1 = n := z.size
  have s : Lists Y.2 n G.2.1 := by
    change Lists Y.2 n (enumerate Y.2 Y.1.1)
    rw [eq]
    exact enumerate_spec _ _
  obtain ⟨d,f,g⟩ := s.all i.val i.isLt ((j.bits_at b c i).mpr (List.mem_append_left _ h))
  have a₀ : i.val = G.2.1.2 d := g.symm
  have k' : k.val < G.1.1.1 := k.isLt.trans_eq eq.symm
  change gather G _ _ = _
  rw [gather,a₀,Flip.writes _ s.inject d f,page,rectangle_in _ f k',g]
  exact z.read i k

def boundPacket (n : ℕ) (t : Replace.Packet F) : Replace.Packet F :=
  (t.1,(n,t.2.1.2),t.2.2)

def orderJob (y : Revision F) (t : Replace.Packet F) : Postorder.Job F :=
  (boundPacket y.1.1.2.2 t,y.2.2,bits (realSwitch y.1),gather (Flip.build (instruction y)))

def orderTag (n : ℕ) (t : Replace.Packet F) : Spin.Archive F (Fin n) :=
  ⟨boundPacket n t,Equiv.refl _⟩

end NR53.Branched

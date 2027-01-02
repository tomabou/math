import NR15.Tier.HkMeld
import NR15.Tier.HfPair
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log NR15.Radius
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d : ℕ} [NeZero n] [NeZero m]
  {i j : Fin n} {e : Fin m ↪ Fin n} {u v : Fin m} {w : Fin m → F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F} {X Y : Matrix (Fin m) (Fin m) F}
  {z g : Log.Book F} {entry : Log.Entry F} {f : Mem ℕ} {U V : Set (Fin n)}
  {κ κ' : Replace.Packet F} {κ₀ : Replace.Packet F} {μ : Fin n → Prop} {ν : Fin m → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

variable {u₀ v₀ : Route F n (Fin n)} {σ₀ : Fin n → Bool} {stops : Set ℕ}
    {δ : ℤ} {G C M N D P₀ Q₀ : Matrix (Fin n) (Fin n) F}
variable {A' B' C' M' N' P' Q' : Matrix (Fin n) (Fin n) F}


def Cell (e : Fin m ↪ Fin n) (a : ℕ)
    (G A B P Q : Matrix (Fin n) (Fin n) F) (z : Ledger F) :=
  ∃ C X Y, Traces a X z.1 ∧ Traces a Y z.2 ∧
    Localized (Set.range e) C (inflate e X) (inflate e Y) P Q ∧
    Product G A B (inflate e X) (inflate e Y) P Q C

def Grouped (U : Set (Fin n)) (d : ℕ)
    (G A B P Q : Matrix (Fin n) (Fin n) F) (z : Ledger F) :=
  ∃ C M N, Traces d M z.1 ∧ Traces d N z.2 ∧
    Localized U C M N P Q ∧ Product G A B M N P Q C

variable {s t₀ : Ledger F}

theorem Cell.plain (u : IsUnit A) (h : Commute A G) (v : Forest.Block (Set.range e) A) :
    Cell e a G A A 1 1 (Log.blank F,Log.blank F) := by
  refine ⟨A,1,1,Traces.trivial,Traces.trivial,?_⟩
  rw [inflate_one]
  exact ⟨Localized.plain v,Product.plain h u⟩

theorem Grouped.empty :
    Grouped U d G 1 1 1 1 (Log.blank F,Log.blank F) :=
  ⟨1,1,1,Traces.trivial,Traces.trivial,Localized.plain trivial_block,
    Product.plain (Commute.one_left _) isUnit_one⟩

theorem Grouped.append (h : Grouped U d G A B P₀ Q₀ s)
    (v : Cell e a G A' B' P' Q' t₀) (q : Disjoint U (Set.range e))
    (j : ∀ i, f i.val = (e i).val) (l : ∀ i, (e i).val < d ↔ i.val < a) :
    Grouped (U ∪ Set.range e) d G (A*A') (B*B') (P₀*P') (Q₀*Q')
      (Log.ledger f s t₀) := by
  obtain ⟨C,M,N,p,b,u,w⟩ := h
  obtain ⟨D,X,Y,x,y,a,t⟩ := v
  exact ⟨_,_,_,p.append x j l,b.append y j l,u.mul a q,w.mul t u a q⟩

theorem Grouped.action (h : Grouped U d G A B P₀ Q₀ s) (v : B * D = G * A) :
    ∃ M N, Traces d M s.1 ∧ Traces d N s.2 ∧ IsUnit M ∧ IsUnit N ∧
      IsUnit P₀ ∧ IsUnit Q₀ ∧ D = (N*Q₀)⁻¹ * G * (M*P₀) := by
  obtain ⟨C,M,N,p,b,_,w⟩ := h
  exact ⟨M,N,p,b,w.oldV,w.newV,w.oldW,w.newW,w.act v⟩

end NR15.Reel

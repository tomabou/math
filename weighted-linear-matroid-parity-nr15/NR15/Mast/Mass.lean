import NR15.Mast.Record
import NR15.Flag.AuxNode
import NR53.RestitchMarks
import NR53.InitLabPeriodCap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mast

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset
open NR53.Phys NR53.Front NR53.Phys.Bands NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched.Rescan.Period
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n r t : ℕ}
  {p s π : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {a : Fin n → Fin n} {x : Cabinet F}
  {z : Roll.Layer F} {T : Fin n → FamilyOut F (Fin n)} {b₀ : Replace.Packet F} {e : ℕ}
open NR15.Flag
variable {γ : Fin n → Bool} {N R H D : ℕ}

def layer (N R H : ℕ) (x : Cabinet F) (i : Fin n) (r : ℕ) :=
  (Aux.nodes n x).filter fun a => i ∈ Aux.region x a ∧
    2*N*(H+1) < Aux.scaled N R x a ∧ r ≤ a.2

theorem top_level (q : Aux.tall N R H D n x) (i : Fin n) :
    #(layer N R H x i 0) ≤ D :=
  (card_le_card (monotone_filter_right _ (fun _ _ b => ⟨b.1,b.2.1⟩))).trans (q i)

theorem At.large (q : At x r h L j) (u : d.Points h L) (m : j ∈ L)
    (co : ∀ i, γ i = true ↔ i.val < Level.count x) (g : 0 < N)
    (b : 2*(H+1) < #(rows γ L)) (v : i ∈ L) :
    (j,r) ∈ layer N R H x i r := by
  have a : Aux.region x (j,r) = L.toFinset := by simp only [Aux.region,q.site]
  have c : Aux.black x (j,r) = rows γ L := by
    ext i
    simp [Aux.black,a,in_rows,co]
  have f : #(rows γ L) ≤ L.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    exact card_le_card fun i b => Set.mem_toFinset.mpr (in_rows.mp b).1
  have w : Packing.IndexStack.wide j L :=
    (Branched.Restitch.width_wide m).mpr (by omega)
  refine mem_filter.mpr ⟨Aux.mem_nodes.mpr ⟨q.bound u _ m,?_⟩,?_,?_,le_rfl⟩
  · change Packing.IndexStack.wide j (Level.cell x r j)
    rwa [← q.site]
  · rwa [a,Set.mem_toFinset]
  rw [Aux.scaled,c]
  have l := Nat.mul_lt_mul_of_pos_left b g
  rw [← Nat.mul_assoc,Nat.mul_comm N 2] at l
  exact l.trans_le (Nat.le_add_right ..)


end NR15.Mast

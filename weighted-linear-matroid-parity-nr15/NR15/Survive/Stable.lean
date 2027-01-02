import NR15.Probes.Search
import NR15.DP.Socket
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}
variable {opt : Option Test} {rep : ℕ → ℕ} {β : Bool}
variable {steps : ℕ → Level M} {cost : ℕ → Widths}
variable {Q E U : Finset ℕ} {s : ℕ → ℕ} {H₀ Y₀ Z₀ : Columns F} {a₀ b₀ : Col F}
  {χ : ℕ → Bool}


namespace Final
variable (f₀ : Final M q rep)
include f₀

theorem leading (w : Best R (Pair V A a₀ b₀) Q)
    (sw : Switch R V A H₀ M.old Q E)
    (u₀ : U ⊆ living R V H₀ a₀ b₀ Q)
    (head : Heads (V ∩ U) s) (grow : Coarsens (V ∩ U) rep s)
    (dag : DP.Open U (V ∩ U) Z₀)
    (ok : ∀ i ∈ V ∩ U, i ∉ E → χ i = M.ink i ∧ ∀ j ∈ U, Z₀ i j = DP.act Q j (Y₀ j) (A i))
    (β : Bool) (m : i ∈ colored χ (leaders (V ∩ U) s) β) :
    rep i ∈ activeSet M rep β ∩ awake M.old R V A a₀ b₀ Q ∪ (Q ∩ V).image rep := by
  obtain ⟨h,z⟩ := mem_colored.mp m
  obtain ⟨a,b⟩ := mem_inter.mp (head.leaders_iff.mp h).1
  by_cases d : rep i ∈ (Q ∩ V).image rep
  · exact mem_union_right _ d
  have y := (sw.wake w.sub (mem_living.mp (u₀ b))).to_leader f₀.coarse f₀.classes M.dag w a d
  refine mem_union_left _ (mem_inter.mpr ⟨mem_colored.mpr ⟨f₀.head.self_mem a,?_⟩,mem_awake.mpr y⟩)
  intro t
  have sr : U ⊆ R := fun _ h => (mem_living.mp (u₀ h)).row.1
  have r := f₀.classes.survivor M.dag M.colored w.sub sr head grow dag
    (E:=V ∩ E) (Y:=Y₀) (ψ:=χ)
    (fun i l v => ok _ l (fun e => v (mem_inter.mpr ⟨(mem_inter.mp l).1,e⟩)))
    (i:=i) (mem_dark.mpr ⟨h,z t⟩)
  rcases mem_union.mp r with l|l
  · exact (mem_dark.mp l).2
  obtain ⟨j,hj,eq⟩ := mem_image.mp l
  apply False.elim
  apply d
  rcases mem_union.mp hj with p|p
  · exact mem_image.mpr ⟨j,p,eq⟩
  obtain ⟨a,b⟩ := mem_inter.mp p
  obtain ⟨k,t,_,same,_⟩ := sw.change _ a b
  exact mem_image.mpr ⟨k,t,(f₀.coarse _ (mem_inter.mp t).2 _ a same).trans eq⟩

theorem stable (w : Best R (Pair V A a₀ b₀) Q)
    (sw : Switch R V A H₀ M.old Q E)
    (u₀ : U ⊆ living R V H₀ a₀ b₀ Q)
    (head : Heads (V ∩ U) s) (grow : Coarsens (V ∩ U) rep s)
    (dag : DP.Open U (V ∩ U) Z₀)
    (ok : ∀ i ∈ V ∩ U, i ∉ E → χ i = M.ink i ∧ ∀ j ∈ U, Z₀ i j = DP.act Q j (Y₀ j) (A i))
    (β : Bool) :
    (colored χ (leaders (V ∩ U) s) β).card ≤
      (activeSet M rep β ∩ awake M.old R V A a₀ b₀ Q).card + (Q ∩ V).card := by
  have z := image_subset_iff.mpr fun i h => f₀.leading w sw u₀ head grow dag ok β (i:=i) h
  have a := (card_le_card z).trans (card_union_le ..)
  rw [card_image_of_injOn ((grow.inj head).mono
    (show (↑(colored χ (leaders (V ∩ U) s) β) : Set ℕ) ⊆ ↑(leaders (V ∩ U) s)
      from fun _ k => (mem_colored.mp k).1))] at a
  exact a.trans (Nat.add_le_add_left card_image_le _)

end Final

end Wire
end NR15.WP

import NR15.Survive.Transition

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


theorem Final.failed (f₀ : Final M q rep)
    (u₀ : U ⊆ R)
    (head : Heads (V ∩ U) s) (grow : Coarsens (V ∩ U) rep s)
    (dag : DP.Open U (V ∩ U) Z₀)
    (ok : ∀ i ∈ V ∩ U, χ i = M.ink i ∧ ∀ j ∈ U, Z₀ i j = A i j)
    (β : Bool) :
    (colored χ (leaders (V ∩ U) s) β).card ≤ (activeSet M rep β ∩ R).card := by
  have z : (colored χ (leaders (V ∩ U) s) β).image rep ⊆ activeSet M rep β ∩ R := by
    apply image_subset_iff.mpr
    intro i m
    obtain ⟨h,y⟩ := mem_colored.mp m
    obtain ⟨a,b⟩ := mem_inter.mp (head.leaders_iff.mp h).1
    have r := f₀.head.self_mem a
    refine mem_inter.mpr ⟨mem_colored.mpr ⟨r,?_⟩, M.dag.sub (f₀.head.leaders_iff.mp r).1⟩
    intro t
    have v := f₀.classes.survivor M.dag M.colored (P:=∅) (empty_subset _) u₀ head grow dag
      (E:=∅) (Y:=0) (ψ:=χ) (fun i l _ =>
      ⟨(ok i l).1,fun j u => by simpa [DP.act,DP.read] using (ok i l).2 j u⟩)
      (i:=i) (mem_dark.mpr ⟨h,y t⟩)
    simpa [mem_dark] using (mem_dark.mp (show rep i ∈ dark (leaders V rep) M.ink by simpa using v)).2
  have a := card_le_card z
  rw [card_image_of_injOn ((grow.inj head).mono
    (show (↑(colored χ (leaders (V ∩ U) s) β) : Set ℕ) ⊆ ↑(leaders (V ∩ U) s)
      from fun _ k => (mem_colored.mp k).1))] at a
  exact a

theorem Solved.noHit {mask : Mem Bool} (h : Solved M G C xs q r H T none)
    (ms : Mask (V ∩ U) mask) (u₀ : U ⊆ R)
    (dag : DP.Open U (V ∩ U) Z₀)
    (ok : ∀ i ∈ V ∩ U, χ i = M.ink i ∧ ∀ j ∈ U, Z₀ i j = A i j) :
    Retained M G U ∅ r Z₀ χ mask T := by
  obtain ⟨rep,f₀,part⟩ := h.finals ms
  have u := (h.outcome.reindex ms).1
  have c : Cuts U (V ∩ U) Z₀ rep := by
    intro i m
    obtain ⟨C,e⟩ := f₀.classes.cuts M.dag i (mem_inter.mp m).1
    obtain ⟨D,r⟩ := C.restrict (B:=Z₀) u₀
      (fun i y => (ok i (inter_subset_inter C.sub (Subset.refl U) y)).2)
    exact ⟨D,r.trans ((congrArg (· ∩ U) e).trans (cell_inter ..).symm)⟩
  refine ⟨u,c.classes dag part u.toHeads,?_⟩
  intro β
  have v := f₀.failed u₀ u.toHeads (fun _ a _ b => (part _ a _ b).mp) dag ok β
  have a := h.charge _ f₀ β
  rw [show H = R from h.remain] at a
  omega
end Wire
end NR15.WP

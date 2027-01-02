import NR15.Survive.Decode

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


variable {mask : Mem Bool}

def reindex (M : Model R V A) (r : Reply F) (mask : Mem Bool) :=
  seed (tableKeys ((M.tickets,mask),readerKeys M r))

theorem Outcome.reindex (a : Outcome M C q r xs opt)
    (ms : Mask (V ∩ U) mask) :
    Origin (V ∩ U) (Wire.reindex M r mask) ∧
      DP.Partition (V ∩ U) q.key (Wire.reindex M r mask) := by
  obtain ⟨h,w⟩ := registration ms (fun i l => M.small i (mem_inter.mp l).1) (readerKeys M r)
  refine ⟨h,fun i z j t => ?_⟩
  rw [← a.label (mem_inter.mp z).1,← a.label (mem_inter.mp t).1]
  exact w i z j t

def Retained (M : Model R V A) (G U Q : Finset ℕ) (r : Reply F)
    (Z₀ : Columns F) (χ : ℕ → Bool) (mask : Mem Bool) (T : Caps) :=
  Origin (V ∩ U) (reindex M r mask) ∧ Classes U (V ∩ U) Z₀ (reindex M r mask) ∧
  ∀ β, (T β).card + 2*(colored χ (leaders (V ∩ U) (reindex M r mask)) β).card ≤
    2*(old M β).card + 2*((extra M G β).card + (Q ∩ V).card)

theorem Solved.finals (h : Solved M G C xs q r H T opt) (ms : Mask (V ∩ U) mask) :
    ∃ rep, Final M q rep ∧ DP.Partition (V ∩ U) rep (reindex M r mask) := by
  obtain ⟨rep,v⟩ := exists_grouped q
  have e₀ := (h.outcome.reindex ms).2
  exact ⟨_,⟨h.prev,v.2.1,v.1⟩,fun _ a _ b =>
    (v.2.1 _ (mem_inter.mp a).1 _ (mem_inter.mp b).1).symm.trans (e₀ _ a _ b)⟩

theorem Solved.transfer (h : Solved M G C xs q r H T (some t))
    (ms : Mask (V ∩ U) mask)
    (w : Best R (Pair V A (C t.2.1) (C t.2.2)) Q)
    (sw : Switch R V A H₀ M.old Q E)
    (best : Pair V H₀ (C t.2.1) (C t.2.2) Q)
    (u₀ : U ⊆ living R V H₀ (C t.2.1) (C t.2.2) Q)
    (dag : DP.Open U (V ∩ U) Z₀)
    (col : ∀ i ∈ V ∩ U, i ∉ E → χ i = M.ink i)
    (proj : ∀ i ∈ U, Project V H₀ (C t.2.1) (C t.2.2) Q i (Y₀ i))
    (val : ∀ i ∈ V ∩ U, ∀ j ∈ U, Z₀ i j = DP.act Q j (Y₀ j) (H₀ i)) :
    Retained M G U Q r Z₀ χ mask T := by
  obtain ⟨rep,f₀,part⟩ := h.finals ms
  have u := (h.outcome.reindex ms).1
  have l : U ⊆ R := fun _ a => (mem_living.mp (u₀ a)).row.1
  have c := sw.cells f₀.coarse (f₀.classes.cuts M.dag)
  refine ⟨u,(c.residual best w.sub l proj val).classes dag part u.toHeads,?_⟩
  intro β
  have a := h.charge _ f₀ β
  obtain ⟨P,g,eq⟩ := h.remain
  rw [eq,g.unique w] at a
  have b : Coarsens (V ∩ U) rep (reindex M r mask) := fun _ v _ y => (part _ v _ y).mp
  have d₀ := f₀.stable w sw u₀ u.toHeads b dag (χ:=χ) (Y₀:=Y₀) (fun i hi n =>
    ⟨col i hi n,fun j hj => by
      have r : DP.read Q (Y₀ j) (H₀ i) = DP.read Q (Y₀ j) (A i) :=
        read_congr (fun _ _ => rfl) fun k y => sw.same _ (mem_inter.mp hi).1 n _ (w.sub y)
      rw [val _ hi _ hj,DP.act,r,sw.same _ (mem_inter.mp hi).1 n _ (l hj)];rfl⟩) β
  omega

end Wire
end NR15.WP

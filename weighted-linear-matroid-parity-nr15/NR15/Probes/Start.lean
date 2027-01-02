import NR15.Probes.Trials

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


def original (F : Type) [Field F] (marks : Mem ℕ) : Reply F :=
  ((0,0,0),(marks,Forest.zero),Atlas.blank F)

theorem desk (w : Stock M marks tips) (v : Original M p) :
    M.Desk 0 [] p (original F marks) := by
  refine ⟨rfl,Clear.start M.heap (v.key.trans w.keys.symm) ?_ ?_,Atlas.blank_lists⟩
  · intro i y
    rw [w.keys]
    by_cases h : i ∈ V
    · exact (M.heads.low _ h).trans_lt y
    rw [w.gen.unmarked _ h];exact y
  intro i y
  rw [w.keys,w.gen.unmarked _ (fun z => (M.small i z).not_ge (M.ordered.trans y))]

theorem waking (v : Original M p) (C : Columns F) (D : Level M)
    (h : ∀ i ∈ G, D.cut ≤ i) (e₀ : ∀ i ∈ G, i < M.tickets) :
    ∃ q, Apart D.start p q ∧ q.key = p.key ∧ Agreed D G C q ∧
      ∀ i, D.cut ≤ i → i < M.tickets → i ∉ G → q.Fresh (D.key i) := by
  induction G using Finset.induction_on with
  | empty =>
    exact ⟨p,.refl ..,rfl,fun _ h => False.elim (notMem_empty _ h),
      fun i a _ _ => v.slot D i a⟩
  | @insert i s l ih =>
    have a := h i (mem_insert_self ..)
    have b := e₀ i (mem_insert_self ..)
    obtain ⟨q,t,x,y,u₀⟩ := ih (fun _ z => h _ (mem_insert_of_mem z))
      (fun _ z => e₀ _ (mem_insert_of_mem z))
    obtain ⟨o,_,k,eq,tag,fr⟩ := activate (u₀ i a b l) (C i)
      (show D.start ≤ D.key i by rw [Level.extra a];exact Nat.le_add_right ..) (D.lt b)
    refine ⟨o,t.trans k,eq.trans x,?_,?_⟩
    · intro j z
      rcases mem_insert.mp z with rfl|r
      · exact tag
      exact (y _ r).later k.next
    intro j hj j₀ r
    have r₀ : j ≠ i ∧ j ∉ s := by simpa [not_or] using r
    exact fr _ (fun s => r₀.1 (D.inj j₀ b s)) (u₀ j hj j₀ r₀.2)

theorem begin_top (v : Original M p) (w : Stock M marks tips)
    (a : Running sys k D (original F marks) p f) (h : Table D G C vecs) :
    ∃ (q : Atlas R V A) (Z Y : Type) (chan : Channel F Z) (box : Station D Z Y) (y : Y),
      Works sys k chan (box.see y) (original F marks) ∧ Safe chan ∧ Behavior chan box ∧
      Ready box q y ∧ Agreed D G C q ∧ q.key = M.old ∧
      M.Desk 0 [] q (original F marks) ∧ ∀ o T, box.budget q o T y ≤ f T := by
  obtain ⟨Z,Y,chan,box,u,h₀,w₀,b,s,t⟩ := a
  obtain ⟨q,e,l,g,_⟩ := waking v C D h.low h.small
  exact ⟨q,Z,Y,chan,box,u,h₀,w₀,b,⟨b.later s.ok e,s.log,s.safe⟩,g,l.trans v.key,
    WP.Desk.refresh (desk w v) l,fun o T => (b.cheaper s.ok e _ _).trans (t o T)⟩

end Wire
end NR15.WP

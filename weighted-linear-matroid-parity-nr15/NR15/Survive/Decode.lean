import NR15.Survive.Minimum
import NR15.Run.Array
import NR15.WP.Retrieve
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


abbrev Identification := (ℕ × ℕ) × Heap

def identifiers (a : Identification) := tab 0 a.1.1 (Heap.label a.1.2 a.2)
theorem quick_identifiers :
    Quick F (fun a : Identification => a.1.1*(a.1.2+1)) identifiers := by
  exact Quick.array (F:=F) (X:=Identification) (Y:=ℕ) (d:=fun a => a.1.2)
    (n:=fun a => a.1.1) (f:=fun a => Heap.label a.1.1.2 a.1.2 a.2) (z:=fun _ => 0)
    (by circuit) (by circuit) (Quick.jump (F:=F) (X:=Identification × ℕ) _ (d:=fun a => a.1.2.2) (i:=fun a => seed a.1.2.1 a.2) (n:=fun a => a.1.1.2) (by circuit) (by circuit) (by circuit)
      (fun _ => rfl)) (fun _ => le_refl _)

def readerKeys (M : Model R V A) (r : Reply F) := identifiers ((M.tickets,M.conf.1.1),r.2.1)

theorem Outcome.clean (h : Outcome M C q r xs opt) :
    Clear M.names M.conf.1.1 r.2.1 q := by
  induction h with
  | stop h => exact h.clean
  | skip _ _ ih => exact ih
  | win h => obtain ⟨_,d,_⟩ := h;exact d.clean

theorem Outcome.label (h : Outcome M C q r xs opt) (l : i ∈ V) :
    readerKeys M r i = q.key i :=
  (tab_in _ _ (M.small i l)).trans (congrFun h.clean.key i)

theorem Outcome.number (h : Outcome M C q r xs opt) :
    r.1.1 = opt.elim 0 (fun t => t.1+1) := by
  induction h with
  | stop h => exact h.num
  | skip _ _ ih => exact ih
  | win h => obtain ⟨_,d,_⟩ := h;exact d.num

theorem Outcome.failed (h : Outcome M C q r xs .none) :
    ∀ t ∈ xs, lost R V A C t := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    cases h with
    | skip l v =>
      intro y m
      rcases List.mem_cons.mp m with rfl|a
      · exact l
      exact ih v y a

theorem Outcome.winning (h : Outcome M C q r xs (some t)) :
    M.Hit (t.1+1) [] q r (C t.2.1) (C t.2.2) ∧
    ∃ ys zs, xs = ys ++ t :: zs ∧ ∀ y ∈ ys, lost R V A C y := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | win h => exact ⟨h,[],_,rfl,by simp⟩
    | skip m h =>
      obtain ⟨a,ys,zs,e,v⟩ := ih h
      refine ⟨a,x::ys,zs,by rw [e,List.cons_append],?_⟩
      intro y l
      rcases List.mem_cons.mp l with rfl|h
      · exact m
      exact v y h

abbrev ReplyIn (F X : Type) := (ℕ × ℕ) × Mem Bool × X × Reply F
def actual (a : ReplyIn F X) : CodeIn F X :=
  ((a.1.2,a.2.2.2.2.1,a.2.2.2.2.2),(a.1.1,a.2.1),a.2.2.1,a.2.2.2.1.2)
def report (sens : Sensor F X) (a : ReplyIn F X) :=
  (a.2.2.2.1.1,identifiers (a.1,a.2.2.2.2.1),retrieve sens (actual a))
def charge (sens : Sensor F X) (a : ReplyIn F X) := Atlas.bill sens (actual a)

theorem quick_report (sens : Sensor F X) : Quick F (charge sens) (report sens) := by
  have a := Quick.fixed (F:=F) (X:=ReplyIn F X) (charge sens) Fixed.var
  have m := a.thenFixed (show Fixed F (fun x : ReplyIn F X => (x.1,x.2.2.2.2.1)) by circuit)
  have z := (Quick.fixed (charge sens) (show Fixed F (actual (F:=F) (X:=X)) by circuit)).after
    (quick_retrieve sens) (fun _ => le_refl _)
  refine a.second.second.second.first.first.pair ((m.after quick_identifiers ?_).pair z)
  intro i
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right ..) _)

variable {mask : Mem Bool} {x : X}
def selected (M : Model R V A) (sens : Sensor F X) (mask : Mem Bool) (x : X) (r : Reply F) :=
  (report sens ((M.tickets,M.conf.1.1),mask,x,r)).2.2

theorem winner (h : Outcome M C q r xs (some t)) (c : A = sens.value x)
    (b : ∀ i ∈ R, i < M.tickets) (u₀ : Mask V mask) :
    ∃ Q, Best R (Pair V A (C t.2.1) (C t.2.2)) Q ∧ Mask Q (selected M sens mask x r) := by
  subst A
  obtain ⟨W,d₀,y₀⟩ := h.winning.1
  exact Atlas.correct sens M.dag b q d₀.clean u₀ d₀.book y₀

end Wire
end NR15.WP

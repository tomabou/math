import NR15.Root.HighWalkCost
import NR15.Root.HighChart
import NR53.AxialCode

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Range
open NR53.Forest NR53.Phase
variable {F : Type} [Field F] [DecidableEq F]

abbrev Page (F : Type) := Input F × TreeData
abbrev Data (F : Type) := Legs.Data F × Mem ℕ × Mem Tree.Jumps
abbrev prep (x : Page F) : Data F :=
  ((x.1,x.2.2.1),owner x.1.rows x.2,Tree.paths x.1.rows x.2)
def value (g : Data F) (a b : ℕ) : ℤ :=
  g.1.2 a + g.1.2 b + ((g.2.2 a (g.2.1 b)).2 + ((g.2.2 b (g.2.1 a)).2:ℤ))

def search (g : Data F) (a : Mem ℕ) :=
  tab 0 g.1.1.pairs (fun i => largest (Legs.present g.1.1 i) (value g (a i)) g.1.1.rows)

def left (g : Data F) := search g (fun _ => 0)
def right (g : Data F) := search g (left g)

def amount (g : Data F) (k : ℕ) :=
  let i := k/2
  let x := g.1.1.2.2 i
  let d := max x (value g (left g i) (right g i))
  if k%2 = 1 then 2*x - d else d

def axial (g : Data F) : Legs.Result F :=
  let y := Legs.make g.1 (left g)
  (y.1,y.2.1,tab 0 (2*g.1.1.pairs) (amount g))

abbrev normalized (g : Data F) : Input F := (g.1.1.1,(axial g).1,g.1.1.2.2)

variable {x : Page F}
theorem val_eq (u : Tree.Layout x.1.rows x.2) (a b : Fin x.1.rows) :
    value (prep x) a b = diameter (readTree x.1.rows x.2) a b := by
  unfold diameter; rw [←u.value]; rfl

theorem search_spec (u : Tree.Layout x.1.rows x.2) (z : 0 < x.1.rows) (a : Mem ℕ)
    (f : Fin x.1.pairs → Fin x.1.rows) (e : ∀ i, (f i).val = a i.val) :
    ∃ q : Fin x.1.pairs → Fin x.1.rows,
      (∀ i, (q i).val = search (prep x) a i.val) ∧
      ∀ i, Far x.1.matrix (readTree x.1.rows x.2) i (f i) (q i) := by
  have l (i : Fin x.1.pairs) : search (prep x) a i.val < x.1.rows := by
    rw [search,tab_in _ _ i.isLt]
    have := largest_bound (Legs.present x.1 i) (value (prep x) (a i)) x.1.rows
    rcases this with s|s; exact s; exact s.trans_lt z
  let q := fun i => (⟨_,l i⟩ : Fin x.1.rows)
  refine ⟨q,fun _ => rfl,fun i => ?_⟩
  have h (b : Fin x.1.rows) (w : ActiveRow x.1.matrix i b) :
      ActiveRow x.1.matrix i (q i) ∧
      diameter (readTree x.1.rows x.2) (f i) b ≤ diameter (readTree x.1.rows x.2) (f i) (q i) := by
    rw [←Legs.present_iff,←val_eq u,←val_eq u,e]
    simp only [q,search,tab_in _ _ i.isLt]
    exact largest_spec _ (value (prep x) (a i)) _ _ b.isLt ((Legs.present_iff _ _ _).mpr w)
  exact ⟨fun b w => (h b w).1,fun b w => (h b w).2⟩

theorem corrected (u : Tree.Layout x.1.rows x.2) (z : 0 < x.1.rows)
    (h : Weak x.1.matrix x.1.weight (readTree x.1.rows x.2))
    (n : (readTree x.1.rows x.2).Nested) :
    let g := prep x
    Legs.Correct g.1 (axial g) ∧ Strong (readTree x.1.rows x.2) (normalized g).matrix
      (fun j => (axial g).2.2 (2*j.1.val+leg j.2)) ∧
    ∃ q : Fin x.1.pairs → Fin x.1.rows, (∀ i, (q i).val = left g i.val) ∧
      (normalized g).matrix = Legs.table x.1.matrix q := by
  intro g
  let D := readTree x.1.rows x.2
  obtain ⟨q,hq,t⟩ := search_spec u z (fun _ => 0) (fun _ => ⟨0,z⟩) (fun _ => rfl)
  obtain ⟨p,hp,s⟩ := search_spec u z (left g) q hq
  change ∀ i, (q i).val = left g i.val at hq
  change ∀ i, (p i).val = right g i.val at hp
  have l (i : Fin x.1.pairs) (b : Bool) : 2*i.val+leg b < 2*x.1.pairs := by
    unfold leg; split <;> omega
  have m : asMat x.1.rows x.1.pairs (axial g).1 = Legs.table x.1.matrix q := by
    ext j ⟨i,b⟩
    change (axial g).1 j.val (2*i.val+leg b) = _
    change rectangle x.1.rows (2*x.1.pairs) (Legs.cell x.1.2.1 (left g)) j.val (2*i.val+leg b) = _
    simp only [rectangle_in _ j.isLt (l i b),Legs.cell,
      Legs.table,Input.matrix,Matrix.of_apply,hq]
    rw [show (2*i.val + leg b)/2 = i.val by unfold leg;split <;> omega,
      show decide ((2*i.val + leg b)%2 = 1) = b from by cases b <;> simp [leg,Nat.add_mod]]
    rfl
  have a : (fun i : Fin x.1.rows => (axial g).2.1 i.val) = Legs.rowPrice D := by
    funext i
    change tab 0 x.1.rows (fun j => 0-2*x.2.2.1 j) i.val = _
    simp only [tab_in _ _ i.isLt,Legs.rowPrice,zero_sub]; rfl
  have b : (fun j : Fin x.1.pairs × Bool => (axial g).2.2 (2*j.1.val+leg j.2)) =
      (fun j => pay D x.1.weight j.1 (q j.1) (p j.1) j.2) := by
    funext ⟨i,b⟩
    change tab 0 (2*x.1.pairs) (amount g) (2*i.val+leg b) = _
    simp only [tab_in _ _ (l i b),amount]
    rw [show (2*i.val + leg b)/2 = i.val by unfold leg;split <;> omega,←hq,←hp]
    rw [show value g (q i) (p i) = diameter D (q i) (p i) from val_eq u _ _]
    cases b <;> simp [pay,leg,Nat.add_mod,Input.weight,g,prep]
  have v := prepare n h t s
  refine ⟨⟨?_,fun i => congrFun a i⟩,?_,q,hq,m⟩
  · change Axial x.1.matrix x.1.weight (asMat x.1.rows x.1.pairs (axial g).1)
      (fun i => (axial g).2.1 i.val) (fun j => (axial g).2.2 (2*j.1.val+leg j.2))
    rw [m,a,b]; exact v.1
  change Strong D (asMat x.1.rows x.1.pairs (axial g).1)
    (fun j => (axial g).2.2 (2*j.1.val+leg j.2))
  rw [m,b]; exact v.2

end Range
end NR15.Root.High
